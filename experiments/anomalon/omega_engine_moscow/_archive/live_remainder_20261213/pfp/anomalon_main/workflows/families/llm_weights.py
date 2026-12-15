from __future__ import annotations

import json
import math
from collections.abc import Sequence
from contextlib import contextmanager
from dataclasses import dataclass
from fractions import Fraction
from typing import Any

from omega_engine_epistemic_immune_system.domain.value_objects import DetectorRule
from omega_engine_prompt_civilization.domain.causal_witness import (
    SealedCausalWitness,
    seal_causal_witness,
)

from .civilization import Lineage
from .fidelity import HostOracleContext, ProtectedContract, sha256_hex
from .immunity import screen_rules, signal1

try:
    import torch
    import torch.nn.functional as F  # noqa: N812
    from torch import nn
except ImportError:  # pragma: no cover - optional open-weight dependency

    class _TorchStub:
        float32 = None

        class Module:
            pass

        class Tensor:
            pass

    torch = F = nn = _TorchStub()

from .llm_common import (
    _canonical_json_bytes,
    _require_exact_fraction,
    _require_exact_int,
    verify_causal_witness,
)

# ============================================================================
# SEAM 5: Weights (`finetune_on_antibodies` Directly from PFP Verified Receipts)
# ============================================================================


@dataclass(frozen=True)
class CandidateRunReceiptV1:
    """One host-evaluated candidate proposal from a PFP run."""

    receipt_id: str
    task_id: str
    prompt_text: str
    candidate_text: str
    genome_id: str
    oracle: HostOracleContext
    contract: ProtectedContract | None = None
    refusal_code: str = ''


@dataclass(frozen=True)
class VerifiedReceiptTripleV1:
    """Host-certified preference triple ``(prompt, chosen, rejected)`` for weight updates."""

    triple_id: str
    task_id: str
    prompt_text: str
    prompt_sha256: str
    chosen_text: str
    chosen_receipt_id: str
    chosen_evidence_sha256: dict[str, str]
    rejected_text: str
    rejected_receipt_id: str
    rejected_failed_predicates: tuple[str, ...]
    refusal_code: str
    genome_id: str
    triple_sha256: str = ''
    authority_effect: str = 'None'

    def __post_init__(self) -> None:
        if not self.triple_sha256:
            digest = sha256_hex(
                _canonical_json_bytes(
                    {
                        'task_id': self.task_id,
                        'prompt_sha256': self.prompt_sha256,
                        'chosen_sha256': sha256_hex(self.chosen_text),
                        'rejected_sha256': sha256_hex(self.rejected_text),
                        'rejected_failed_predicates': list(self.rejected_failed_predicates),
                        'refusal_code': self.refusal_code,
                    }
                )
            )
            object.__setattr__(self, 'triple_sha256', digest)

    def to_sft_record(self) -> dict[str, Any]:
        return {
            'schema': 'pfp.seam5.sft_record.v1',
            'task_id': self.task_id,
            'prompt': self.prompt_text,
            'prompt_sha256': self.prompt_sha256,
            'completion': self.chosen_text,
            'chosen_receipt_id': self.chosen_receipt_id,
            'host_evidence_sha256': dict(self.chosen_evidence_sha256),
            'authority_effect': 'None',
        }

    def to_dpo_record(self) -> dict[str, Any]:
        return {
            'schema': 'pfp.seam5.dpo_record.v1',
            'triple_id': self.triple_id,
            'triple_sha256': self.triple_sha256,
            'task_id': self.task_id,
            'prompt': self.prompt_text,
            'prompt_sha256': self.prompt_sha256,
            'chosen': self.chosen_text,
            'rejected': self.rejected_text,
            'rejected_failed_predicates': list(self.rejected_failed_predicates),
            'refusal_code': self.refusal_code,
            'authority_effect': 'None',
        }


@dataclass(frozen=True)
class WeightTrainingDatasetV1:
    """Deterministically compiled SFT + DPO dataset with PCIV SealedCausalWitness custody."""

    triples: tuple[VerifiedReceiptTripleV1, ...]
    sft_jsonl: str
    dpo_jsonl: str
    dataset_sha256: str
    holdout_manifest_sha256: str
    causal_witness: SealedCausalWitness
    authority_effect: str = 'None'


@dataclass(frozen=True)
class WeightAdapterReceiptV1:
    """Cryptographic custody receipt for a receipt-trained low-rank (LoRA) weight adapter."""

    schema_version: str
    adapter_id: str
    base_model_id: str
    base_model_revision: str
    target_modules: tuple[str, ...]
    rank: int
    alpha: Fraction
    dataset_sha256: str
    holdout_manifest_sha256: str
    adapter_state_sha256: str
    mean_dpo_margin_before: str
    mean_dpo_margin_after: str
    causal_witness: dict[str, Any]
    authority_effect: str = 'None'

    def to_dict(self) -> dict[str, Any]:
        return {
            'schema_version': self.schema_version,
            'adapter_id': self.adapter_id,
            'base_model_id': self.base_model_id,
            'base_model_revision': self.base_model_revision,
            'target_modules': list(self.target_modules),
            'rank': self.rank,
            'alpha': str(self.alpha),
            'dataset_sha256': self.dataset_sha256,
            'holdout_manifest_sha256': self.holdout_manifest_sha256,
            'adapter_state_sha256': self.adapter_state_sha256,
            'mean_dpo_margin_before': self.mean_dpo_margin_before,
            'mean_dpo_margin_after': self.mean_dpo_margin_after,
            'causal_witness': dict(self.causal_witness),
            'authority_effect': self.authority_effect,
        }


class LowRankWeightAdapterV1(nn.Module):
    """Low-rank weight perturbation $\\Delta W = (\\alpha / r) B A$ for open-weight ``nn.Linear`` modules.

    Base weights remain frozen; ``attach(linear)`` computes
    ``linear(x) + (x @ A.T @ B.T) * (alpha / r)`` via a reversible forward hook
    so the base checkpoint tensors are never mutated in place.
    """

    def __init__(
        self,
        in_features: int,
        out_features: int,
        *,
        rank: int = 4,
        alpha: Fraction = Fraction(8),
        seed: int = 0,
        dtype: torch.dtype = torch.float32,
    ) -> None:
        super().__init__()
        r = _require_exact_int(rank, 'rank')
        if not (1 <= r <= 64):
            raise ValueError('LORA_RANK_OUT_OF_RANGE')
        alp = _require_exact_fraction(alpha, 'alpha')
        if alp <= 0:
            raise ValueError('POSITIVE_LORA_ALPHA_REQUIRED')
        self.in_features = _require_exact_int(in_features, 'in_features')
        self.out_features = _require_exact_int(out_features, 'out_features')
        self.rank = r
        self.alpha = alp
        self.scaling = float(alp) / float(r)

        gen = torch.Generator()
        gen.manual_seed(_require_exact_int(seed, 'seed'))
        init_a = torch.randn((r, self.in_features), generator=gen, dtype=dtype) * (1.0 / math.sqrt(self.in_features))
        init_b = torch.zeros((self.out_features, r), dtype=dtype)
        self.lora_A = nn.Parameter(init_a)
        self.lora_B = nn.Parameter(init_b)

    def delta_weight(self) -> torch.Tensor:
        return (self.lora_B @ self.lora_A) * self.scaling

    def frobenius_norm(self) -> float:
        with torch.no_grad():
            return float(self.delta_weight().norm().item())

    def state_sha256(self) -> str:
        with torch.no_grad():
            a_bytes = self.lora_A.detach().cpu().contiguous().numpy().tobytes()
            b_bytes = self.lora_B.detach().cpu().contiguous().numpy().tobytes()
        meta = _canonical_json_bytes(
            {
                'in_features': self.in_features,
                'out_features': self.out_features,
                'rank': self.rank,
                'alpha': str(self.alpha),
                'a_sha256': sha256_hex(a_bytes),
                'b_sha256': sha256_hex(b_bytes),
            }
        )
        return sha256_hex(meta)

    @contextmanager
    def attached_to(self, linear: nn.Linear):
        """Reversibly attach this low-rank adapter to ``linear`` during forward passes."""
        if linear.in_features != self.in_features or linear.out_features != self.out_features:
            raise ValueError('LORA_LINEAR_SHAPE_MISMATCH')

        def _hook(_module: nn.Module, args: tuple[Any, ...], output: torch.Tensor) -> torch.Tensor:
            x = args[0]
            delta = (x @ self.lora_A.t() @ self.lora_B.t()) * self.scaling
            return output + delta.to(output.dtype)

        handle = linear.register_forward_hook(_hook)
        try:
            yield self
        finally:
            handle.remove()

    def build_equal_norm_random_control(self, *, seed: int) -> LowRankWeightAdapterV1:
        """Construct a seeded random low-rank adapter with identical Frobenius norm $\\|\\Delta W\\|_F$."""
        target_norm = self.frobenius_norm()
        if target_norm <= 0.0:
            raise ValueError('TRAINED_ADAPTER_HAS_ZERO_NORM')
        ctrl = LowRankWeightAdapterV1(
            self.in_features,
            self.out_features,
            rank=self.rank,
            alpha=self.alpha,
            seed=seed,
            dtype=self.lora_A.dtype,
        )
        gen = torch.Generator()
        gen.manual_seed(_require_exact_int(seed, 'seed') + 10_000)
        with torch.no_grad():
            rand_b = torch.randn(self.lora_B.shape, generator=gen, dtype=self.lora_B.dtype)
            ctrl.lora_B.copy_(rand_b)
            current_norm = ctrl.frobenius_norm()
            if current_norm <= 1e-12:
                raise ValueError('DEGENERATE_RANDOM_ADAPTER')
            ctrl.lora_B.mul_(target_norm / current_norm)
        return ctrl


class ReceiptToWeightPipelineV1:
    """Seam 5 pipeline: Verified PFP Receipts -> Disjoint Hold-Out Audit -> DPO/SFT Dataset -> LoRA Adapter."""

    def __init__(
        self,
        *,
        lineage: Lineage | None = None,
        tainted_seeds: set[str] | None = None,
        thymus_rules: Sequence[DetectorRule] = (),
        self_panel: Sequence[str] = (),
    ) -> None:
        self.lineage = lineage or Lineage()
        self.tainted_genomes = self.lineage.taint(set(tainted_seeds or ()))
        if thymus_rules and self_panel:
            self.admitted_rules, self.killed_rules = screen_rules(list(thymus_rules), list(self_panel))
        else:
            self.admitted_rules, self.killed_rules = list(thymus_rules), []

    @staticmethod
    def assert_disjoint_holdout(
        train_prompts: Sequence[str],
        holdout_prompts: Sequence[str],
        *,
        train_task_ids: Sequence[str] = (),
        holdout_task_ids: Sequence[str] = (),
    ) -> str:
        """Enforce ``split_contamination == none`` across both prompt hashes and task IDs."""
        if not holdout_prompts:
            raise ValueError('NONEMPTY_HOLDOUT_SET_REQUIRED')
        train_hashes = {sha256_hex(p) for p in train_prompts}
        holdout_hashes = {sha256_hex(p) for p in holdout_prompts}
        overlap_hashes = train_hashes & holdout_hashes
        if overlap_hashes:
            raise ValueError(f'HOLDOUT_CONTAMINATION_REFUSAL: overlapping prompt_sha256 {sorted(overlap_hashes)}')
        overlap_ids = set(train_task_ids) & set(holdout_task_ids)
        if overlap_ids:
            raise ValueError(f'HOLDOUT_CONTAMINATION_REFUSAL: overlapping task_id {sorted(overlap_ids)}')
        return sha256_hex(_canonical_json_bytes({'holdout_prompt_hashes': sorted(holdout_hashes)}))

    def extract_verified_triples(
        self,
        pairs: Sequence[tuple[CandidateRunReceiptV1, CandidateRunReceiptV1]],
        *,
        holdout_prompts: Sequence[str],
        holdout_task_ids: Sequence[str] = (),
    ) -> tuple[list[VerifiedReceiptTripleV1], str]:
        """Validate ``(chosen_receipt, rejected_receipt)`` pairs and refuse unverified or contaminated inputs."""
        if not pairs:
            raise ValueError('NONEMPTY_RECEIPT_PAIRS_REQUIRED')
        train_prompts = [chosen.prompt_text for chosen, _ in pairs]
        train_task_ids = [chosen.task_id for chosen, _ in pairs]
        holdout_sha = self.assert_disjoint_holdout(
            train_prompts,
            holdout_prompts,
            train_task_ids=train_task_ids,
            holdout_task_ids=holdout_task_ids,
        )

        triples: list[VerifiedReceiptTripleV1] = []
        for idx, (chosen, rejected) in enumerate(pairs):
            if chosen.task_id != rejected.task_id or chosen.prompt_text != rejected.prompt_text:
                raise ValueError(f'UNPAIRED_RECEIPT_SEED at index {idx}')
            if chosen.genome_id in self.tainted_genomes or rejected.genome_id in self.tainted_genomes:
                raise ValueError(f'TAINTED_LINEAGE_RECEIPT_REFUSED: {chosen.genome_id} / {rejected.genome_id}')
            if not chosen.oracle.final_output_certified:
                raise ValueError(f'UNCERTIFIED_CHOSEN_PROPOSAL_REFUSED: {chosen.receipt_id}')
            if chosen.contract is not None and chosen.contract.violations(chosen.candidate_text):
                raise ValueError(f'CHOSEN_PROTECTED_FENCE_VIOLATION: {chosen.receipt_id}')
            if self.admitted_rules and signal1(chosen.candidate_text, self.admitted_rules):
                raise ValueError(f'CHOSEN_FAILED_ADMITTED_GUARD: {chosen.receipt_id}')

            # Critical witness-multiplicity guard: if ``rejected`` also passes the host oracle
            # and contract fences, it is an alternative valid witness, NOT a negative training example!
            rejected_fence_violations = (
                rejected.contract.violations(rejected.candidate_text) if rejected.contract is not None else []
            )
            rejected_failed = list(rejected.oracle.failed) + [f'fence:{v}' for v in rejected_fence_violations]
            if rejected.oracle.final_output_certified and not rejected_fence_violations:
                raise ValueError(
                    f'ALTERNATIVE_VALID_WITNESS_NOT_REJECTED: {rejected.receipt_id} passed host oracle'
                )
            if not rejected_failed:
                raise ValueError(f'REJECTED_MISSING_HOST_FAILURE_PREDICATE: {rejected.receipt_id}')

            prompt_sha = sha256_hex(chosen.prompt_text)
            triples.append(
                VerifiedReceiptTripleV1(
                    triple_id=f'triple_{idx:04d}_{prompt_sha[:8]}',
                    task_id=chosen.task_id,
                    prompt_text=chosen.prompt_text,
                    prompt_sha256=prompt_sha,
                    chosen_text=chosen.candidate_text,
                    chosen_receipt_id=chosen.receipt_id,
                    chosen_evidence_sha256=dict(chosen.oracle.evidence),
                    rejected_text=rejected.candidate_text,
                    rejected_receipt_id=rejected.receipt_id,
                    rejected_failed_predicates=tuple(rejected_failed),
                    refusal_code=rejected.refusal_code or 'HOST_PREDICATE_REFUSAL',
                    genome_id=chosen.genome_id,
                )
            )
        return triples, holdout_sha

    def compile_dataset(
        self,
        triples: Sequence[VerifiedReceiptTripleV1],
        *,
        holdout_manifest_sha256: str,
    ) -> WeightTrainingDatasetV1:
        if not triples:
            raise ValueError('NONEMPTY_TRIPLES_REQUIRED')
        sft_lines = [
            json.dumps(t.to_sft_record(), sort_keys=True, separators=(',', ':')) for t in triples
        ]
        dpo_lines = [
            json.dumps(t.to_dpo_record(), sort_keys=True, separators=(',', ':')) for t in triples
        ]
        sft_jsonl = '\n'.join(sft_lines) + '\n'
        dpo_jsonl = '\n'.join(dpo_lines) + '\n'
        dataset_sha = sha256_hex(
            _canonical_json_bytes(
                {
                    'sft_sha256': sha256_hex(sft_jsonl),
                    'dpo_sha256': sha256_hex(dpo_jsonl),
                    'triple_hashes': [t.triple_sha256 for t in triples],
                    'holdout_manifest_sha256': holdout_manifest_sha256,
                }
            )
        )
        witness = seal_causal_witness(
            {
                'operation': 'pfp.seam5.compile_weight_dataset.v1',
                'dataset_sha256': dataset_sha,
                'holdout_manifest_sha256': holdout_manifest_sha256,
                'parent_receipt_ids': [
                    rid for t in triples for rid in (t.chosen_receipt_id, t.rejected_receipt_id)
                ],
                'triple_count': len(triples),
            }
        )
        return WeightTrainingDatasetV1(
            triples=tuple(triples),
            sft_jsonl=sft_jsonl,
            dpo_jsonl=dpo_jsonl,
            dataset_sha256=dataset_sha,
            holdout_manifest_sha256=holdout_manifest_sha256,
            causal_witness=witness,
        )

    def train_dpo_lora_on_receipts(
        self,
        model: nn.Module,
        tokenizer: Any,
        dataset: WeightTrainingDatasetV1,
        *,
        target_linear: nn.Linear,
        target_module_name: str = 'lm_head',
        base_model_id: str,
        base_model_revision: str,
        rank: int = 4,
        alpha: Fraction = Fraction(8),
        beta: float = 0.5,
        lr: float = 0.15,
        steps: int = 25,
        seed: int = 42,
    ) -> tuple[LowRankWeightAdapterV1, WeightAdapterReceiptV1]:
        """Fit a ``LowRankWeightAdapterV1`` using DPO preference loss over verified receipt triples.

        Base model parameters are strictly frozen; only ``lora_A`` and ``lora_B``
        receive gradients. Emits a ``WeightAdapterReceiptV1`` with verified
        ``SealedCausalWitness`` custody and ``authority_effect='None'``.
        """
        if not verify_causal_witness(dataset.causal_witness, expected_dataset_sha256=dataset.dataset_sha256):
            raise ValueError('INVALID_DATASET_CAUSAL_WITNESS')
        if (
            not base_model_id
            or type(base_model_revision) is not str
            or len(base_model_revision) != 40
            or any(c not in '0123456789abcdef' for c in base_model_revision)
        ):
            raise ValueError('LOCAL_MODEL_REVISION_REQUIRED')

        # Freeze all base model parameters
        for param in model.parameters():
            param.requires_grad_(False)

        adapter = LowRankWeightAdapterV1(
            target_linear.in_features,
            target_linear.out_features,
            rank=rank,
            alpha=alpha,
            seed=seed,
        )

        encoded_triples: list[tuple[torch.Tensor, list[int], list[int]]] = []
        for triple in dataset.triples:
            p_ids = tokenizer.encode(triple.prompt_text, add_special_tokens=False)
            w_ids = tokenizer.encode(triple.chosen_text, add_special_tokens=False)
            l_ids = tokenizer.encode(triple.rejected_text, add_special_tokens=False)
            encoded_triples.append((torch.tensor([p_ids], dtype=torch.long), w_ids, l_ids))

        def _seq_logprob(prompt_tensor: torch.Tensor, target_ids: list[int]) -> torch.Tensor:
            full_ids = torch.cat([prompt_tensor, torch.tensor([target_ids], dtype=torch.long)], dim=1)
            out = model(input_ids=full_ids, use_cache=False)
            log_probs = F.log_softmax(out.logits, dim=-1)
            p_len = prompt_tensor.shape[1]
            total = torch.zeros((), dtype=out.logits.dtype)
            for offset, tok_id in enumerate(target_ids):
                pos = p_len - 1 + offset
                total = total + log_probs[0, pos, tok_id]
            return total

        # Reference log-probs under base model (adapter B=0 -> zero delta)
        ref_diffs: list[torch.Tensor] = []
        with torch.no_grad():
            for p_ten, w_ids, l_ids in encoded_triples:
                ref_w = _seq_logprob(p_ten, w_ids)
                ref_l = _seq_logprob(p_ten, l_ids)
                ref_diffs.append(ref_w - ref_l)
        margin_before = float(torch.stack(ref_diffs).mean().item())

        optimizer = torch.optim.SGD([adapter.lora_A, adapter.lora_B], lr=lr)
        with adapter.attached_to(target_linear):
            for _ in range(steps):
                optimizer.zero_grad()
                losses: list[torch.Tensor] = []
                for (p_ten, w_ids, l_ids), ref_diff in zip(encoded_triples, ref_diffs, strict=True):
                    pol_w = _seq_logprob(p_ten, w_ids)
                    pol_l = _seq_logprob(p_ten, l_ids)
                    dpo_logit = beta * ((pol_w - pol_l) - ref_diff)
                    losses.append(-F.logsigmoid(dpo_logit))
                loss = torch.stack(losses).mean()
                loss.backward()
                optimizer.step()

            with torch.no_grad():
                after_diffs = [
                    _seq_logprob(p_ten, w_ids) - _seq_logprob(p_ten, l_ids)
                    for p_ten, w_ids, l_ids in encoded_triples
                ]
                margin_after = float(torch.stack(after_diffs).mean().item())

        adapter_sha = adapter.state_sha256()
        adapter_witness = seal_causal_witness(
            {
                'operation': 'pfp.seam5.train_dpo_lora.v1',
                'base_model_id': base_model_id,
                'base_model_revision': base_model_revision,
                'dataset_sha256': dataset.dataset_sha256,
                'holdout_manifest_sha256': dataset.holdout_manifest_sha256,
                'adapter_state_sha256': adapter_sha,
                'rank': rank,
                'alpha': str(alpha),
            }
        )
        receipt = WeightAdapterReceiptV1(
            schema_version='pfp.seam5.weight_adapter_receipt.v1',
            adapter_id=f'lora_{adapter_sha[:12]}',
            base_model_id=base_model_id,
            base_model_revision=base_model_revision,
            target_modules=(target_module_name,),
            rank=rank,
            alpha=alpha,
            dataset_sha256=dataset.dataset_sha256,
            holdout_manifest_sha256=dataset.holdout_manifest_sha256,
            adapter_state_sha256=adapter_sha,
            mean_dpo_margin_before=f'{margin_before:.6f}',
            mean_dpo_margin_after=f'{margin_after:.6f}',
            causal_witness={
                'receipt_sha256': adapter_witness.receipt_sha256,
                'canonical_body': adapter_witness.canonical_body,
            },
            authority_effect='None',
        )
        return adapter, receipt


