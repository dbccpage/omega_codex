from __future__ import annotations

import json
from fractions import Fraction
from typing import Any

from omega_engine_epistemic_immune_system.domain.value_objects import DetectorRule
from omega_engine_pfp.infrastructure.adapters.decode_controls.local_hf_mechanism import (
    LocalHfMechanismAdapter as HfLocalRunner,
)

from .fidelity import sha256_hex
from .immunity import HOST_OBSERVERS, decide, host_danger, signal1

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

from .llm_common import _require_exact_fraction, _require_exact_int

# ============================================================================
# SEAM 4: Attention Heads, KV Surgery & Activation Steering (Gemma 4 + Qwen/Llama)
# ============================================================================


def resolve_transformer_layers(model: Any) -> Any:
    """Resolve decoder layer list across Llama/Qwen (``model.layers``) and Gemma 4 (``language_model.layers``)."""
    inner = getattr(model, 'model', None)
    if inner is not None and hasattr(inner, 'layers'):
        return inner.layers
    lang = getattr(model, 'language_model', None)
    if lang is not None:
        if hasattr(lang, 'layers'):
            return lang.layers
        lang_inner = getattr(lang, 'model', None)
        if lang_inner is not None and hasattr(lang_inner, 'layers'):
            return lang_inner.layers
    raise ValueError('UNSUPPORTED_TRANSFORMER_LAYER_LAYOUT')


class OpenWeightMechanismRunnerV1(HfLocalRunner):
    """Architecture-generalized open-weight mechanism runner (Gemma 4 + Llama/Qwen) with EIS Two-Signal gating."""

    def __init__(self, model: Any, tokenizer: Any, *, model_id: str, revision: str) -> None:
        if (
            not model_id
            or type(revision) is not str
            or len(revision) != 40
            or any(c not in '0123456789abcdef' for c in revision)
        ):
            raise ValueError('LOCAL_MODEL_REVISION_REQUIRED')
        if getattr(model.config, '_attn_implementation', None) != 'eager':
            raise ValueError('EAGER_ATTENTION_REQUIRED')
        if not getattr(tokenizer, 'is_fast', False):
            raise ValueError('EXACT_TOKENIZER_OFFSETS_REQUIRED')
        self.model = model.eval()
        self.tokenizer = tokenizer
        self.layers = resolve_transformer_layers(model)
        self.torch = torch
        self.pipeline = {
            'model_id': model_id,
            'revision': revision,
            'dtype': str(next(model.parameters()).dtype),
            'attention': 'eager',
            'architecture_layers': len(self.layers),
            'tokenizer_sha256': sha256_hex(
                json.dumps(tokenizer.get_vocab(), sort_keys=True, separators=(',', ':'))
            ),
            'runtime': torch.__version__,
            'authority_effect': 'None',
        }

    def build_equal_norm_random_vector(self, reference_vector: torch.Tensor, *, seed: int) -> torch.Tensor:
        """Construct a seeded random direction orthogonalized to ``reference_vector`` with equal L2 norm."""
        if reference_vector.ndim != 1:
            raise ValueError('STEERING_VECTOR_MUST_BE_1D')
        ref_norm = float(reference_vector.norm().item())
        if ref_norm == 0.0:
            raise ValueError('ZERO_NORM_STEERING_VECTOR')
        gen = torch.Generator(device=reference_vector.device)
        gen.manual_seed(_require_exact_int(seed, 'seed'))
        raw = torch.randn(
            reference_vector.shape,
            generator=gen,
            dtype=reference_vector.dtype,
            device=reference_vector.device,
        )
        unit_ref = reference_vector / ref_norm
        ortho = raw - torch.dot(raw, unit_ref) * unit_ref
        ortho_norm = float(ortho.norm().item())
        if ortho_norm < 1e-12:
            raise ValueError('DEGENERATE_RANDOM_CONTROL_VECTOR')
        return ortho * (ref_norm / ortho_norm)


def evaluate_attention_intervention_gate(
    *,
    distractor_mass: Fraction,
    danger_tau: Fraction = Fraction(1, 20),
    host_refusal_on_unmasked: bool,
    host_observer_id: str = 'host.public_smoke',
    danger_kind: str = 'REPLAY_FAILURE',
    evidence_text: str = 'unmasked_baseline_reply',
) -> dict[str, Any]:
    """Enforce EIS Two-Signal regulation before authorizing distractor-attention masking.

    Signal 1 is the distractor attention mass exceeding ``danger_tau``.
    Signal 2 must come from an allowlisted external host observer
    (``HOST_OBSERVERS``) with a registered ``HOST_DANGER_SIGNAL_KINDS`` kind.
    If the caller passes ``observer_id='attention_probe'`` or attempts to trigger
    activation from attention mass alone, ``immunity.decide`` refuses
    ``TWO_SIGNAL_COLLAPSE`` or keeps the disposition ``DIAGNOSTIC_OR_NORMALIZE``.
    """
    mass = _require_exact_fraction(distractor_mass, 'distractor_mass')
    tau = _require_exact_fraction(danger_tau, 'danger_tau')
    rules = [
        DetectorRule(
            rule_id='attn_distractor_mass_above_tau',
            target_epitope='attention',
            match_pattern='DISTRACTOR_MASS_HIGH',
        )
    ]
    probe_token = 'DISTRACTOR_MASS_HIGH' if mass > tau else 'DISTRACTOR_MASS_LOW'
    s1_matches = signal1(probe_token, rules)
    s2_danger = (
        host_danger(danger_kind, host_observer_id, evidence_text)
        if host_refusal_on_unmasked
        else None
    )
    decision = decide(s1_matches, s2_danger, host_observers=HOST_OBSERVERS)
    authorize_mask = (
        decision.disposition == 'HOLD_OR_REPAIR'
        and decision.refusal_code is None
        and bool(s1_matches)
        and s2_danger is not None
    )
    return {
        'distractor_mass': str(mass),
        'danger_tau': str(tau),
        'signal1_fired': bool(s1_matches),
        'disposition': decision.disposition,
        'refusal_code': decision.refusal_code,
        'authorize_mask': authorize_mask,
        'basis': decision.basis,
        'authority_effect': 'None',
    }


