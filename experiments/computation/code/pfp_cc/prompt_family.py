"""PromptFamilyV1 domain model, fail-closed ReplayManifestV1 verification, and explicit revalidation.

Adapted from `proposal_fidelity_protocol_pfp/ops/adversary/domain/prompt_family.py`.
AuthorityEffect: None.
"""

from __future__ import annotations

from dataclasses import asdict, dataclass
from pathlib import Path
from typing import Any

from .canonical import canonical_json_bytes, load_json_strict, sha256_bytes
from .oracles import compute_verifier_digest, evaluate_raw_reply

RESIDUAL_COLOURS = ("Open", "Closed", "Exact")
TERMINAL_KINDS = ("Repaired", "BudgetExhausted", "TypedResidual")


@dataclass(frozen=True)
class ReaderV1:
    """Reader binding a prompt to its exact provider, model, seat, tier, and config."""

    model: str
    router: str
    seat_id: str
    tier: str
    config_digest: str
    temperature: str | None = None

    def digest(self) -> str:
        return sha256_bytes(canonical_json_bytes(self.__dict__))


@dataclass(frozen=True)
class ShapeV1:
    """Syntactic shape metrics of a prompt (orthogonal to semantic validity)."""

    byte_count: int
    line_count: int
    question_count: int

    @staticmethod
    def from_text(text: str) -> "ShapeV1":
        return ShapeV1(
            byte_count=len(text.encode("utf-8")),
            line_count=len(text.splitlines()),
            question_count=text.count("?"),
        )


@dataclass(frozen=True)
class PromptNodeV1:
    """One prompt generation node for a specific reader."""

    prompt_digest: str
    relation: str
    shape: ShapeV1
    generation_id: int
    parent_id: str | None = None
    reader_digest: str | None = None

    @property
    def node_id(self) -> str:
        return sha256_bytes(
            canonical_json_bytes([self.prompt_digest, self.relation, self.generation_id, self.parent_id, self.reader_digest])
        )


@dataclass(frozen=True)
class CallRecordV1:
    """Immutable record of a provider dispatch (including failed or refused attempts)."""

    run_name: str
    task_id: str
    request_digest: str
    reader_digest: str
    outcome: str
    cost_source: str
    cost_microusd: int | None
    input_tokens: int | None = None
    output_tokens: int | None = None
    reply_digest: str | None = None


@dataclass(frozen=True)
class FitnessV1:
    """Host evaluation fitness vector; checker_id is independent of proposer."""

    cost_microusd: int | None
    input_tokens: int | None
    output_tokens: int | None
    checker_verdict: str
    checker_id: str


@dataclass(frozen=True)
class RepairStepV1:
    """Directed transition between prompt nodes under one PFP generation upgrade."""

    input_node_id: str
    output_node_id: str
    ddc_letter: str
    residual_before: str
    residual_after: str
    call_ids: tuple[str, ...]
    fitness: FitnessV1


@dataclass(frozen=True)
class TerminalV1:
    """Terminal disposition of a PromptFamilyV1 trajectory."""

    kind: str
    detail: str


@dataclass(frozen=True)
class PromptFamilyV1:
    """Lineage DAG of prompt generations with independent host verification."""

    readers: tuple[ReaderV1, ...]
    nodes: tuple[PromptNodeV1, ...]
    calls: tuple[CallRecordV1, ...]
    steps: tuple[RepairStepV1, ...]
    terminal: TerminalV1


def validate_prompt_family(family: PromptFamilyV1) -> list[str]:
    """Enforce honesty invariants (non-circular checker IDs, valid DDC letters, Exact residual for Repaired)."""
    errs: list[str] = []
    reader_digests = {r.digest() for r in family.readers}
    node_ids = {n.node_id for n in family.nodes}
    for step in family.steps:
        if step.input_node_id not in node_ids or step.output_node_id not in node_ids:
            errs.append("step references missing node_id")
        if step.ddc_letter not in ("E", "R", "C", "I", "Λ", "D", "M", "T"):
            errs.append(f"invalid ddc_letter: {step.ddc_letter!r}")
        if step.residual_before not in RESIDUAL_COLOURS or step.residual_after not in RESIDUAL_COLOURS:
            errs.append("invalid residual colour")
        if step.fitness.checker_id in reader_digests:
            errs.append("CIRCULAR_FITNESS_REFUSED: checker_id cannot match any proposer reader")
    if family.terminal.kind not in TERMINAL_KINDS:
        errs.append(f"invalid terminal kind: {family.terminal.kind!r}")
    if family.terminal.kind == "Repaired":
        if not any(s.fitness.checker_verdict == "ACCEPT" and s.residual_after == "Exact" for s in family.steps):
            errs.append("Repaired terminal requires at least one ACCEPT step ending in Exact")
    return errs


@dataclass(frozen=True)
class ReplayManifestV1:
    """Cryptographic binding of rendered prompt, raw reply, decoding config, verifier, and receipt."""

    run_name: str
    task_id: str
    model: str
    provider: str
    prompt_sha256: str
    raw_reply_sha256: str
    decoding_config: dict[str, Any]
    checker_digest: str
    host_accepted: bool
    receipt_digest: str
    residual_context_sha256: str | None = None

    def to_dict(self) -> dict[str, Any]:
        return asdict(self)


def build_replay_manifest(
    *,
    run_dir: Path,
    task_id: str,
    model: str,
    provider: str,
    decoding_config: dict[str, Any],
    host_receipt: dict[str, Any],
) -> ReplayManifestV1:
    """Create ReplayManifestV1 from saved raw files on disk."""
    prompt_bytes = (run_dir / "rendered_prompt.json").read_bytes()
    raw_bytes = (run_dir / "raw_output.txt").read_bytes()
    rc_path = run_dir / "residual_context.json"
    rc_sha = sha256_bytes(rc_path.read_bytes()) if rc_path.is_file() else None
    prompt_sha = sha256_bytes(prompt_bytes)
    raw_sha = sha256_bytes(raw_bytes)
    checker_sha = host_receipt["checker_sha256"]
    receipt_sha = sha256_bytes(canonical_json_bytes(host_receipt))
    return ReplayManifestV1(
        run_name=run_dir.name,
        task_id=task_id,
        model=model,
        provider=provider,
        prompt_sha256=prompt_sha,
        raw_reply_sha256=raw_sha,
        decoding_config=decoding_config,
        checker_digest=checker_sha,
        host_accepted=bool(host_receipt["accepted"]),
        receipt_digest=receipt_sha,
        residual_context_sha256=rc_sha,
    )


def _check_bundle_hashes(
    run_dir: Path,
) -> tuple[dict[str, Any], dict[str, Any], bytes, dict[str, Any], dict[str, dict[str, Any]] | None] | dict[str, Any]:
    manifest = load_json_strict(run_dir / "replay_manifest.json")
    prompt_bytes = (run_dir / "rendered_prompt.json").read_bytes()
    raw_bytes = (run_dir / "raw_output.txt").read_bytes()
    saved_receipt = load_json_strict(run_dir / "host_receipt.json")
    rendered = load_json_strict(run_dir / "rendered_prompt.json")

    actual_prompt_sha = sha256_bytes(prompt_bytes)
    actual_raw_sha = sha256_bytes(raw_bytes)
    if actual_prompt_sha != manifest.get("prompt_sha256"):
        return {"run_name": run_dir.name, "status": "RECEIPT_DIGEST_MISMATCH", "field": "prompt_sha256"}
    if actual_raw_sha != manifest.get("raw_reply_sha256"):
        return {"run_name": run_dir.name, "status": "RECEIPT_DIGEST_MISMATCH", "field": "raw_reply_sha256"}

    expected_rc_sha = manifest.get("residual_context_sha256")
    rc_path = run_dir / "residual_context.json"
    known_residuals: dict[str, dict[str, Any]] | None = None
    if expected_rc_sha is not None:
        if not isinstance(expected_rc_sha, str) or not rc_path.is_file():
            return {"run_name": run_dir.name, "status": "RECEIPT_DIGEST_MISMATCH", "field": "residual_context_sha256"}
        if sha256_bytes(rc_path.read_bytes()) != expected_rc_sha:
            return {"run_name": run_dir.name, "status": "RECEIPT_DIGEST_MISMATCH", "field": "residual_context_sha256"}
        loaded_rc = load_json_strict(rc_path)
        if not isinstance(loaded_rc, dict):
            return {"run_name": run_dir.name, "status": "RECEIPT_DIGEST_MISMATCH", "field": "residual_context_sha256"}
        known_residuals = loaded_rc
    elif rc_path.is_file():
        return {"run_name": run_dir.name, "status": "RECEIPT_DIGEST_MISMATCH", "field": "residual_context_sha256"}

    saved_receipt_sha = sha256_bytes(canonical_json_bytes(saved_receipt))
    if saved_receipt_sha != manifest.get("receipt_digest"):
        return {"run_name": run_dir.name, "status": "RECEIPT_DIGEST_MISMATCH", "field": "receipt_digest"}
    return manifest, rendered, raw_bytes, saved_receipt, known_residuals


def replay_run_directory(run_dir: Path) -> dict[str, Any]:
    """Hermetically replay a saved bundle offline through the exact same verification pipeline as dispatch.

    Enforces prompt/raw/receipt/residual-context digests, exact verifier version (`checker_digest`),
    and identical host verdict (including isolated Lean compilation for Lean soundness tasks).
    """
    loaded = _check_bundle_hashes(run_dir)
    if isinstance(loaded, dict):
        return loaded
    manifest, rendered, raw_bytes, saved_receipt, known_residuals = loaded

    current_verifier_sha = compute_verifier_digest()
    if manifest.get("checker_digest") != current_verifier_sha:
        return {
            "run_name": run_dir.name,
            "status": "CHECKER_VERSION_MISMATCH",
            "field": "checker_digest",
            "saved": manifest.get("checker_digest"),
            "current": current_verifier_sha,
        }

    rs_cfg = rendered.get("response_schema")
    schema_obj = rs_cfg.get("schema") if isinstance(rs_cfg, dict) else None
    rechecked = evaluate_raw_reply(
        manifest["task_id"],
        raw_bytes.decode("utf-8"),
        response_schema=schema_obj,
        task_kind=rendered.get("task_kind"),
        write_artifacts_dir=None,
        known_residuals=known_residuals,
    )
    # These fields are deterministic across platforms, unlike compiler version text
    # and diagnostic paths. Hash custody alone does not establish their meaning.
    for field in ("accepted", "terminal", "errors", "transition_meta", "lean_verified"):
        if saved_receipt.get(field) != rechecked.get(field):
            return {
                "run_name": run_dir.name,
                "status": "RECEIPT_DIGEST_MISMATCH",
                "field": field,
                "saved": saved_receipt.get(field),
                "rechecked": rechecked.get(field),
            }
    rechecked_accepted = bool(rechecked.get("accepted"))
    if rechecked_accepted != bool(manifest.get("host_accepted")):
        return {
            "run_name": run_dir.name,
            "status": "RECEIPT_DIGEST_MISMATCH",
            "field": "host_accepted",
            "saved": manifest.get("host_accepted"),
            "rechecked": rechecked_accepted,
        }

    return {
        "schema_id": "omega.pfp.offline-replay.v1",
        "authority_effect": "None",
        "run_name": run_dir.name,
        "status": "REPLAY_VERIFIED",
        "task_id": manifest["task_id"],
        "checker_digest": current_verifier_sha,
        "host_accepted": rechecked_accepted,
        "lean_verified": rechecked.get("lean_verified"),
        "network_calls": 0,
    }


def revalidate_run_directory(run_dir: Path) -> dict[str, Any]:
    """Explicitly revalidate an older bundle under the current verifier without rewriting history.

    Preserves the original verdict and checker digest alongside the new evaluation receipt.
    """
    loaded = _check_bundle_hashes(run_dir)
    if isinstance(loaded, dict):
        return loaded
    manifest, rendered, raw_bytes, saved_receipt, known_residuals = loaded

    rs_cfg = rendered.get("response_schema")
    schema_obj = rs_cfg.get("schema") if isinstance(rs_cfg, dict) else None
    rechecked = evaluate_raw_reply(
        manifest["task_id"],
        raw_bytes.decode("utf-8"),
        response_schema=schema_obj,
        task_kind=rendered.get("task_kind"),
        write_artifacts_dir=None,
        known_residuals=known_residuals,
    )
    orig_accepted = bool(manifest.get("host_accepted"))
    new_accepted = bool(rechecked.get("accepted"))
    return {
        "schema_id": "omega.pfp.revalidation-receipt.v1",
        "authority_effect": "None",
        "run_name": run_dir.name,
        "task_id": manifest["task_id"],
        "status": "REVALIDATED",
        "original_checker_digest": manifest.get("checker_digest"),
        "original_verdict": orig_accepted,
        "new_checker_digest": compute_verifier_digest(),
        "revalidated_verdict": new_accepted,
        "verdict_changed": (orig_accepted != new_accepted),
        "revalidated_errors": list(rechecked.get("errors", [])),
        "original_terminal": saved_receipt.get("terminal"),
        "revalidated_terminal": rechecked.get("terminal"),
        "original_transition_meta": saved_receipt.get("transition_meta"),
        "revalidated_transition_meta": rechecked.get("transition_meta"),
        "lean_verified": rechecked.get("lean_verified"),
        "network_calls": 0,
    }
