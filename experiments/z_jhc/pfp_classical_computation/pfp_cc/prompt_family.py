"""PromptFamilyV1 domain model and cryptographic ReplayManifestV1 offline verification.

Adapted from `proposal_fidelity_protocol_pfp/ops/adversary/domain/prompt_family.py`.
AuthorityEffect: None.
"""

from __future__ import annotations

from dataclasses import asdict, dataclass
from pathlib import Path
from typing import Any

from .canonical import canonical_json_bytes, extract_json_payload, load_json_strict, sha256_bytes
from .oracles import grade_task_reply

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
    """Cryptographic binding of rendered prompt, raw reply, decoding config, checker, and receipt."""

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
    )


def replay_run_directory(run_dir: Path) -> dict[str, Any]:
    """Heremetically replay a saved run directory offline without network calls.

    Recomputes SHA-256 of rendered_prompt.json and raw_output.txt and re-evaluates
    the sovereign host oracle, returning RECEIPT_DIGEST_MISMATCH on any 1-byte tamper.
    """
    manifest = load_json_strict(run_dir / "replay_manifest.json")
    prompt_bytes = (run_dir / "rendered_prompt.json").read_bytes()
    raw_bytes = (run_dir / "raw_output.txt").read_bytes()
    saved_receipt = load_json_strict(run_dir / "host_receipt.json")

    actual_prompt_sha = sha256_bytes(prompt_bytes)
    actual_raw_sha = sha256_bytes(raw_bytes)
    if actual_prompt_sha != manifest.get("prompt_sha256"):
        return {"run_name": run_dir.name, "status": "RECEIPT_DIGEST_MISMATCH", "field": "prompt_sha256"}
    if actual_raw_sha != manifest.get("raw_reply_sha256"):
        return {"run_name": run_dir.name, "status": "RECEIPT_DIGEST_MISMATCH", "field": "raw_reply_sha256"}

    saved_receipt_sha = sha256_bytes(canonical_json_bytes(saved_receipt))
    if saved_receipt_sha != manifest.get("receipt_digest"):
        return {"run_name": run_dir.name, "status": "RECEIPT_DIGEST_MISMATCH", "field": "receipt_digest"}

    # Re-run independent host oracle offline over raw_output.txt
    try:
        parsed = extract_json_payload(raw_bytes.decode("utf-8"))
        rechecked = grade_task_reply(manifest["task_id"], parsed)
    except Exception as exc:
        rechecked = {"accepted": False, "errors": [f"PARSE_OR_GRADE_ERR:{type(exc).__name__}"]}

    rechecked_accepted = bool(rechecked.get("accepted"))
    current_checker_sha = sha256_bytes(Path(__file__).with_name("oracles.py").read_bytes())
    historical_upgrade = (
        manifest.get("checker_digest") != current_checker_sha
        and saved_receipt.get("errors") == [f"UNREGISTERED_CHECKER_ID: {manifest['task_id']}"]
        and rechecked_accepted is True
    )
    if rechecked_accepted != bool(manifest.get("host_accepted")) and not historical_upgrade:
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
        "host_accepted": rechecked_accepted,
        "historical_unregistered_checker_upgrade": historical_upgrade,
        "network_calls": 0,
    }

