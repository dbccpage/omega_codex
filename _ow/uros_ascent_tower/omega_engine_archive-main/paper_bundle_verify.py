"""Independent replay/verification of a Paper Sweep run bundle.

Pure verification: reads the bundle, recomputes hashes, reconstructs the
candidate from frozen input + structural proposal, and refuses tampering.
Creates no files outside an optional caller-owned temporary tree.
"""

from __future__ import annotations

from dataclasses import dataclass
import hashlib
import json
from pathlib import Path, PurePosixPath
from typing import Any, Mapping

from omega_research_engine.paper_obstruction_trace import (
    RealizationStatus,
    build_constitutive_succession_trace,
)
from omega_research_engine.paper_replay import (
    PaperReplayError,
    load_and_assert_payload,
    verify_repair_replay,
)
from omega_research_engine.paper_resolution import (
    PaperRepairProposal,
    apply_log_integrity_repair,
)
from omega_symbol_game.research_packets import digest_payload


class BundleVerifyError(ValueError):
    """Typed refusal: the bundle failed independent replay verification."""


@dataclass(frozen=True)
class BundleVerifyResult:
    status: str
    source_sha256: str
    candidate_sha256: str
    artifact_count: int
    module_relpath: str
    workflow_state: str
    authority_effect: str = "None"
    oracle_needed: bool = True

    def to_dict(self) -> dict[str, Any]:
        return {
            "artifact_count": self.artifact_count,
            "authority_effect": self.authority_effect,
            "candidate_sha256": self.candidate_sha256,
            "module_relpath": self.module_relpath,
            "oracle_needed": self.oracle_needed,
            "source_sha256": self.source_sha256,
            "status": self.status,
            "workflow_state": self.workflow_state,
        }


def _sha256(data: bytes) -> str:
    return hashlib.sha256(data).hexdigest()


def _resolve_inside(bundle: Path, rel: str) -> Path:
    """Resolve a relative path strictly inside the bundle root."""
    if not rel or rel.startswith("/") or rel.startswith("\\"):
        raise BundleVerifyError(f"absolute or empty path refused: {rel!r}")
    pure = PurePosixPath(rel.replace("\\", "/"))
    if ".." in pure.parts:
        raise BundleVerifyError(f"path escapes bundle via ..: {rel!r}")
    target = (bundle / pure.as_posix()).resolve()
    root = bundle.resolve()
    try:
        target.relative_to(root)
    except ValueError as exc:
        raise BundleVerifyError(f"path escapes bundle: {rel!r}") from exc
    return target


def _load_json(path: Path) -> dict[str, Any]:
    try:
        data = json.loads(path.read_text(encoding="utf-8"))
    except (OSError, json.JSONDecodeError) as exc:
        raise BundleVerifyError(f"cannot load JSON {path.name}: {exc}") from exc
    if not isinstance(data, dict):
        raise BundleVerifyError(f"JSON root must be object: {path.name}")
    return data


def _proposal_from_payload(
    payload: Mapping[str, Any], candidate_bytes: bytes, patch_text: str
) -> PaperRepairProposal:
    """Rebuild a PaperRepairProposal for verify_repair_replay."""
    return PaperRepairProposal(
        action=str(payload["action"]),
        realization=str(payload["realization"]),
        selected_finding_id=str(payload["selected_finding_id"]),
        source_sha256=str(payload["source_sha256"]),
        candidate_sha256=str(payload["candidate_sha256"]),
        patch_sha256=str(payload["patch_sha256"]),
        candidate_bytes=candidate_bytes,
        patch_text=patch_text,
        preserved_routes=tuple(payload.get("preserved_routes") or ()),
        preserved_obligations=tuple(payload.get("preserved_obligations") or ()),
        residuals_preserved=tuple(payload.get("residuals_preserved") or ()),
        finding_count_before=int(payload["finding_count_before"]),
        finding_count_after=int(payload["finding_count_after"]),
        log_start_byte=int(payload["log_start_byte"]),
        log_end_byte=int(payload["log_end_byte"]),
        operations=tuple(payload.get("operations") or ()),
        cochain_realization=str(payload.get("cochain_realization", "UNRESOLVED")),
        authority_effect=str(payload.get("authority_effect", "None")),
        mathematical_terminal=str(
            payload.get("mathematical_terminal", "OpenObstruction")
        ),
        workflow_terminal=str(payload.get("workflow_terminal", "OracleNeeded")),
    )


def verify_paper_sweep_bundle(bundle_dir: str | Path) -> BundleVerifyResult:
    """Independently replay a checked-in or freshly produced Paper Sweep bundle."""
    bundle = Path(bundle_dir)
    if not bundle.is_dir():
        raise BundleVerifyError(f"bundle directory missing: {bundle}")

    manifest_path = bundle / "manifest.json"
    if not manifest_path.is_file():
        raise BundleVerifyError("manifest.json missing")
    manifest = _load_json(manifest_path)
    artifacts = manifest.get("artifacts")
    if not isinstance(artifacts, dict) or not artifacts:
        raise BundleVerifyError("manifest.artifacts must be a non-empty object")

    # 1) Every manifested artifact exists, is inside the bundle, and matches hash.
    for rel, expected_hash in sorted(artifacts.items()):
        if not isinstance(rel, str) or not isinstance(expected_hash, str):
            raise BundleVerifyError(
                "artifact map entries must be string paths and hashes"
            )
        if len(expected_hash) != 64:
            raise BundleVerifyError(f"bad artifact hash for {rel}")
        path = _resolve_inside(bundle, rel)
        if not path.is_file():
            raise BundleVerifyError(f"manifested artifact missing: {rel}")
        actual = _sha256(path.read_bytes())
        if actual != expected_hash:
            raise BundleVerifyError(
                f"hash mismatch for {rel}: expected {expected_hash}, got {actual}"
            )

    # Manifest must not list itself as an artifact (self-hash trap).
    if "manifest.json" in artifacts:
        raise BundleVerifyError("manifest must not include itself in artifacts")

    # 2) Required public + DDA surfaces exist.
    required = (
        "input/paper.md",
        "output/candidate_paper.md",
        "output/proposed_update.patch",
        "dda/proposal.json",
        "dda/replay_receipt.json",
        "dda/trace.json",
        "events.jsonl",
        "receipts/adversary_handoff.json",
    )
    for rel in required:
        if rel not in artifacts:
            raise BundleVerifyError(f"required artifact not manifested: {rel}")

    source_bytes = _resolve_inside(bundle, "input/paper.md").read_bytes()
    candidate_bytes = _resolve_inside(bundle, "output/candidate_paper.md").read_bytes()
    patch_text = _resolve_inside(bundle, "output/proposed_update.patch").read_text(
        encoding="utf-8"
    )
    proposal_payload = _load_json(_resolve_inside(bundle, "dda/proposal.json"))
    replay_receipt = _load_json(_resolve_inside(bundle, "dda/replay_receipt.json"))
    handoff = _load_json(_resolve_inside(bundle, "receipts/adversary_handoff.json"))

    source_sha = _sha256(source_bytes)
    if source_sha != manifest.get("source_sha256"):
        raise BundleVerifyError("manifest source_sha256 does not match input/paper.md")
    if source_sha != proposal_payload.get("source_sha256"):
        raise BundleVerifyError("proposal source_sha256 does not match frozen input")

    # 3) Reconstruct candidate from frozen input via structural proposal machinery.
    trace = build_constitutive_succession_trace(source_bytes)
    reconstructed, trace_after = apply_log_integrity_repair(source_bytes, trace)
    if reconstructed.candidate_sha256 != proposal_payload.get("candidate_sha256"):
        raise BundleVerifyError(
            "reconstructed candidate hash diverges from proposal.candidate_sha256"
        )
    if reconstructed.candidate_bytes != candidate_bytes:
        raise BundleVerifyError(
            "output/candidate_paper.md does not match reconstruction from frozen input"
        )
    if _sha256(patch_text.encode("utf-8")) != proposal_payload.get("patch_sha256"):
        raise BundleVerifyError("proposed_update.patch hash diverges from proposal")
    if reconstructed.patch_sha256 != proposal_payload.get("patch_sha256"):
        raise BundleVerifyError("reconstructed patch hash diverges from proposal")

    # 4) Module path must resolve inside the bundle (not external generated/).
    module_rel = replay_receipt.get("module_relpath")
    if not isinstance(module_rel, str) or not module_rel.startswith("dda/modules/"):
        raise BundleVerifyError(
            f"module_relpath must be bundle-relative under dda/modules/: {module_rel!r}"
        )
    module_path = _resolve_inside(bundle, module_rel)
    if not module_path.is_file():
        raise BundleVerifyError(f"module missing at {module_rel}")
    module_bytes = module_path.read_bytes()
    module_sha = _sha256(module_bytes)
    if module_sha != replay_receipt.get("module_sha256"):
        raise BundleVerifyError(
            "module bytes do not match replay_receipt.module_sha256"
        )
    if module_rel not in artifacts or artifacts[module_rel] != module_sha:
        raise BundleVerifyError("module is not correctly manifested")

    # 5) Module payload verification (data-only stub).
    text = module_bytes.decode("utf-8")
    if "PAYLOAD = r" not in text:
        raise BundleVerifyError("module is missing PAYLOAD data block")
    # Extract the raw payload string between the first r""" and closing """
    start = text.find('PAYLOAD = r"""')
    if start < 0:
        raise BundleVerifyError("module PAYLOAD fence missing")
    start = text.find('"""', start) + 3
    end = text.find('"""', start)
    if end < 0:
        raise BundleVerifyError("module PAYLOAD fence unclosed")
    payload_text = text[start:end]
    try:
        payload = load_and_assert_payload(payload_text)
    except PaperReplayError as exc:
        raise BundleVerifyError(f"module payload refused: {exc}") from exc
    if payload.get("source_sha256") != source_sha:
        raise BundleVerifyError("module payload source_sha256 mismatch")
    if payload.get("candidate_sha256") != reconstructed.candidate_sha256:
        raise BundleVerifyError("module payload candidate_sha256 mismatch")
    if payload.get("proposal", {}).get("proposal_sha256") not in (
        None,
        reconstructed.proposal_sha256,
    ):
        # Nested proposal may be the full canonical payload without nested hash.
        nested = payload.get("proposal") or {}
        if (
            digest_payload(nested) != reconstructed.proposal_sha256
            and nested.get("candidate_sha256") != reconstructed.candidate_sha256
        ):
            raise BundleVerifyError("module embedded proposal diverges")

    # 6) Full structural replay over reconstructed proposal.
    proposal = _proposal_from_payload(proposal_payload, candidate_bytes, patch_text)
    try:
        verify_repair_replay(
            source_bytes=source_bytes,
            proposal=proposal,
            trace=trace_after,
        )
    except PaperReplayError as exc:
        raise BundleVerifyError(f"repair replay refused: {exc}") from exc

    if proposal.cochain_realization != RealizationStatus.UNRESOLVED.value:
        raise BundleVerifyError("cochain_realization must remain UNRESOLVED")
    if proposal.finding_count_before != 84:
        raise BundleVerifyError("pilot bundle must record 84 unbound findings before")
    if proposal.finding_count_after != 0:
        raise BundleVerifyError("pilot bundle must record 0 unbound findings after")

    # 7) Workflow remains open on I3 (OracleNeeded) for the golden pilot.
    workflow_state = str(
        handoff.get("workflow_state") or manifest.get("workflow_state") or ""
    )
    if (
        "OracleNeeded" not in workflow_state
        and manifest.get("workflow_terminal") != "OracleNeeded"
    ):
        raise BundleVerifyError(
            "pilot verification expects OracleNeeded workflow terminal to remain open"
        )
    if handoff.get("authority_effect") not in ("None", "none", None):
        raise BundleVerifyError("handoff authority_effect must be None")
    if handoff.get("closed") is True:
        # Fabricated closed handoff without eligible I3 is refused.
        if handoff.get("required_independence") == "I3_CROSS_MODEL":
            raise BundleVerifyError(
                "closed I3 handoff is not certifiable from local fabricated receipts"
            )

    return BundleVerifyResult(
        status="REPLAY_PASS",
        source_sha256=source_sha,
        candidate_sha256=reconstructed.candidate_sha256,
        artifact_count=len(artifacts),
        module_relpath=module_rel,
        workflow_state=workflow_state,
        authority_effect="None",
        oracle_needed=True,
    )


__all__ = [
    "BundleVerifyError",
    "BundleVerifyResult",
    "verify_paper_sweep_bundle",
]
