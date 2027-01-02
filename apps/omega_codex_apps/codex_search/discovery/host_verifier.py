"""Host-controlled Lean verifier and typed verification-state firewall.

A worker or source parser can NEVER supply its own exit code, axiom audit, or
``admission_status: "verified"``. Verification receipts are emitted strictly by
executing ``lake env lean`` on the target file and binding the receipt to:
- ``goal_id`` and ``frozen_statement_hash``
- ``repository_revision`` and ``source_blob_hash``
- ``proof_artifact_hash`` (actual file bytes on disk)
- ``lean_toolchain`` and ``dependency_environment_hash``
- ``actual_verifier_command``, ``actual_exit_code``, ``stdout_hash``, ``stderr_hash``
- ``elaborated_theorem_identities`` and ``transitive_axioms`` parsed from ``#print axioms``
"""

from __future__ import annotations

import hashlib
import json
import re
import subprocess
from datetime import datetime, timezone
from pathlib import Path
from typing import Any, Sequence

REPO_ROOT = Path(__file__).resolve().parents[4]
FM_LEAN = REPO_ROOT / "fm" / "lean"

AXIOM_LINE_RE = re.compile(
    r"^'([^']+)'\s+(?:does not depend on any axioms|depends on axioms:\s*\[([^\]]*)\])",
    re.MULTILINE,
)

VALID_EXTRACTION_METHODS = frozenset({"source_parser", "lean_environment", "contract_yaml"})
VALID_ELAB_STATUS = frozenset({"unknown", "success", "failed"})
VALID_AXIOM_STATUS = frozenset({"unknown", "passed", "failed"})
VALID_SOURCE_BINDING = frozenset({"unbound", "matched", "mismatch"})
VALID_ADMISSION_STATUS = frozenset({"candidate", "verified", "rejected"})


def _sha256_bytes(data: bytes) -> str:
    return hashlib.sha256(data).hexdigest()


def _sha256_text(text: str) -> str:
    return _sha256_bytes(text.encode("utf-8"))


def make_verification_fields(
    *,
    extraction_method: str,
    elaboration_status: str = "unknown",
    axiom_audit_status: str = "unknown",
    source_binding_status: str = "unbound",
    verification_receipt_id: str | None = None,
    admission_status: str = "candidate",
) -> dict[str, Any]:
    """Construct validated typed verification fields.

    Enforces the P0 firewall invariant:
    - A ``source_parser`` or ``contract_yaml`` record CANNOT claim
      ``elaboration_status == "success"`` or ``admission_status == "verified"``
      without a host-issued ``verification_receipt_id``.
    - ``admission_status == "verified"`` requires ``elaboration_status == "success"``
      and ``axiom_audit_status == "passed"`` and either ``lean_environment`` or a
      ``verification_receipt_id``.
    """
    if extraction_method not in VALID_EXTRACTION_METHODS:
        raise ValueError(f"Invalid extraction_method: {extraction_method!r}")
    if elaboration_status not in VALID_ELAB_STATUS:
        raise ValueError(f"Invalid elaboration_status: {elaboration_status!r}")
    if axiom_audit_status not in VALID_AXIOM_STATUS:
        raise ValueError(f"Invalid axiom_audit_status: {axiom_audit_status!r}")
    if source_binding_status not in VALID_SOURCE_BINDING:
        raise ValueError(f"Invalid source_binding_status: {source_binding_status!r}")
    if admission_status not in VALID_ADMISSION_STATUS:
        raise ValueError(f"Invalid admission_status: {admission_status!r}")

    if extraction_method != "lean_environment" and verification_receipt_id is None:
        if elaboration_status == "success" or admission_status == "verified":
            raise ValueError(
                f"Refused: {extraction_method!r} cannot self-promote to "
                f"elaboration_status={elaboration_status!r} / admission_status={admission_status!r} "
                "without a host verification_receipt_id."
            )

    if admission_status == "verified":
        if elaboration_status != "success" or axiom_audit_status != "passed":
            raise ValueError(
                "Refused: admission_status='verified' requires elaboration_status='success' "
                "and axiom_audit_status='passed'."
            )
        if extraction_method != "lean_environment" and not verification_receipt_id:
            raise ValueError("Refused: verified admission requires lean_environment or verification_receipt_id.")

    return {
        "extraction_method": extraction_method,
        "elaboration_status": elaboration_status,
        "axiom_audit_status": axiom_audit_status,
        "source_binding_status": source_binding_status,
        "verification_receipt_id": verification_receipt_id,
        "admission_status": admission_status,
    }


def _git_head(root: Path = REPO_ROOT) -> str:
    proc = subprocess.run(
        ["git", "rev-parse", "HEAD"],
        cwd=root,
        capture_output=True,
        text=True,
        check=True,
    )
    return proc.stdout.strip()


def _git_blob_hash(rel_path: str, root: Path = REPO_ROOT) -> str:
    proc = subprocess.run(
        ["git", "ls-files", "-s", "--", rel_path],
        cwd=root,
        capture_output=True,
        text=True,
        check=False,
    )
    for line in proc.stdout.splitlines():
        parts = line.split("\t", 1)[0].split()
        if len(parts) >= 2:
            return parts[1]
    return "untracked"


def compute_dependency_environment_hash(fm_lean: Path = FM_LEAN) -> str:
    """Hash lakefile.toml, lake-manifest.json, and lean-toolchain together."""
    h = hashlib.sha256()
    for name in ("lean-toolchain", "lakefile.toml", "lake-manifest.json"):
        p = fm_lean / name
        h.update(name.encode("utf-8"))
        h.update(b"\0")
        h.update(p.read_bytes() if p.is_file() else b"<missing>")
        h.update(b"\0")
    return h.hexdigest()


def parse_print_axioms_output(stdout: str) -> tuple[list[str], list[str]]:
    """Parse Lean `#print axioms` output lines into theorem identities and transitive axioms."""
    # Lean may wrap long axiom lists across multiple lines inside `[...]`.
    # Normalize wrapped lines inside brackets before regex matching.
    normalized = re.sub(r"\n\s+", " ", stdout)
    theorems: list[str] = []
    axioms_set: set[str] = set()
    for match in AXIOM_LINE_RE.finditer(normalized):
        thm = match.group(1).strip()
        raw_axs = match.group(2)
        theorems.append(thm)
        if raw_axs is not None and raw_axs.strip():
            for ax in raw_axs.split(","):
                cleaned = ax.strip()
                if cleaned:
                    axioms_set.add(cleaned)
    return theorems, sorted(axioms_set)


def execute_host_lean_verifier(
    *,
    goal_id: str,
    frozen_statement: str,
    target_rel_path: str,
    allowed_axioms: Sequence[str] = ("propext", "Quot.sound"),
    expected_theorems: Sequence[str] = (),
    fm_lean: Path = FM_LEAN,
    repo_root: Path = REPO_ROOT,
) -> dict[str, Any]:
    """Execute the host Lean verifier (`lake env lean`) and emit a bound VerificationReceipt."""
    abs_target = (repo_root / target_rel_path).resolve()
    if not abs_target.is_file():
        raise FileNotFoundError(f"Verifier target does not exist: {target_rel_path}")
    rel_to_fm = abs_target.relative_to(fm_lean.resolve()).as_posix()

    proof_bytes = abs_target.read_bytes()
    proof_artifact_hash = _sha256_bytes(proof_bytes)
    repo_rev = _git_head(repo_root)
    source_blob_hash = _git_blob_hash(target_rel_path.replace("\\", "/"), repo_root)
    toolchain = (
        (fm_lean / "lean-toolchain").read_text(encoding="utf-8", errors="replace").strip()
        if (fm_lean / "lean-toolchain").is_file()
        else "unknown"
    )
    dep_env_hash = compute_dependency_environment_hash(fm_lean)
    cmd = ["lake", "env", "lean", rel_to_fm]

    proc = subprocess.run(
        cmd,
        cwd=fm_lean,
        capture_output=True,
        text=True,
        encoding="utf-8",
        errors="replace",
        check=False,
    )
    stdout_hash = _sha256_text(proc.stdout)
    stderr_hash = _sha256_text(proc.stderr)
    theorems, axioms = parse_print_axioms_output(proc.stdout)

    allowed_set = set(allowed_axioms)
    has_sorry = "sorryAx" in axioms
    disallowed = [a for a in axioms if a not in allowed_set]
    missing_expected = [t for t in expected_theorems if not any(th == t or th.endswith("." + t) for th in theorems)]

    if (
        proc.returncode == 0
        and len(theorems) > 0
        and not has_sorry
        and not disallowed
        and not missing_expected
    ):
        disposition = "VERIFIED_BY_HOST"
    else:
        disposition = "REJECTED"

    receipt_payload: dict[str, Any] = {
        "schema": "aleph_host_verification_receipt/v1",
        "issued_by": "host_lean_verifier",
        "issued_at_utc": datetime.now(timezone.utc).isoformat(),
        "goal_id": goal_id,
        "frozen_statement_hash": _sha256_text(frozen_statement),
        "repository_revision": repo_rev,
        "target_path": target_rel_path.replace("\\", "/"),
        "source_blob_hash": source_blob_hash,
        "proof_artifact_hash": proof_artifact_hash,
        "lean_toolchain": toolchain,
        "dependency_environment_hash": dep_env_hash,
        "actual_verifier_command": " ".join(cmd),
        "actual_exit_code": int(proc.returncode),
        "stdout_hash": stdout_hash,
        "stderr_hash": stderr_hash,
        "elaborated_theorem_identities": theorems,
        "transitive_axioms": axioms,
        "axiom_policy": {
            "allowed_axioms": sorted(allowed_set),
            "forbid_sorry": True,
            "disallowed_axioms_observed": disallowed,
            "missing_expected_theorems": missing_expected,
        },
        "verification_disposition": disposition,
    }
    binding_material = json.dumps(
        {
            k: receipt_payload[k]
            for k in (
                "goal_id",
                "frozen_statement_hash",
                "repository_revision",
                "source_blob_hash",
                "proof_artifact_hash",
                "dependency_environment_hash",
                "actual_verifier_command",
                "actual_exit_code",
                "stdout_hash",
                "stderr_hash",
                "transitive_axioms",
                "verification_disposition",
            )
        },
        sort_keys=True,
    )
    receipt_payload["receipt_id"] = f"VER-{_sha256_text(binding_material)[:16]}"
    return receipt_payload


def verify_receipt_binding(
    receipt: dict[str, Any],
    *,
    expected_goal_id: str | None = None,
    expected_artifact_hash: str | None = None,
) -> bool:
    """Validate that a host verification receipt is structurally complete, bound, and VERIFIED_BY_HOST."""
    required = (
        "schema",
        "issued_by",
        "receipt_id",
        "goal_id",
        "frozen_statement_hash",
        "repository_revision",
        "source_blob_hash",
        "proof_artifact_hash",
        "lean_toolchain",
        "dependency_environment_hash",
        "actual_verifier_command",
        "actual_exit_code",
        "stdout_hash",
        "stderr_hash",
        "elaborated_theorem_identities",
        "transitive_axioms",
        "axiom_policy",
        "verification_disposition",
    )
    if any(k not in receipt for k in required):
        return False
    if receipt.get("schema") != "aleph_host_verification_receipt/v1":
        return False
    if receipt.get("issued_by") != "host_lean_verifier":
        return False
    if expected_goal_id is not None and receipt.get("goal_id") != expected_goal_id:
        return False
    if expected_artifact_hash is not None and receipt.get("proof_artifact_hash") != expected_artifact_hash:
        return False

    binding_material = json.dumps(
        {
            k: receipt[k]
            for k in (
                "goal_id",
                "frozen_statement_hash",
                "repository_revision",
                "source_blob_hash",
                "proof_artifact_hash",
                "dependency_environment_hash",
                "actual_verifier_command",
                "actual_exit_code",
                "stdout_hash",
                "stderr_hash",
                "transitive_axioms",
                "verification_disposition",
            )
        },
        sort_keys=True,
    )
    expected_rid = f"VER-{_sha256_text(binding_material)[:16]}"
    if receipt.get("receipt_id") != expected_rid:
        return False

    if receipt.get("actual_exit_code") != 0:
        return False
    if "sorryAx" in (receipt.get("transitive_axioms") or []):
        return False
    if not receipt.get("elaborated_theorem_identities"):
        return False
    return receipt.get("verification_disposition") == "VERIFIED_BY_HOST"
