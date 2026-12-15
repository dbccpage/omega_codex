"""Hash-bound EvidenceOnly receipt for Wave E dual-home gates.

AuthorityEffect: None. Emits evidence only; no terminalization or merge authority.
"""

from __future__ import annotations

import hashlib
import json
import subprocess
from pathlib import Path
from typing import Any, Dict, Optional, Sequence


POLICY_REL = "omega_engine_governance/contracts/packets/dual_home_gate_policy.json"


def sha256_bytes(data: bytes) -> str:
    return hashlib.sha256(data).hexdigest()


def sha256_text(text: str) -> str:
    return sha256_bytes(text.encode("utf-8"))


def sha256_file(path: Path) -> Optional[str]:
    if not path.is_file():
        return None
    return sha256_bytes(path.read_bytes())


def sha256_json(obj: Any) -> str:
    payload = json.dumps(obj, sort_keys=True, separators=(",", ":"), ensure_ascii=True)
    return sha256_text(payload)


def git_rev_parse(ref: str, cwd: Optional[Path] = None) -> Optional[str]:
    try:
        out = subprocess.run(
            ["git", "rev-parse", ref],
            capture_output=True,
            text=True,
            encoding="utf-8",
            errors="replace",
            cwd=str(cwd) if cwd else None,
            check=False,
        )
    except Exception:
        return None
    if out.returncode != 0:
        return None
    return out.stdout.strip() or None


def git_show_bytes(ref: str, relpath: str, cwd: Optional[Path] = None) -> Optional[bytes]:
    try:
        out = subprocess.run(
            ["git", "show", f"{ref}:{relpath}"],
            capture_output=True,
            cwd=str(cwd) if cwd else None,
            check=False,
        )
    except Exception:
        return None
    if out.returncode != 0:
        return None
    return out.stdout


def load_policy(path: Optional[Path] = None) -> Dict[str, Any]:
    if path is None:
        path = Path(__file__).resolve().parent / "packets" / "dual_home_gate_policy.json"
    return json.loads(path.read_text(encoding="utf-8"))


def hash_evaluator_modules(
    repo_root: Path,
    module_rels: Sequence[str],
    *,
    ref: Optional[str] = None,
) -> Dict[str, Any]:
    """Hash each evaluator module from working tree or a git ref."""
    files: Dict[str, Optional[str]] = {}
    for rel in module_rels:
        rel_n = rel.replace("\\", "/")
        if ref:
            raw = git_show_bytes(ref, rel_n, cwd=repo_root)
        else:
            p = repo_root / rel_n
            raw = p.read_bytes() if p.is_file() else None
        if raw is not None:
            raw = raw.replace(b"\r\n", b"\n")
            files[rel_n] = sha256_bytes(raw)
        else:
            files[rel_n] = None
    present = {k: v for k, v in files.items() if v}
    digest = sha256_json(present) if present else None
    return {
        "files": files,
        "digest": digest,
        "missing": sorted(k for k, v in files.items() if v is None),
        "source": f"git:{ref}" if ref else "working_tree",
    }


def build_evidence_receipt(
    *,
    repo_root: Path,
    policy: Dict[str, Any],
    baseline_digest: str,
    ok: bool,
    violations: Sequence[str],
    audited_target_hashes: Dict[str, str],
    dependency_set: Sequence[str],
    evaluator_head: Dict[str, Any],
    evaluator_anchor: Optional[Dict[str, Any]],
    anchor_ref: str,
    allow_bootstrap: bool,
    ratchet_report: Dict[str, Any],
    import_report: Dict[str, Any],
) -> Dict[str, Any]:
    base_sha = git_rev_parse(anchor_ref, cwd=repo_root)
    head_sha = git_rev_parse("HEAD", cwd=repo_root)
    policy_hash = sha256_json(policy)
    evaluator_match = False
    if evaluator_anchor and evaluator_anchor.get("digest") and evaluator_head.get("digest"):
        evaluator_match = evaluator_anchor["digest"] == evaluator_head["digest"]

    if allow_bootstrap and not (evaluator_anchor and evaluator_anchor.get("digest")):
        evaluator_locus = "working_tree_bootstrap"
        gate_admission = "BOOTSTRAP_ONLY"
    elif evaluator_match:
        evaluator_locus = "protected_anchor_hash_match"
        gate_admission = "EVALUATOR_BOUND_TO_ANCHOR"
    else:
        evaluator_locus = "working_tree_candidate"
        gate_admission = "CANDIDATE_EVALUATOR"

    receipt = {
        "authority_effect": "None",
        "claim_ceiling": "EvidenceOnly",
        # Wave label is policy-derived (must match policy["wave"]; never hard-coded).
        "wave": policy.get("wave"),
        "policy_version": policy.get("policy_version"),
        "policy_hash": policy_hash,
        "base_sha": base_sha,
        "head_sha": head_sha,
        "anchor_ref": anchor_ref,
        "baseline_digest": baseline_digest,
        "evaluator_hash": evaluator_head.get("digest"),
        "evaluator_hash_anchor": (evaluator_anchor or {}).get("digest"),
        "evaluator_locus": evaluator_locus,
        "evaluator_files_head": evaluator_head.get("files"),
        "audited_target_hashes": dict(sorted(audited_target_hashes.items())),
        "discovered_dependency_set": sorted(set(dependency_set)),
        "ok": ok,
        "violations": list(violations),
        "gate_admission": gate_admission,
        "allow_bootstrap": allow_bootstrap,
        "stub_ratchet": ratchet_report,
        "import_auditor": import_report,
        "receipt_digest": None,
    }
    # Bind the receipt to itself excluding the open digest field.
    body = {k: v for k, v in receipt.items() if k != "receipt_digest"}
    receipt["receipt_digest"] = sha256_json(body)
    return receipt


