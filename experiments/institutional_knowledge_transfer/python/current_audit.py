"""Report edition drift. This module does not write a validation, inventory, or edition receipt."""
import json

from editions import BASE, NAMED, OUT, PUBLISHED, ROOT, edition_path, git_blob, resolve_at, sha

STUDY = "experiments/institutional_knowledge_transfer"
RECEIPTS = (
    "dag/derivations/integration/evidence/lean_receipts/retention_and_refusal_verification.json",
    "dag/derivations/12_reasoning/evidence/lean_receipts/reasoning_report_descent_verification.json",
    "dag/derivations/12_reasoning/evidence/lean_receipts/reasoning_report_closure_verification.json",
    "dag/derivations/09_information/evidence/lean_receipts/side_record_minimum_verification.json",
    "dag/derivations/09_information/evidence/lean_receipts/wdp_sequential_retention_verification.json",
    "dag/derivations/cw_migration/evidence/lean_receipts/observer_completion_verification.json",
    "dag/derivations/cw_migration/evidence/lean_receipts/benchmark_warrant_verification.json",
    "dag/derivations/cw_migration/evidence/lean_receipts/institutions_core_verification.json",
    "dag/derivations/cw_migration/evidence/lean_receipts/minimum_rsi_verification.json",
    "dag/derivations/cw_migration/evidence/lean_receipts/pairwise_global_obstruction_verification.json",
    "dag/derivations/cw_migration/evidence/lean_receipts/adaptive_queries_verification.json",
    "dag/derivations/cw_migration/evidence/paper003_bell_verification.json",
)
# The three failures recorded by merged PR #589. Kept here so a later passing mode does not erase them.
PR589_FAILURES = (
    {"name": "historical_current_validator", "command": f"python -B {STUDY}/python/validate.py",
     "exit_code": 1, "outcome": "source_custody fails on AGENTS.md digest drift before overall validation"},
    {"name": "historical_current_formal_driver",
     "command": f"python -B {STUDY}/audit/formal/python/replay.py --lean <pinned-lean>",
     "exit_code": 1,
     "outcome": "Historical commit 245a3c53 lacks the migrated evidence/ path of retention_and_refusal_verification.json"},
    {"name": "lggr_current_inventory",
     "command": f"python -B {STUDY}/audit/lggr/python/audit_sources.py --check",
     "exit_code": 1, "outcome": "sources.json differs from independently reconstructed content on the current tree"},
)


def _live_bytes(rel):
    path = ROOT / edition_path(rel)
    if path.is_file():
        return path.read_bytes()
    direct = ROOT / rel
    return direct.read_bytes() if direct.is_file() else None


def current_report(revision):
    manifest = json.loads((OUT / "source_manifest.json").read_text(encoding="utf-8"))
    changed, moved = [], []
    seen_moves = set()
    for row in manifest["file_hashes"]:
        rel, recorded = row["path"], row["sha256"]
        live = _live_bytes(rel)
        live_sha = sha(live) if live is not None else None
        # HEAD is the named revision. The historical base must not stand in for it.
        found = resolve_at(revision, rel, recorded)
        if found["status"] == "relocated" and rel not in seen_moves:
            seen_moves.add(rel)
            moved.append({"path": rel, "resolved_path": found["path"], "sha256": recorded,
                          "revision": found["revision"]})
        elif found["status"] == "changed":
            changed.append({"path": rel, "recorded_sha256": recorded, "live_sha256": found["sha256"],
                            "bytes": len(found["data"]), "revision": found["revision"]})
        elif live_sha is not None and live_sha != recorded:
            changed.append({"path": rel, "recorded_sha256": recorded, "live_sha256": live_sha,
                            "bytes": len(live)})
    for rel in RECEIPTS:
        live = _live_bytes(rel)
        if live is None:
            continue
        found = resolve_at(BASE, rel, sha(live))
        if found["status"] == "relocated" and rel not in seen_moves:
            seen_moves.add(rel)
            moved.append({"path": rel, "resolved_path": found["path"], "sha256": sha(live),
                          "revision": BASE})
    claims = json.loads((OUT / "audit/formal/claims.json").read_text(encoding="utf-8"))
    stale, unsupported = [], []
    blobs = {}
    for claim in claims:
        loc = claim["source_locations"][0]
        rel = str(edition_path(loc["path"]))
        if rel not in blobs:
            blobs[rel] = _live_bytes(rel)
            if blobs[rel] is None:
                blobs[rel] = git_blob(revision, rel)
        data = blobs[rel]
        if data is None:
            unsupported.append({"claim_id": claim["claim_id"], "path": rel, "reason": "missing"})
            continue
        lines = data.decode("utf-8-sig").splitlines()
        number = loc["line"]
        if not isinstance(number, int) or not 1 <= number <= len(lines):
            stale.append({"claim_id": claim["claim_id"], "path": rel, "line": number, "reason": "line_absent"})
        elif claim["source_statement"] not in lines[number - 1]:
            stale.append({"claim_id": claim["claim_id"], "path": rel, "line": number, "reason": "statement_absent"})
    return {"mode": "current", "revision": revision, "published_bundle": PUBLISHED,
            "working_sources": BASE, "comparison_sources": NAMED, "edition_report_written": False,
            "historical_failures_from_pr_589": list(PR589_FAILURES),
            "changed_bytes": changed, "moved_paths": moved, "stale_spans": stale,
            "unsupported_claims": unsupported}
