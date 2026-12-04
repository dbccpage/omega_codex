"""Relocation passes; a changed digest, a missing object, and a stale import do not."""
import json

from current_audit import PR589_FAILURES, current_report
from editions import ARCHIVE, BASE, LGGR_ARCHIVE, OUT, RECORDED_ARCHIVE, RECORDED_LGGR, ROOT, accepts, failure_kind, resolve_at, sha

RECEIPT = "dag/derivations/integration/evidence/lean_receipts/retention_and_refusal_verification.json"


def main():
    live = (ROOT / RECEIPT).read_bytes()
    moved = resolve_at(BASE, RECEIPT, sha(live))
    if not (moved["status"] == "relocated" and accepts(moved) and "/evidence/" not in moved["path"]):
        raise SystemExit(f"relocation failed: { {k: moved[k] for k in moved if k != 'data'} }")
    agents = (ROOT / "AGENTS.md").read_bytes()
    changed = resolve_at(BASE, "AGENTS.md", sha(agents))
    if accepts(changed) or changed["status"] != "changed":
        raise SystemExit(f"changed digest was accepted: {changed['status']}")
    missing = resolve_at(BASE, "dag/no-such-edition-object.json", "0" * 64)
    if accepts(missing) or missing["status"] != "missing":
        raise SystemExit(f"missing object was accepted: {missing['status']}")
    receipt = json.loads(resolve_at(BASE, moved["path"])["data"])
    source = next(iter(receipt["import_closure"]))
    stale = resolve_at(BASE, source, "ab" * 32)
    if accepts(stale) or failure_kind(stale, role="import") != "stale_import":
        raise SystemExit(f"stale import was accepted: {failure_kind(stale, role='import')}")
    print("PASS relocation; changed digest, missing object, and stale import rejected")
    print(f"relocated {RECEIPT} -> {moved['path']}")
    print(f"stale import {source}")
    manifest = json.loads((OUT / "source_manifest.json").read_text(encoding="utf-8"))
    for archive, recorded in ((ARCHIVE, RECORDED_ARCHIVE), (LGGR_ARCHIVE, RECORDED_LGGR)):
        archived = next(row for row in manifest["file_hashes"] if row["path"].startswith(f"{recorded}/"))
        relative = archived["path"].removeprefix(f"{recorded}/")
        current = (archive / relative).as_posix()
        moved_archive = resolve_at("HEAD", archived["path"], archived["sha256"])
        historical_archive = resolve_at(BASE, current, archived["sha256"])
        if (moved_archive["status"], moved_archive["path"]) != ("relocated", current):
            raise SystemExit("Current archive lookup lost its source binding")
        if (historical_archive["status"], historical_archive["path"]) != ("relocated", archived["path"]):
            raise SystemExit("Historical archive lookup lost its source binding")
    row = next(item for item in manifest["file_hashes"] if item["path"] == "AGENTS.md")
    at_head = resolve_at("HEAD", row["path"], row["sha256"])
    at_base = resolve_at(BASE, row["path"], row["sha256"])
    if at_head["status"] != "changed" or at_head["revision"] != "HEAD" or at_base["status"] != "exact":
        raise SystemExit("AGENTS.md no longer separates HEAD from the historical base")
    report = current_report("HEAD")
    if report["revision"] != "HEAD" or report["edition_report_written"] is not False:
        raise SystemExit("current report is not an unwritten HEAD audit")
    if report["historical_failures_from_pr_589"] != list(PR589_FAILURES):
        raise SystemExit("the three #589 failures were dropped")
    got = next((item for item in report["changed_bytes"] if item["path"] == row["path"]), None)
    expected = {"path": row["path"], "recorded_sha256": row["sha256"], "live_sha256": at_head["sha256"],
                "bytes": len(at_head["data"]), "revision": "HEAD"}
    if got != expected:
        raise SystemExit(f"HEAD manifest row was not resolved in HEAD: {got}")
    historical = resolve_at(BASE, RECEIPT, sha(live))
    listed = [item for item in report["moved_paths"] if item["path"] == RECEIPT]
    if historical["status"] != "relocated" or listed != [{
            "path": RECEIPT, "resolved_path": historical["path"], "sha256": sha(live), "revision": BASE}]:
        raise SystemExit(f"historical relocation was replaced: {listed}")
    print("PASS current HEAD audit resolves manifest rows in HEAD")


if __name__ == "__main__":
    main()
