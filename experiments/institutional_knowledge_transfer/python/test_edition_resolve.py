"""Relocation passes; a changed digest, a missing object, and a stale import do not."""
import json

from editions import BASE, ROOT, accepts, failure_kind, resolve_at, sha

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


if __name__ == "__main__":
    main()
