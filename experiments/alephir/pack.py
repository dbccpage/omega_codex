"""Check exact record reconstruction and a negative compression control."""
import hashlib
import json
import sys
from collections import Counter
from pathlib import Path

from aleph_ir.generalize import anti_unify
from aleph_ir.production import canon_record, dumps, pack_records, unpack_records

if not __debug__:
    raise SystemExit("Run without Python optimization to enable assertions")

rows = [json.loads(s) for s in Path(sys.argv[1]).read_text().splitlines()]
print(len(rows), Counter(r["kind"] for r in rows))
assert rows and any(r["kind"] == "theorem" for r in rows)
assert all(r["body_tree"] is not None for r in rows if r["kind"] == "theorem")
assert all(canon_record(r) == r for r in rows)
control = next(r for r in rows if r["name"].endswith(".countdown"))
for records in (rows, [control]):
    archive, account, blob = pack_records(records)
    assert unpack_records(json.loads(blob)) == records
    raw = "".join(dumps(r) + "\n" for r in records).encode()
    print(len(records), account, "raw sha", hashlib.sha256(raw).hexdigest(),
          "packed sha", hashlib.sha256(blob).hexdigest())
    print("packed distinct", len(archive["dictionary"]))
print(anti_unify(["nat", 0], ["nat", 1]))
modules = [Path(mod.__file__) for name, mod in sys.modules.items()
           if name.startswith("aleph_ir") and getattr(mod, "__file__", None)]
print("Loaded aleph_ir source bytes", sum(p.stat().st_size for p in modules),
      sorted(p.name for p in modules))
