import hashlib
import json
import os
import sys
from pathlib import Path

def configure(root):
    if os.name != "nt":
        return
    os.environ["TC_ROOT"] = str(root)
    for d in ("proof/seed_atlas/driver", "proof/seed_atlas/cert", "proof/theorems/TC_triple_classification/family_neighbourhoods", "TripleClassification/certifier/certifier/pr4"):
        sys.path.insert(0, str(root / d))
    import run
    original_binding = run.binding
    def portable_binding(atlas):
        record = original_binding(atlas)
        record.pop("id")
        source = record["sources"]
        record["sources"] = {Path(k).as_posix(): v for k, v in source.items()}
        if len(record["sources"]) != len(source):
            raise ValueError("path collision")
        record["id"] = hashlib.sha256(json.dumps(record, sort_keys=True).encode()).hexdigest()
        return record
    run.binding = portable_binding
