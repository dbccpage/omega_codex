"""Verify the compiled repair API against the Wave 2 source crosswalk.

From fm/lean, run
  lake env lean verification/RepairContracts.lean | python3 ../code/check_repair_contracts.py
"""

import hashlib
import json
import subprocess
import sys
from pathlib import Path


REPOSITORY = Path(__file__).resolve().parents[2]
VERIFICATION = REPOSITORY / "fm" / "lean" / "verification"


def current_identifier(source, old):
    for earlier, replacement in source.get("renamed", {}).items():
        if old == earlier or old.startswith(earlier + "."):
            return source["namespace"] + "." + replacement + old[len(earlier):]
    return source["namespace"] + "." + old


def verify(compiled):
    manifest = json.loads((VERIFICATION / "repair-contracts.json").read_text())
    if manifest["schema"] != "aleph.repair-declaration-crosswalk.v1":
        raise ValueError("unknown repair declaration crosswalk")
    passage = manifest["passage"]
    for source in [passage, *manifest["sources"]]:
        if (REPOSITORY / source["source"]).exists():
            raise ValueError(f"retired source still exists at {source['source']}")
        if not (REPOSITORY / source["owner"]).is_file():
            raise ValueError(f"principal source missing at {source['owner']}")
    passage_blob = subprocess.check_output(
        ["git", "hash-object", passage["owner"]], cwd=REPOSITORY, text=True
    ).strip()
    if passage_blob != passage["sourceBlob"]:
        raise ValueError("passage machine differs from its retired source blob")

    stable = 0
    specialized = 0
    for source in manifest["sources"]:
        identifiers = source["identifiers"]
        if len(set(identifiers)) != len(identifiers):
            raise ValueError(f"duplicate identifier for {source['namespace']}")
        specializations = source.get("specialized", {})
        matched = []
        for old in sorted(identifiers):
            if old in specializations:
                target = specializations[old]
                if target["name"] not in compiled or not (REPOSITORY / target["owner"]).is_file():
                    raise ValueError(f"missing canonical specialization for {source['namespace']}.{old}")
                specialized += 1
            else:
                name = current_identifier(source, old)
                if name not in compiled:
                    raise ValueError(f"missing compiled declaration {name}")
                matched.append([name, compiled[name]])
        payload = json.dumps(matched, ensure_ascii=False, separators=(",", ":")).encode()
        if hashlib.sha256(payload).hexdigest() != source["matchedTypesSha256"]:
            raise ValueError(f"elaborated contract changed in {source['namespace']}")
        stable += len(matched)
    return stable, specialized


if __name__ == "__main__":
    try:
        exported = {}
        for line in sys.stdin:
            row = json.loads(line)
            name = row["name"]
            if name in exported:
                raise ValueError(f"duplicate compiled declaration {name}")
            exported[name] = row["type"]
        stable, specialized = verify(exported)
    except (KeyError, OSError, ValueError, subprocess.CalledProcessError) as error:
        raise SystemExit(f"repair contract verification failed: {error}") from error
    print(
        f"{stable + specialized} original compiler exports accounted for. "
        f"{stable} elaborated types match and {specialized} original contracts specialize."
    )
