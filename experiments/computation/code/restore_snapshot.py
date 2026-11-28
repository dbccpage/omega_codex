"""Materialize missing frozen research inputs from verified local Git objects."""
from collections import defaultdict
import hashlib
import json
from pathlib import Path, PurePosixPath
import re
import subprocess
import tempfile

ROOT = Path(__file__).resolve().parents[1]


def materialize(graph, sources):
    cache = Path(tempfile.gettempdir()).resolve() / ("omega-computation-" + graph["guide"]["sha256"][:16])
    pending = defaultdict(list)
    for row in sources:
        item = row.get("git_snapshot")
        if item is None:
            continue
        rel = PurePosixPath(row["path"])
        if rel.is_absolute() or ".." in rel.parts or "\\" in str(rel) or ":" in str(rel):
            raise ValueError(row["path"])
        target = cache.joinpath(*rel.parts).resolve()
        if not target.is_relative_to(cache) or target != Path(row["location"]).resolve():
            raise ValueError("invalid cache destination for " + row["id"])
        if target.is_file() and hashlib.sha256(target.read_bytes()).hexdigest() == row["sha256"]:
            continue
        repo = Path(item["repository"])
        rev = item["revision"]
        if not re.fullmatch(r"[0-9a-f]{40}", rev) or not re.fullmatch(r"[0-9a-f]{40}", item["blob"]):
            raise ValueError("invalid Git object identifier")
        pending[(repo, rev)].append((row, item, target))

    total = 0
    for (repo, rev), entries in pending.items():
        listing = subprocess.check_output(["git", "-C", str(repo), "ls-tree", "-rz", rev])
        tree = {}
        for entry in listing.split(b"\0"):
            if entry:
                head, path = entry.split(b"\t", 1)
                mode, kind, oid = head.split()
                if kind == b"blob":
                    tree[path.decode("utf8")] = oid.decode("ascii")
        with subprocess.Popen(["git", "-C", str(repo), "cat-file", "--batch"],
                              stdin=subprocess.PIPE, stdout=subprocess.PIPE) as proc:
            try:
                for row, item, target in entries:
                    oid = item["blob"]
                    if tree.get(item["path"]) != oid:
                        raise ValueError("reference differs at " + row["id"])
                    proc.stdin.write((oid + "\n").encode("ascii"))
                    proc.stdin.flush()
                    header = proc.stdout.readline().split()
                    if len(header) != 3 or header[:2] != [oid.encode("ascii"), b"blob"]:
                        raise ValueError("missing Git object for " + row["id"])
                    data = proc.stdout.read(int(header[2]))
                    if (proc.stdout.read(1) != b"\n" or len(data) != row["size_bytes"] or
                            hashlib.sha256(data).hexdigest() != row["sha256"]):
                        raise ValueError("snapshot bytes differ for " + row["id"])
                    target.parent.mkdir(parents=True, exist_ok=True)
                    with tempfile.NamedTemporaryFile(dir=target.parent, delete=False) as tmp:
                        staged = Path(tmp.name)
                        try:
                            tmp.write(data)
                        except BaseException:
                            tmp.close()
                            staged.unlink(missing_ok=True)
                            raise
                    try:
                        staged.replace(target)
                    finally:
                        staged.unlink(missing_ok=True)
                    total += 1
            finally:
                proc.stdin.close()
            if proc.wait():
                raise ValueError("git cat-file failed")
    return total


if __name__ == "__main__":
    graph = json.loads((ROOT / "computation_dag.json").read_bytes())
    rows = [json.loads(line) for line in (ROOT / graph["source_inventory"]).read_bytes().splitlines()]
    print("Restored", materialize(graph, rows), "hash-verified files in the temporary snapshot cache.")
