"""Pinned source and receipt helpers for stage and relabeling."""
from custody import digest
from custody import require
from io import BytesIO
from support.reader_sources import git_tree
import json
import subprocess


class PinnedFiles:
    def __init__(self, repo, revision):
        self.repo = repo
        self.tree = git_tree(repo, revision)
        self.cache = {}

    def fetch(self, paths):
        names = sorted(set(paths) - self.cache.keys())
        if not names:
            return
        ids = [self.tree[name] for name in names]
        raw = subprocess.check_output(["git","-C",str(self.repo),"cat-file","--batch"],
                                      input=("\n".join(ids)+"\n").encode())
        stream = BytesIO(raw)
        for name, oid in zip(names, ids):
            actual, kind, length = stream.readline().split()
            require((actual.decode(),kind) == (oid,b"blob"),name)
            data = stream.read(int(length))
            require(len(data) == int(length) and stream.read(1) == b"\n",name)
            self.cache[name] = data
        require(stream.read() == b"","unexpected trailing Git data")

    def __getitem__(self, path):
        self.fetch([path])
        return self.cache[path]

    def checked(self, path, expected):
        data = self[path]
        require(digest(data) == expected, f"pinned source digest differs: {path}")
        return data


def declaration_receipt(archive, artifacts):
    path = artifacts.get("receipt_json")
    if not path:
        require(not artifacts.get("lean_theorems"),"declarations with no receipt")
        return None
    record = json.loads(archive[path])
    expected = {**record["import_closure"],record["source"]:record["source_sha256"]}
    archive.fetch(expected)
    require(record["verified"] is True and record["toolchain"] == "leanprover/lean4:v4.33.0"
            and record["source"] == artifacts["lean_file"]
            and all(digest(archive[name]) == value for name,value in expected.items()),path)
    deps = record["dependencies"]
    require(set(deps) == set(artifacts["lean_theorems"]) and len(deps) == record["theorems_checked"],path)
    return {"path":path,"sha256":digest(archive[path]),"source":record["source"],
            "source_sha256":record["source_sha256"],"import_closure":record["import_closure"],
            "declarations_checked":len(deps),"axioms":sorted({a for xs in deps.values() for a in xs})}
