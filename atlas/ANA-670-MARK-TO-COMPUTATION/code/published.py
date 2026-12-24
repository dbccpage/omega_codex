"""Read original local evidence cited by the published receipts at its recorded revision."""
import subprocess
from pathlib import Path

from custody import ROOT, EVIDENCE_REVISION, cache_dir, install, relative, require, blob_at
import hashlib


class PublishedInputs:
    """Current records and source collections, with dated code and notes for historical checks."""

    parents = ROOT.parents

    def __truediv__(self, name):
        rel = relative(str(name).replace("\\", "/"))
        if rel.parts[0] != "code" and not (rel.parts[0] == "derivations" and rel.suffix == ".md"):
            return ROOT / rel
        return self.historical(rel)

    def historical(self, name):
        rel = relative(str(name).replace("\\", "/"))
        path = "experiments/computation/" + rel.as_posix()
        oid = blob_at(ROOT.parents[3], EVIDENCE_REVISION, path)
        require(oid, f"unregistered historical input {path}")
        cache = cache_dir() / "published" / EVIDENCE_REVISION / rel
        if cache.is_file():
            data = cache.read_bytes()
            if hashlib.sha1(b"blob " + str(len(data)).encode() + b"\0" + data).hexdigest() == oid:
                return cache
        data = subprocess.check_output(["git", "-C", str(ROOT.parents[3]), "cat-file", "blob", oid])
        require(hashlib.sha1(b"blob " + str(len(data)).encode() + b"\0" + data).hexdigest() == oid, path)
        install(cache, data)
        return cache


PUBLISHED = PublishedInputs()
