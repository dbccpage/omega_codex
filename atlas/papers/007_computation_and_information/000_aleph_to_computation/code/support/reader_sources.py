"""Pinned source and receipt helpers for reader sources."""
import hashlib
import subprocess


def git_tree(repo, revision):
    listing = subprocess.check_output(["git", "-C", str(repo), "ls-tree", "-rz", revision])
    tree = {}
    for line in listing.split(b"\0"):
        if line:
            head, name = line.split(b"\t", 1)
            _, kind, oid = head.split()
            if kind == b"blob":
                tree[name.decode()] = oid.decode()
    return tree


def version_bytes(graph, row):
    raw = subprocess.check_output(["git", "-C", graph["source_root"], "cat-file", "blob", row["git_blob"]])
    if len(raw) != row["size_bytes"] or hashlib.sha256(raw).hexdigest() != row["sha256"]:
        raise ValueError(row["path"])
    return raw
