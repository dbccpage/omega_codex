"""Resolve a recorded source by collection, relative path, revision and content."""
from collections import defaultdict
import hashlib
import json
import os
from pathlib import Path, PurePosixPath
import re
import subprocess
import tempfile

ROOT = Path(__file__).resolve().parents[1]
PACKAGE = "experiments/computation/from_u0_to_computation/lean4/"
EVIDENCE_REVISION = "85c26cfd3ecf00ef4f7060325b6a7b44210aa797"


def require(condition, message):
    if not condition:
        raise ValueError(str(message))


def digest(data):
    return hashlib.sha256(data).hexdigest()


def tagged_digest(data):
    return "sha256:" + digest(data)


def relative(name):
    p = PurePosixPath(name)
    require(p.parts and not p.is_absolute() and ".." not in p.parts
            and ":" not in name and "\\" not in name, f"invalid source path {name!r}")
    return p


def cache_dir():
    return Path(os.environ.get("COMPUTATION_CACHE", Path(tempfile.gettempdir()) / "omega-computation")).resolve()


def repositories():
    # Unpublished corpus inputs may be supplied separately from this checkout.
    project = Path(os.environ.get("COMPUTATION_SOURCE_ROOT", ROOT.parents[1])).resolve()
    return {"omega_codex": project,
            "formal-math": Path(os.environ.get("COMPUTATION_FORMAL_MATH", project.parent / "formal-math")).resolve(),
            "openai-math": Path(os.environ.get("COMPUTATION_OPENAI_MATH", project.parent / "math")).resolve()}


def revision_bytes(graph, revision, path):
    require(re.fullmatch(r"[0-9a-f]{40}", revision), "invalid revision")
    return subprocess.check_output(["git", "-C", graph["source_root"], "cat-file", "blob",
                                    revision + ":" + str(relative(path))])


def guide_bytes(graph, path):
    return revision_bytes(graph, graph["guide"]["repository_revision"], path)


def valid(path, row):
    return path.is_file() and path.stat().st_size == row["size_bytes"] and digest(path.read_bytes()) == row["sha256"]


def install(path, data):
    path.parent.mkdir(parents=True, exist_ok=True)
    with tempfile.NamedTemporaryFile(dir=path.parent, delete=False) as tmp:
        staged = Path(tmp.name)
        try:
            tmp.write(data)
        except BaseException:
            tmp.close()
            staged.unlink(missing_ok=True)
            raise
    try:
        os.replace(staged, path)
    finally:
        staged.unlink(missing_ok=True)


_objects = {}


def bind_paths(repo, revision, paths):
    """Ask Git for only the referenced tree paths, in a single ordered batch."""
    require(re.fullmatch(r"[0-9a-f]{40}", revision), "invalid revision")
    known = _objects.setdefault((repo, revision), {})
    missing = sorted(set(paths) - known.keys())
    if missing:
        for name in missing:
            relative(name)
            require("\n" not in name and "\r" not in name, "invalid Git path")
        request = "".join(f"{revision}:{name}\n" for name in missing).encode()
        lines = subprocess.check_output(["git", "-C", str(repo), "cat-file",
                                         "--batch-check=%(objecttype) %(objectname)"], input=request).splitlines()
        for name, line in zip(missing, lines, strict=True):
            kind, _, oid = line.partition(b" ")
            known[name] = oid.decode() if kind == b"blob" else None
    return known


def blob_at(repo, revision, path):
    return bind_paths(repo, revision, [path])[path]


def restore_group(repo, entries):
    with subprocess.Popen(["git", "-C", str(repo), "cat-file", "--batch"],
                          stdin=subprocess.PIPE, stdout=subprocess.PIPE) as proc:
        try:
            for row, snap, dest in entries:
                oid = snap["blob"]
                require(blob_at(repo, snap["revision"], snap["path"]) == oid, row["id"])
                proc.stdin.write((oid + "\n").encode("ascii"))
                proc.stdin.flush()
                header = proc.stdout.readline().split()
                require(len(header) == 3 and header[:2] == [oid.encode(), b"blob"], oid)
                data = proc.stdout.read(int(header[2]))
                require(proc.stdout.read(1) == b"\n" and len(data) == row["size_bytes"]
                        and digest(data) == row["sha256"], row["id"])
                install(dest, data)
        finally:
            proc.stdin.close()
        require(proc.wait() == 0, "git cat-file")


def resolve_sources(rows, root=ROOT):
    repos = repositories()
    cache = cache_dir() / "sources"
    reconstructed = 0
    groups = defaultdict(set)
    for row in rows:
        snap = row.get("git_snapshot") or row.get("recovery_git")
        if snap:
            groups[(repos[snap["repository"]], snap["revision"])].add(snap["path"])
    for (repo, revision), paths in groups.items():
        bind_paths(repo, revision, paths)
    pending = defaultdict(list)
    for row in rows:
        snap = row.get("git_snapshot") or row.get("recovery_git")
        owner = row.get("source_repository", snap["repository"] if snap else "omega_codex")
        repo = repos[owner]
        rel = relative(row.get("source_path", snap["path"] if snap else row["path"]))
        logical = relative(row["path"])
        dest = cache / row["sha256"] / logical
        require(re.fullmatch(r"[0-9a-f]{64}", row["sha256"]) and dest.resolve().is_relative_to(cache), logical)
        if snap:
            require(re.fullmatch(r"[0-9a-f]{40}", snap["blob"]) and
                    blob_at(repos[snap["repository"]], snap["revision"], snap["path"]) == snap["blob"],
                    f"unbound revision, path or blob for {row['id']}")
        candidates = ([root.parents[1] / rel] if owner == "omega_codex" else []) + [repo / rel, dest]
        found = next((p for p in dict.fromkeys(candidates) if valid(p, row)), None)
        if found is None and owner == "openai-math" and (repo / rel).is_file():
            public = (repo / rel).read_bytes().replace(b"\r\n", b"\n")
            captured = public.replace(b"\n", b"\r\n")
            if digest(captured) == row["sha256"] and len(captured) == row["size_bytes"]:
                install(dest, captured)
                reconstructed += 1
                found = dest
        if found is None:
            require(snap, f"missing exact {owner} input {rel} ({row['sha256']})")
            pending[repos[snap["repository"]]].append((row, snap, dest))
            found = dest
        row["location"] = str(found)
        if "git_snapshot" in row:
            row["git_snapshot"] = dict(snap, repository=str(repos[snap["repository"]]))
    for repo, entries in pending.items():
        restore_group(repo, entries)
    return reconstructed + sum(map(len, pending.values()))


def load_context(root=ROOT):
    graph = json.loads((root / "computation_dag.json").read_bytes())
    graph["source_root"] = str(repositories()["omega_codex"])
    rows = [json.loads(line) for line in (root / graph["source_inventory"]).read_bytes().splitlines()]
    resolve_sources(rows, root)
    return graph, rows


def source_bytes(row):
    raw = Path(row["location"]).read_bytes()
    require(digest(raw) == row["sha256"], row["path"])
    return raw
