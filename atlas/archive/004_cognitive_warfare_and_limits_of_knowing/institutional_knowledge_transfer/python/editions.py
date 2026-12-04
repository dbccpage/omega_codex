"""Compare pinned working and named-source editions without changing either checkout."""
import hashlib
import json
import subprocess
from pathlib import Path, PurePosixPath

OUT = Path(__file__).resolve().parents[1]
ROOT = OUT.parents[3]
BASE = "245a3c538d1235f2f9640addec3c96afbcb653d3"
NAMED = "18104e53a94f4f4bd585a6f6f81a24b3aa73230e"
INPUTS = [
    {"input":"Original task with Markdown", "filename":"pasted-text-1.txt", "sha256":"59ded1bfa48d93ae579f2c7d7aca8c746d11cfda7144404f391c036da76e858e"},
    {"input":"Key document with export header", "filename":"Pasted text.txt", "sha256":"e01afd2d6ac81293091708b90b885a38ffdd6b68528354e2743786ce03c698da"}
]

ARCHIVE = PurePosixPath("atlas/archive/004_cognitive_warfare_and_limits_of_knowing")
RECORDED_ARCHIVE = PurePosixPath("atlas/archive/100_cognitive_warfare")
TRANSFER = ARCHIVE / "institutional_knowledge_transfer"
RECORDED_TRANSFER = PurePosixPath("experiments/institutional_knowledge_transfer")
DARKENING = ARCHIVE / "institutional_darkening"
RECORDED_DARKENING = PurePosixPath("experiments/institutional_dark_age")
FORMER_SOURCES = PurePosixPath("atlas/sources/cognitive_warfare")
LGGR_ARCHIVE = PurePosixPath("atlas/archive/005_local_green_global_red_lggr")
RECORDED_LGGR = PurePosixPath("atlas/archive/100_lggr")
OWED_EDITION = ARCHIVE / "lean4_owed_OWE-8032"
OWED_SOURCES = PurePosixPath("dag/derivations/cw_migration/source/lean4_owed_OWE-8032")


def edition_path(name):
    path = PurePosixPath(name)
    for old, current in ((RECORDED_TRANSFER, TRANSFER), (RECORDED_DARKENING, DARKENING), (FORMER_SOURCES, ARCHIVE), (RECORDED_ARCHIVE, ARCHIVE), (RECORDED_LGGR, LGGR_ARCHIVE)):
        if path.is_relative_to(old):
            path = current / path.relative_to(old)
            break
    if path.is_relative_to(OWED_EDITION):
        return OWED_SOURCES / path.relative_to(OWED_EDITION)
    return path


PUBLISHED = "4562c2996d3d0ce892257a4d26b6da116e545540"


def git(*args):
    return subprocess.check_output(["git",*args],cwd=ROOT)
def sha(raw): return hashlib.sha256(raw).hexdigest()
def git_file(rev, name): return git("show",rev+":"+name)


def recorded_lggr_packages():
    names = git("ls-tree", "-d", "--name-only", f"{BASE}:{RECORDED_LGGR}").decode().splitlines()
    return [str(RECORDED_LGGR / name) for name in names if PurePosixPath(name).match("0[1-8]0_*")]


def git_blob(rev, path):
    """Raw blob bytes. Missing paths return None and never substitute a later file."""
    proc = subprocess.run(
        ["git", "-c", "core.autocrlf=false", "cat-file", "blob", f"{rev}:{path}"],
        cwd=ROOT, capture_output=True)
    if proc.returncode != 0:
        return None
    return proc.stdout


def evidence_candidates(path):
    """Same-digest moves that insert or drop one evidence/ segment.

    Path depth is the ceiling. A same-filename walk of the whole tree is the
    upgrade if a move is not an evidence/ insertion; common names make that walk
    read every matching blob.
    """
    candidates = []
    if "/evidence/" in path:
        candidates.append(path.replace("/evidence/", "/", 1))
    parts = path.split("/")
    for i in range(1, len(parts)):
        alt = "/".join(parts[:i] + ["evidence"] + parts[i:])
        if alt not in candidates:
            candidates.append(alt)
    return candidates


def resolve_at(rev, path, expected=None):
    """Locate `path` in `rev`. Identical bytes at an evidence/ move are a relocation.

    A path that is present with a different digest is `changed` and is not replaced.
    An import with that outcome is a stale import. A digest found nowhere is `missing`.
    """
    data = git_blob(rev, path)
    if data is not None:
        got = sha(data)
        if expected is None or got == expected:
            return {"status": "exact", "revision": rev, "path": path, "sha256": got, "data": data}
        return {"status": "changed", "revision": rev, "path": path, "sha256": got,
                "expected": expected, "data": data}
    if expected is None:
        return {"status": "missing", "revision": rev, "path": path, "expected": None}
    candidates = evidence_candidates(path)
    current = edition_path(path).as_posix()
    if current != path:
        candidates.insert(0, current)
    elif PurePosixPath(path).is_relative_to(TRANSFER):
        candidates.insert(0, (RECORDED_TRANSFER / PurePosixPath(path).relative_to(TRANSFER)).as_posix())
    elif PurePosixPath(path).is_relative_to(ARCHIVE):
        candidates.insert(0, (RECORDED_ARCHIVE / PurePosixPath(path).relative_to(ARCHIVE)).as_posix())
    elif PurePosixPath(path).is_relative_to(LGGR_ARCHIVE):
        candidates.insert(0, (RECORDED_LGGR / PurePosixPath(path).relative_to(LGGR_ARCHIVE)).as_posix())
    for alt in candidates:
        alt_data = git_blob(rev, alt)
        if alt_data is not None and sha(alt_data) == expected:
            return {"status": "relocated", "revision": rev, "path": alt, "requested": path,
                    "sha256": expected, "data": alt_data}
    return {"status": "missing", "revision": rev, "path": path, "expected": expected}


def accepts(found):
    return found["status"] in {"exact", "relocated"}


def failure_kind(found, role="file"):
    if found["status"] == "changed" and role == "import":
        return "stale_import"
    return found["status"]


def record():
    dag="dag/derivation_dag.json"
    original,extra=[json.loads(git_file(k,dag)) for k in (BASE,NAMED)]
    a,b=[{n["id"]:n for n in j["nodes"]} for j in (original,extra)]
    notes={
      "DER-16103":"Clique bound and strict pentagon. Its largest clique has two elements, yet the pentagon requires three colors.",
      "DER-16107":"Fixed later report uses the very same coloring criterion as DER-11010. The separate all-later-reports quantifier changes the task and yields a different count.",
      "DER-16111":"Block coding and memoryless rate on explicit source/channel terms. The current experiments are single use and worst case.",
      "DER-16117":"Minimum width for a surjective three-way reading; a comparison to the width of a three-color code.",
      "DER-16119":"Exact capacity for arbitrary full binary histories. Our teaching tasks constrain the rule family."
    }
    blobs={}
    for k in notes:
        n=b[k]; src=n["artifacts"]["lean_file"];p=git_file(NAMED,src)
        blobs[k]=dict(title=n["title"],statement=n["statement"],lean_file=src,
                      lean_declarations=n["artifacts"]["lean_theorems"],sha256=sha(p),assessment=notes[k])
    required=recorded_lggr_packages()+["atlas/archive/100_cognitive_warfare","experiments/institutional_dark_age","lean4/Reasoning","lean4/CognitiveWarfare","code/cognitive_warfare"]
    same=[]
    for d in required:
        x,y=(git("rev-parse",rev+":"+d).decode().strip() for rev in [BASE,NAMED])
        same.append(dict(directory=d,working_tree_object=x,named_tree_object=y,equal=x==y))
    return dict(working_revision=BASE,named_source_revision=NAMED,canonical_path=dag,
                worktree_dag_nodes=len(a),named_source_dag_nodes=len(b),working_dag_sha256=sha(git_file(BASE,dag)),
                named_dag_sha256=sha(git_file(NAMED,dag)),directory_comparison=same,newer_related_rows=blobs,
                state_before_work="Working index and tracked files clean; untracked .local-gate/ pre-existed. Named checkout tracked files clean. Output initially absent.",
                byte_comparison="Git tree and blob identity at the two recorded revisions. Exact live source hashes of the working edition are inventoried separately.",
                external_inputs=INPUTS)

if __name__=="__main__":
    dest=OUT/"receipts/editions.json"
    dest.write_text(json.dumps(record(),indent=2)+"\n",encoding="utf-8")
