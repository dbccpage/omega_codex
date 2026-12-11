"""Check the FM math root inventory and print the evidence for a source's home."""
import argparse
import csv
import gzip
import hashlib
import json
import os
from collections import Counter, defaultdict
from contextlib import contextmanager, nullcontext
from pathlib import Path
import re
import subprocess
import sys
import tempfile
from typing import NamedTuple

MATH = Path(__file__).resolve().parents[1] / "lean" / "Math"
# Bound Git's pack windows and delta cache when inspecting the math source index.
INDEX_GIT = ["git", "-c", "core.packedGitWindowSize=8m", "-c", "core.packedGitLimit=24m",
             "-c", "core.deltaBaseCacheLimit=16m"]
# lean/ComparatorChallenges at openai/math@3344da59991ed94f9ba711217b29c1d760badfa6
COMPARATOR_TREE = "8e9a9d7f21bd11f470f7f97f9cc5ba04330db163"
# OpenAI solution blobs and local translations are documented in Placement/README.md.
SOLUTION_OWNERS_SHA256 = "32b9532bb6ee67cab2fabd0e3bcc9e0e1cde97b7fc7545cfdc17df1997025d38"


class Placement(NamedTuple):
    decision: str
    current_source: str
    required_path: str
    subject_home_or_candidate: str
    related_topic: str
    solution_module_or_source_anchor: str
    comparator_theorems: str


class SourceCopies(NamedTuple):
    indexed_by_eol: dict
    working_by_lf: dict
    changed_paths: set


def git_id(data, kind="blob"):
    digest = hashlib.sha1(f"{kind} {len(data)}\0".encode())
    digest.update(data)
    return digest.hexdigest()


def comparator_catalog(snapshot):
    """Bind the comparator configs and Lean object IDs to the published Git tree."""
    entries = json.loads(gzip.decompress(snapshot.read_bytes()))
    configs = {}
    owners = {}
    tree = bytearray()
    for name in sorted(entries, key=lambda n: n + ("/" if entries[n][0] == "040000" else "")):
        mode, value = entries[name]
        if name.endswith(".json"):
            oid = git_id(value.encode())
            config = json.loads(value)
            source = Path(name).with_suffix(".lean").name
            if config["challenge_module"] != "ComparatorChallenges." + Path(source).stem:
                raise ValueError(f"{name}: unexpected challenge module")
            solution = config["solution_module"]
            for theorem in config["theorem_names"]:
                if owners.setdefault(theorem, solution) != solution:
                    raise ValueError(f"{theorem}: conflicting comparator solution modules")
            configs[source] = (solution, entries[source][1], config["theorem_names"])
        else:
            oid = value
        tree.extend(mode.lstrip("0").encode() + b" " + name.encode() + b"\0" + bytes.fromhex(oid))
    if git_id(tree, "tree") != COMPARATOR_TREE:
        raise ValueError("Comparator evidence differs from the pinned upstream Git tree")
    return configs


@contextmanager
def indexed_blobs(math):
    """Read requested index evidence a blob at a time through a single Git process."""
    with subprocess.Popen([*INDEX_GIT, "cat-file", "--batch"], cwd=math,
                          stdin=subprocess.PIPE, stdout=subprocess.PIPE) as git:
        def read(oid):
            git.stdin.write(oid.encode("ascii") + b"\n")
            git.stdin.flush()
            header = git.stdout.readline().split()
            if len(header) != 3 or header[:2] != [oid.encode("ascii"), b"blob"]:
                raise ValueError(f"Cannot read indexed math source blob {oid}")
            size = int(header[2])
            raw = git.stdout.read(size)
            if len(raw) != size or git.stdout.read(1) != b"\n" or git_id(raw) != oid:
                raise ValueError(f"Invalid indexed math source blob {oid}")
            return raw

        try:
            yield read
        finally:
            git.stdin.close()
        if git.wait():
            raise ValueError("Could not read indexed math source blobs")


def source_index(math, read_blob=None):
    """Return current raw identities and copy lookups for both the index and working tree."""
    def git_paths(*args):
        data = subprocess.check_output([*INDEX_GIT, *args, "-z", "--", "*.lean"], cwd=math)
        return data.decode().split("\0")[:-1]

    tracked = {}
    indexed_by_eol = defaultdict(set)
    mixed = defaultdict(list)
    row_format = "%(objectmode) %(objectname) %(stage) %(eolinfo:index)%x09%(path)"
    for row in git_paths("ls-files", "--format=" + row_format):
        meta, path = row.split("\t", 1)
        mode, oid, stage, eol = meta.split(" ", 3)
        if stage != "0":
            raise ValueError(f"Conflicted math source: {path}")
        tracked[path] = oid if mode in {"100644", "100755"} else None
        if tracked[path] is not None:
            if eol in {"lf", "none"}:
                indexed_by_eol["lf", oid].add(path)
            elif eol == "crlf":
                indexed_by_eol["crlf", oid].add(path)
            else:
                # Mixed and binary-classified data need the actual bytes (a lone CR is content).
                mixed[oid].append(path)
    if mixed:
        reader = indexed_blobs(math) if read_blob is None else nullcontext(read_blob)
        with reader as read:
            for oid, paths in mixed.items():
                lf = read(oid).replace(b"\r\n", b"\n")
                indexed_by_eol["lf", git_id(lf)].update(paths)
    # diff-files preloads tracked file metadata in parallel. Request math-relative names.
    local = set(git_paths("diff-files", "--relative", "--name-only", "--no-renames"))
    local.update(git_paths("ls-files", "--others", "--exclude-standard"))
    # Git's modified list omits skip-worktree and assume-unchanged files, even when present and edited.
    for row in git_paths("ls-files", "-v"):
        flag, name = row.split(" ", 1)
        if (flag == "S" or flag.islower()) and os.path.lexists(math / name):
            local.add(name)
    working_by_lf = defaultdict(set)
    for name in local:
        path = math / name
        if path.is_symlink():
            tracked[name] = None
        elif path.is_file():
            raw = path.read_bytes()
            tracked[name] = git_id(raw)
            working_by_lf[git_id(raw.replace(b"\r\n", b"\n"))].add(name)
        else:
            tracked.pop(name, None)
    return tracked, SourceCopies(indexed_by_eol, working_by_lf, local)


def tsv(path):
    with path.open(encoding="utf-8", newline="") as stream:
        return list(csv.DictReader(stream, delimiter="\t"))


def reviewed_solutions(path):
    raw = path.read_bytes().replace(b"\r\n", b"\n")
    if hashlib.sha256(raw).hexdigest() != SOLUTION_OWNERS_SHA256:
        raise ValueError("Solution owner evidence differs from its reviewed digest")
    rows = csv.DictReader(raw.decode("utf-8").splitlines(), delimiter="\t")
    return {r["upstream_module"]: (r["local_source"], r["upstream_git_blob"], r["local_lf_blob"]) for r in rows}


def source_bytes(math, path, indexed_oid, read_blob):
    file = math / path
    if os.path.lexists(file):
        if file.is_symlink() or not file.is_file():
            raise ValueError(f"{path}: expected a regular Lean source")
        return file.read_bytes()
    return read_blob(indexed_oid)


def check_copies(path, lf, by_content, description):
    # Only uniformly CRLF index entries use the encoded key. Every other key is normalized.
    lf_oid = git_id(lf)
    crlf_oid = git_id(lf.replace(b"\n", b"\r\n"))
    indexed = by_content.indexed_by_eol["lf", lf_oid] | by_content.indexed_by_eol["crlf", crlf_oid]
    current = (indexed - by_content.changed_paths) | by_content.working_by_lf[lf_oid]
    copies = current - {path}
    # A move can put the sole indexed copy and the sole working copy at different paths.
    if len(indexed) > 1:
        copies.update(indexed - {path})
    if copies:
        raise ValueError(f"{path}: duplicate {description} at {sorted(copies)}")


def matches_upstream(lf, expected, original_dirs):
    imports = re.compile(rb"^import ([\w.'\x80-\xff]+)$", re.MULTILINE)

    def local_module(module):
        return module.decode().rpartition(".")[0].replace(".", "/") in original_dirs

    # A published OAI import refers to a different location in this package.
    if b"import OAI." in lf:
        for module in imports.findall(lf):
            if module.startswith(b"OAI.") and local_module(module[4:]):
                return False
    if git_id(lf) == expected:
        return True

    def original_import(match):
        return b"import OAI." + match[1] if local_module(match[1]) else match[0]

    original = imports.sub(original_import, lf)
    return git_id(original) == expected


def audit(math):
    with indexed_blobs(math) as read_blob:
        return audit_placements(math, read_blob)


def audit_placements(math, read_blob):
    sources, by_content = source_index(math, read_blob)
    return placements(math, sources, lambda p: source_bytes(math, p, sources[p], read_blob),
                      lambda p, lf, role: check_copies(p, lf, by_content, role), strict_inventory=True)


def placements(math, sources, read_source, check_copy, strict_inventory):
    catalog = comparator_catalog(math / "Placement/openai_comparators.json.gz")
    owners = reviewed_solutions(math / "Placement/solution_owners.tsv")
    if owners.keys() != {module for module, _, _ in catalog.values()}:
        raise ValueError("Reviewed solution owners differ from the comparator configurations")
    decisions = {}
    for row in tsv(math / "Placement/decisions.tsv"):
        name = row["file"]
        if name in decisions or Path(name).name != name or not name.endswith(".lean"):
            raise ValueError(f"Invalid or repeated placement decision: {name}")
        decisions[name] = row
    original_dirs = {r["old_path"] for r in tsv(math / "directory_moves.tsv") if r["kind"] == "directory"}
    top_dirs = {p.split("/", 1)[0] for p in sources if "/" in p}
    expected_root = {"lakefile.lean"}
    expected_challenges = set()
    checked_solutions = set()
    results = []
    for name in sorted(catalog.keys() | decisions.keys()):
        decision = decisions.get(name, {})
        state = decision.get("decision", "queue")
        owner = decision.get("owner_or_candidate", "")
        topic = decision.get("related_topic", "")
        anchor = decision.get("source_anchor", "")
        theorems = []
        if name in catalog:
            if state not in {"place", "queue"} or owner:
                raise ValueError(f"{name}: comparator requires place or queue")
            module, upstream_oid, theorems = catalog[name]
            owner, _, stem = module.removeprefix("OAI.").replace(".", "/").rpartition("/")
            if not module.startswith("OAI.") or owner not in original_dirs:
                raise ValueError(f"{name}: solution directory has no intake mapping for {module}")
            evidence = f"{owner}/{stem}.lean"
            reviewed_path, upstream_solution_oid, lf_oid = owners[module]
            if evidence != reviewed_path:
                raise ValueError(f"{module}: expected reviewed solution {reviewed_path}, got {evidence}")
            indexed_oid = sources.get(evidence)
            if not indexed_oid:
                raise ValueError(f"{name}: missing local solution module {evidence}")
            solution_key = (evidence, lf_oid)
            if solution_key not in checked_solutions:
                lf = read_source(evidence).replace(b"\r\n", b"\n")
                if git_id(lf) != lf_oid:
                    raise ValueError(f"{evidence}: solution source differs from the reviewed translation")
                if not matches_upstream(lf, upstream_solution_oid, original_dirs):
                    raise ValueError(f"{evidence}: solution source differs from its pinned upstream blob")
                check_copy(evidence, lf, "solution source")
                checked_solutions.add(solution_key)
            required = "ComparatorChallenges/" + name
            path = required if state == "place" else name
            if state == "place":
                expected_challenges.add(path)
            else:
                expected_root.add(name)
        else:
            if state not in {"entry", "review"} or not anchor or not owner:
                raise ValueError(f"{name}: expected an entry point or a review with source evidence")
            if owner != "." and owner not in top_dirs:
                raise ValueError(f"{name}: unrecognized subject directory {owner}")
            evidence = anchor
            required = name if state == "entry" else ""
            path = name
            expected_root.add(name)
        if not sources.get(path):
            raise ValueError(f"{name}: expected a regular source at {path}")
        raw = read_source(path)
        lf = raw.replace(b"\r\n", b"\n")
        if name in catalog and not matches_upstream(lf, upstream_oid, original_dirs):
            raise ValueError(f"{path}: source differs from the pinned comparator")
        if anchor and anchor not in raw.decode("utf-8-sig"):
            raise ValueError(f"{path}: placement evidence absent: {anchor}")
        check_copy(path, lf, "source")
        results.append(Placement(state, path, required, owner, topic, evidence, ", ".join(theorems)))
    for actual, expected, location in [
        ({p for p in sources if "/" not in p}, expected_root, "math root"),
        ({p for p in sources if p.startswith("ComparatorChallenges/")}, expected_challenges, "comparator directory"),
    ]:
        if strict_inventory and actual != expected:
            raise ValueError(f"Unexpected {location} inventory: {sorted(actual ^ expected)}")
    return results


def catalog_owners(revision):
    """Project source-bound decisions at a commit. Additional paths have no reviewed owner."""
    base = "fm/lean/Math"
    repo = Path(subprocess.check_output(["git", "rev-parse", "--show-toplevel"]).decode().strip())
    revision = subprocess.check_output(["git", "rev-parse", "--verify", "--end-of-options",
                                        revision + "^{commit}"], cwd=repo).decode().strip()
    tree = subprocess.check_output([*INDEX_GIT, "ls-tree", "-rz", f"{revision}:{base}"], cwd=repo)
    sources = {}
    evidence = {}
    for entry in tree.split(b"\0"):
        if not entry:
            continue
        meta, raw_path = entry.split(b"\t", 1)
        mode, kind, oid = meta.split()
        path = raw_path.decode()
        if path.endswith(".lean"):
            sources[path] = oid.decode() if mode in {b"100644", b"100755"} else None
        if path.startswith("Placement/") or path == "directory_moves.tsv":
            if mode in {b"100644", b"100755"}:
                evidence[path] = oid.decode()
    owners = {}
    with tempfile.TemporaryDirectory() as tmp, indexed_blobs(repo) as read:
        math = Path(tmp)
        (math / "Placement").mkdir()
        for name in ("directory_moves.tsv", "Placement/openai_comparators.json.gz",
                     "Placement/solution_owners.tsv", "Placement/decisions.tsv"):
            (math / name).write_bytes(read(evidence[name]))
        # Catalog identities are per path, including every repeated blob. The
        # workspace placement gate separately enforces the no-copy migration policy.
        rows = placements(math, sources, lambda p: read(sources[p]), lambda *_: None, False)
        for row in rows:
            anchor = row.solution_module_or_source_anchor
            state = "candidate" if row.decision == "review" else "confirmed"
            owners[base + "/" + row.current_source] = {
                "decision": row.decision, "status": state, "home": row.subject_home_or_candidate,
                "evidence": anchor, "related_topic": row.related_topic, "required_path": row.required_path or None,
            }
            if row.decision in {"place", "queue"}:
                owners[base + "/" + anchor] = {"decision": "solution", "status": "confirmed",
                    "home": row.subject_home_or_candidate, "required_path": anchor,
                    "evidence": "Placement/solution_owners.tsv"}
    return owners


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--list", action="store_true", help="print every placement and pending decision")
    parser.add_argument("--find", metavar="TEXT", help="find a filename, subject, owner or source anchor")
    parser.add_argument("--catalog-owners", metavar="REVISION", help="emit source-bound catalog owners at a Git revision")
    args = parser.parse_args()
    if args.catalog_owners:
        print(json.dumps(catalog_owners(args.catalog_owners), sort_keys=True))
        return
    rows = audit(MATH)
    if args.list or args.find:
        matched = [r for r in rows if not args.find or args.find.casefold() in "\t".join(r).casefold()]
        if not matched:
            parser.exit(1, "No matching placement\n")
        writer = csv.writer(sys.stdout, delimiter="\t", lineterminator="\n")
        writer.writerow(Placement._fields)
        writer.writerows(matched)
    else:
        counts = Counter(r.decision for r in rows)
        print(f"{len(rows)} sources: {counts['place']} placed challenges, {counts['queue']} queued challenges, "
              f"{counts['entry']} root entry points, {counts['review']} awaiting provenance")


if __name__ == "__main__":
    try:
        main()
    except (OSError, ValueError, KeyError, subprocess.CalledProcessError) as error:
        sys.exit(str(error))
