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
from typing import NamedTuple

MATH = Path(__file__).resolve().parent / "lean" / "math"
# Bound Git's pack windows and delta cache when inspecting the math source index.
INDEX_GIT = ["git", "-c", "core.packedGitWindowSize=8m", "-c", "core.packedGitLimit=24m",
             "-c", "core.deltaBaseCacheLimit=16m"]
# lean/ComparatorChallenges at openai/math@3344da59991ed94f9ba711217b29c1d760badfa6
COMPARATOR_TREE = "8e9a9d7f21bd11f470f7f97f9cc5ba04330db163"
# OpenAI solution blobs and local translations are documented in placement/README.md.
SOLUTION_OWNERS_SHA256 = "20b782571d67444ebf165282d991074e47e98b512ffa9b090392159a7aee57f1"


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
    return {r["upstream_module"]: (r["local_source"], r["local_git_blob"], r["local_lf_blob"]) for r in rows}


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


def challenge_digest(source, expected, original_dirs):
    lf = source.replace(b"\r\n", b"\n")
    if git_id(lf) == expected:
        return
    # Two local comparator inputs translated imports along with the solution tree.
    def original_import(match):
        module = match[1].decode()
        directory, _, stem = module.replace(".", "/").rpartition("/")
        if directory not in original_dirs:
            return match[0]
        return ("import OAI." + original_dirs[directory].replace("/", ".") + "." + stem).encode()

    original = re.sub(rb"^import ([\w.]+)$", original_import, lf, flags=re.MULTILINE)
    if git_id(original) != expected:
        raise ValueError("source differs from the pinned comparator")


def audit(math):
    with indexed_blobs(math) as read_blob:
        return audit_placements(math, read_blob)


def audit_placements(math, read_blob):
    catalog = comparator_catalog(math / "placement/openai_comparators.json.gz")
    owners = reviewed_solutions(math / "placement/solution_owners.tsv")
    if owners.keys() != {module for module, _, _ in catalog.values()}:
        raise ValueError("Reviewed solution owners differ from the comparator configurations")
    decisions = {}
    for row in tsv(math / "placement/decisions.tsv"):
        name = row["file"]
        if name in decisions or Path(name).name != name or not name.endswith(".lean"):
            raise ValueError(f"Invalid or repeated placement decision: {name}")
        decisions[name] = row
    dirs = {r["old_path"]: r["new_path"] for r in tsv(math / "directory_moves.tsv")
            if r["kind"] == "directory"}
    original_dirs = {new: old for old, new in dirs.items()}
    sources, by_content = source_index(math, read_blob)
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
            upstream_dir, _, stem = module.removeprefix("OAI.").replace(".", "/").rpartition("/")
            if not module.startswith("OAI.") or upstream_dir not in dirs:
                raise ValueError(f"{name}: solution directory has no intake mapping for {module}")
            owner = dirs[upstream_dir]
            evidence = f"{owner}/{stem}.lean"
            reviewed_path, _, lf_oid = owners[module]
            if evidence != reviewed_path:
                raise ValueError(f"{module}: expected reviewed solution {reviewed_path}, got {evidence}")
            indexed_oid = sources.get(evidence)
            if not indexed_oid:
                raise ValueError(f"{name}: missing local solution module {evidence}")
            solution_key = (evidence, lf_oid)
            if solution_key not in checked_solutions:
                lf = source_bytes(math, evidence, indexed_oid, read_blob).replace(b"\r\n", b"\n")
                if git_id(lf) != lf_oid:
                    raise ValueError(f"{evidence}: solution source differs from the reviewed translation")
                check_copies(evidence, lf, by_content, "solution source")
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
        raw = source_bytes(math, path, sources[path], read_blob)
        if name in catalog:
            try:
                challenge_digest(raw, upstream_oid, original_dirs)
            except ValueError as error:
                raise ValueError(f"{path}: {error}") from error
        if anchor and anchor not in raw.decode("utf-8-sig"):
            raise ValueError(f"{path}: placement evidence absent: {anchor}")
        lf = raw.replace(b"\r\n", b"\n")
        check_copies(path, lf, by_content, "source")
        results.append(Placement(state, path, required, owner, topic, evidence, ", ".join(theorems)))
    for actual, expected, location in [
        ({p for p in sources if "/" not in p}, expected_root, "math root"),
        ({p for p in sources if p.startswith("ComparatorChallenges/")}, expected_challenges, "comparator directory"),
    ]:
        if actual != expected:
            raise ValueError(f"Unexpected {location} inventory: {sorted(actual ^ expected)}")
    return results


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--list", action="store_true", help="print every placement and pending decision")
    parser.add_argument("--find", metavar="TEXT", help="find a filename, subject, owner or source anchor")
    args = parser.parse_args()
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
