#!/usr/bin/env python3
"""Validate atlas/000_SRC_CLASSIFICATION_AUDIT.json against its pinned commit.

Usage (from anywhere inside the repository):
    python3 atlas/000_validate_src_classification_audit.py              # validate
    python3 atlas/000_validate_src_classification_audit.py --self-test  # negative controls

The snapshot is the merge of two pinned commits: a branch that adds files under src/
and the main commit it is merged with. git merge-tree rebuilds that tree, so nothing
has to be committed to reproduce it.

Standard library only. Needs git 2.38 or later and both pinned commits in the local
clone (git fetch origin added-oe-v0.2-files-to-src main).
AuthorityEffect: None.
"""
import collections
import copy
import json
import subprocess
import sys
from pathlib import Path

HERE = Path(__file__).resolve().parent
AUDIT = HERE / "000_SRC_CLASSIFICATION_AUDIT.json"
PINNED = "1f6078e4b9e5802eb1c8c003539c30372b10cc38"  # branch added-oe-v0.2-files-to-src
MERGED_WITH = "a98186ae39a7c172cd80e2054c324256694a5494"  # main

PROGRAMMES = {"MATH", "PHYSICS", "WOLAND", "COGOPS", "EIS", "PCIV", "SYMBOL_GAME", "OPERADS", "WDP",
              "DDC", "PRIME_ALGOS", "LGGR", "CODA", "OEOS", "PAPER", "OTHER"}
SUBPROGRAMMES = {"ALEPH", "ALEPHIR", "NORMAL_FORMS", "ANOMALON", "BIOLOGY", "CHEMISTRY", "ECONOMICS",
                 "MACHINE_LEARNING", "SHARED_INFRASTRUCTURE", "THIRD_PARTY", "UNRESOLVED"}
DISPOSITIONS = {"RETAIN_SHARED", "RETAIN_PROGRAMME", "MOVE_TO_PROGRAMME", "MOVE_TO_PAPER",
                "EXTRACT_AND_SPLIT", "MERGE_CANDIDATE", "RETIRE_CANDIDATE", "ARCHIVE_ONLY",
                "REVIEW_REQUIRED"}
CONFIDENCES = {"HIGH", "MEDIUM", "LOW"}
RELOCATIONS = {"MOVE_TO_PROGRAMME", "MOVE_TO_PAPER"}


def git(*args):
    return subprocess.run(["git", "-C", str(HERE), *args], capture_output=True, check=True).stdout


def merged_tree():
    return git("merge-tree", "--write-tree", MERGED_WITH, PINNED).split()[0].decode()


def snapshot(commit):
    """Return ({src path: (oid, size)}, {path: oid} for the whole tree, {atlas dirs})."""
    src, whole, atlas = {}, {}, set()
    for row in git("ls-tree", "-r", "-z", "-l", "--full-tree", commit).split(b"\0"):
        if not row:
            continue
        meta, path = row.split(b"\t", 1)
        _, _, oid, size = meta.split()
        path = path.decode()
        whole[path] = oid.decode()
        if path.startswith("src/"):
            src[path] = (oid.decode(), int(size))
        if path.startswith("atlas/") and path.count("/") >= 2:
            atlas.add("/".join(path.split("/")[:2]))
    return src, whole, atlas


def validate(doc, src, whole, atlas):
    errors = []

    def bad(check, message):
        errors.append(f"[{check}] {message}")

    if doc.get("source_commit") != PINNED or doc.get("merged_with") != MERGED_WITH:
        bad(7, "source_commit or merged_with is not the pinned commit")
    if doc.get("source_tree") != merged_tree():
        bad(7, "source_tree is not the merge of the pinned commits")
    files = doc["files"]
    locations = [r["location"] for r in files]
    for path, n in collections.Counter(locations).items():
        if n > 1:
            bad(2, f"duplicate path: {path}")
    for path in sorted(set(src) - set(locations)):
        bad(2, f"missing entry: {path}")
    for path in sorted(set(locations) - set(src)):
        bad(3, f"nonexistent entry: {path}")
    if locations != sorted(locations, key=str.encode):
        bad(15, "records are not sorted by location")

    by_oid = collections.defaultdict(set)
    for path, (oid, _) in src.items():
        by_oid[oid].add(path)

    for r in files:
        p = r["location"]
        if p not in src:
            continue
        oid, size = src[p]
        if r["primary_programme"] not in PROGRAMMES:
            bad(4, f"{p}: programme {r['primary_programme']}")
        for s in r["secondary_programmes"]:
            if s not in PROGRAMMES:
                bad(4, f"{p}: secondary programme {s}")
        sub = r["subprogramme"]
        if sub is not None and sub not in SUBPROGRAMMES:
            bad(4, f"{p}: subprogramme {sub}")
        if (r["primary_programme"] == "OTHER") != (sub is not None):
            bad(4, f"{p}: subprogramme must be set exactly when programme is OTHER")
        if r["disposition"] not in DISPOSITIONS:
            bad(5, f"{p}: disposition {r['disposition']}")
        if r["confidence"] not in CONFIDENCES:
            bad(6, f"{p}: confidence {r['confidence']}")
        if r["git_object_id"] != oid or r["size_bytes"] != size:
            bad(7, f"{p}: object id or size does not match the snapshot")
        if r["name"] != p.rsplit("/", 1)[-1]:
            bad(8, f"{p}: name {r['name']}")
        if r["atlas_owner"] is not None and r["atlas_owner"] not in atlas:
            bad(9, f"{p}: unknown atlas owner {r['atlas_owner']}")
        if r["primary_programme"] == "PAPER" and r["atlas_owner"] is None and not r["review_required"]:
            bad(10, f"{p}: PAPER without paper or review")
        dest = r["proposed_destination"]
        if r["disposition"] in RELOCATIONS and not dest:
            bad(11, f"{p}: relocation without destination")
        if r["confidence"] == "LOW" and not r["review_required"]:
            bad(12, f"{p}: LOW confidence without review")
        if set(r["exact_duplicates"]) != by_oid[oid] - {p}:
            bad(14, f"{p}: exact_duplicates does not equal the set of same-content files")
        for other in r["external_exact_duplicates"]:
            if whole.get(other) != oid:
                bad(14, f"{p}: external duplicate {other} has different content")

    summary = doc["summary"]
    count = lambda key: dict(collections.Counter(r[key] for r in files))
    expected = {
        "total_entries": len(files),
        "classified_entries": sum(1 for r in files if r["primary_programme"]),
        "content_reviewed_entries": sum(r["inspection_status"] == "CONTENT_REVIEWED" for r in files),
        "metadata_only_entries": sum(r["inspection_status"] == "METADATA_ONLY" for r in files),
        "unresolved_entries": sum(r["subprogramme"] == "UNRESOLVED" for r in files),
        "missing_entries": len(set(src) - set(locations)),
        "duplicate_path_entries": len(locations) - len(set(locations)),
        "programme_counts": count("primary_programme"),
        "disposition_counts": count("disposition"),
        "confidence_counts": count("confidence"),
    }
    for key, value in expected.items():
        if summary.get(key) != value:
            bad(13, f"summary.{key} is not reproducible from the records")
    return errors


def self_test(doc, src, whole, atlas):
    """Each control mutates a copy of the real audit and must be rejected by the named check."""
    paper = next(i for i, r in enumerate(doc["files"]) if r["primary_programme"] == "PAPER")
    controls = [
        ("missing entry", 2, lambda d: d["files"].pop(0)),
        ("duplicate path", 2, lambda d: d["files"].insert(1, copy.deepcopy(d["files"][0]))),
        ("nonexistent entry", 3, lambda d: d["files"][0].update(location="src/does_not_exist.rs")),
        ("invalid programme", 4, lambda d: d["files"][0].update(primary_programme="NOPE")),
        ("invalid disposition", 5, lambda d: d["files"][0].update(disposition="DELETE")),
        ("invalid confidence", 6, lambda d: d["files"][0].update(confidence="CERTAIN")),
        ("wrong object id", 7, lambda d: d["files"][0].update(git_object_id="0" * 40)),
        ("wrong source tree", 7, lambda d: d.update(source_tree="0" * 40)),
        ("wrong name", 8, lambda d: d["files"][0].update(name="x")),
        ("unknown atlas owner", 9, lambda d: d["files"][0].update(atlas_owner="atlas/ANA-777-NONE")),
        ("paper without owner", 10, lambda d: d["files"][paper].update(atlas_owner=None, review_required=False)),
        ("move without destination", 11, lambda d: d["files"][0].update(disposition="MOVE_TO_PAPER", proposed_destination=None)),
        ("low without review", 12, lambda d: d["files"][0].update(confidence="LOW", review_required=False)),
        ("wrong summary", 13, lambda d: d["summary"].update(total_entries=1)),
        ("false duplicate", 14, lambda d: d["files"][0].update(exact_duplicates=[d["files"][1]["location"]])),
        ("unsorted records", 15, lambda d: d["files"].reverse()),
    ]
    failed = 0
    for name, check, mutate in controls:
        d = dict(doc, summary=dict(doc["summary"]), files=[dict(r) for r in doc["files"]])
        mutate(d)
        rejected = any(e.startswith(f"[{check}]") for e in validate(d, src, whole, atlas))
        print(f"{'ok  ' if rejected else 'FAIL'} rejects {name} (check {check})")
        failed += not rejected
    print(f"negative controls: {len(controls) - failed}/{len(controls)} rejected")
    return failed


def main():
    doc = json.loads(AUDIT.read_text(encoding="utf-8"))  # check 1
    src, whole, atlas = snapshot(merged_tree())
    errors = validate(doc, src, whole, atlas)
    if "--self-test" in sys.argv[1:]:
        if errors:
            print("the unmodified audit must pass before the controls mean anything")
            return 1
        return 1 if self_test(doc, src, whole, atlas) else 0
    for e in errors[:50]:
        print(e)
    print(f"tracked={len(src)} records={len(doc['files'])} unique={len({r['location'] for r in doc['files']})} errors={len(errors)}")
    print("PASS" if not errors else "FAIL")
    return 1 if errors else 0


if __name__ == "__main__":
    sys.exit(main())
