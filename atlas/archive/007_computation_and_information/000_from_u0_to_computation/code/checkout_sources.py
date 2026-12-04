"""Read the later checkout inventory without changing the original intake identities."""
from collections import defaultdict
import hashlib
import json
import re

from custody import ROOT, bind_paths, blob_at, cache_dir, digest, install, relative, repositories, require, revision_bytes


def entries(graph):
    inventory = ROOT / relative(graph["checkout_inventory"])
    return [json.loads(line) for line in inventory.read_bytes().splitlines()]


def check_visible_capture(capture, reviewed, additions):
    manifest = ROOT / relative(capture["visible_manifest"])
    pairs = [json.loads(line) for line in manifest.read_bytes().splitlines()]
    visible = dict(pairs)
    require(len(pairs) == len(visible) == capture["visible_paths"], "visible checkout path count")
    require(all((path, sha) in reviewed for path, sha in visible.items()),
            "visible checkout path has no reviewed content")
    require(additions.items() <= visible.items(), "checkout additions missing from visible capture")
    encoded = json.dumps(sorted(visible.items()), ensure_ascii=False, separators=(",", ":")).encode()
    require(digest(encoded) == capture["visible_paths_and_digests_sha256"], "visible checkout digest")


def check_source_bytes(rows):
    project = ROOT.parents[3]
    by_revision = defaultdict(set)
    for row in rows:
        if origin := row.get("git_source"):
            by_revision[origin["revision"]].add(origin["path"])
    for revision, paths in by_revision.items():
        bind_paths(project, revision, paths)
    for row in rows:
        raw = read(row)
        if origin := row.get("git_source"):
            oid = hashlib.sha1(b"blob " + str(len(raw)).encode() + b"\0" + raw).hexdigest()
            require(blob_at(project, origin["revision"], origin["path"]) == oid,
                    f"{row['id']}: Git source differs from captured bytes")
        if "line_count" in row:
            require(len(raw.decode("utf-8-sig").splitlines()) == row["line_count"],
                    f"{row['id']}: checkout line count differs from captured bytes")


def validate(graph, original, *, check_blobs=False):
    supplement = json.loads((ROOT / graph["source_snapshot_supplement"]).read_bytes())
    prior = {(row["path"], row["sha256"]): row["review_status"]
             for row in [*original, *supplement["changed_versions"]]}
    reviewed = {pair for pair, status in prior.items()
                if status in {"reviewed_in_full", "same_text_after_newline_normalization"}}
    seen = set()
    captured = {view: {} for view in graph["checkout_capture"]}
    counts = {"reviewed_in_full": 0, "partially_reviewed": 0, "pending": 0}
    rows = entries(graph)
    for row in rows:
        key = row["id"]
        sha = row["sha256"]
        require(re.fullmatch(r"[a-f0-9]{64}", sha) and key == "CHECKOUT-" + sha[:16] and key not in seen, key)
        seen.add(key)
        require(row["authority_effect"] == "None" and row["size_bytes"] >= 0, key)
        views = row["paths"]
        require(views and views.keys() <= captured.keys(), key)
        for view, paths in views.items():
            require(paths and paths == sorted(set(paths)), key)
            for path in paths:
                relative(path)
                require(any(path.startswith(root + "/") for root in supplement["roots"]), path)
                require(path not in captured[view] and (path, sha) not in prior, path)
                captured[view][path] = sha
                if row["review_status"] == "reviewed_in_full":
                    reviewed.add((path, sha))
        origin = row.get("git_source")
        if origin:
            relative(origin["path"])
            require(re.fullmatch(r"[a-f0-9]{40}", origin["revision"]), key)
        status = row["review_status"]
        require(status in counts, key)
        counts[status] += 1
        if "reviewed_as" in row:
            require(status == "reviewed_in_full" and prior.get((row["reviewed_as"], sha)) == status, key)
        elif status != "pending":
            ranges = row["reviewed_ranges"]
            end = 0
            for a, b in ranges:
                require(type(a) is int and type(b) is int and end < a <= b <= row["line_count"], key)
                end = b
            covered = sum(b - a + 1 for a, b in ranges)
            require(covered > 0 and (covered == row["line_count"]) == (status == "reviewed_in_full")
                    and row["review_scope"].strip() and (ROOT / relative(row["review_note"])).is_file(), key)
    for view, paths in captured.items():
        pairs = json.dumps(sorted(paths.items()), ensure_ascii=False, separators=(",", ":")).encode()
        require(digest(pairs) == graph["checkout_capture"][view]["paths_and_digests_sha256"],
                f"{view}: captured path or digest differs")
    view = "research_relocation"
    check_visible_capture(graph["checkout_capture"][view], reviewed, captured[view])
    if check_blobs:
        check_source_bytes(rows)
    return counts


def read(row):
    project = repositories()["omega_codex"]
    require(re.fullmatch(r"[a-f0-9]{64}", row["sha256"]), row["id"])
    target = cache_dir() / "checkout_sources" / row["sha256"]
    candidates = [target, *(project / relative(p) for p in row["paths"].get("research_checkout", []))]
    for path in candidates:
        if path.is_file() and path.stat().st_size == row["size_bytes"]:
            raw = path.read_bytes()
            if digest(raw) == row["sha256"]:
                if path != target and "git_source" not in row:
                    install(target, raw)
                return raw
    origin = row.get("git_source")
    if origin:
        raw = revision_bytes({"source_root": str(ROOT.parents[3])}, origin["revision"], origin["path"])
        require(len(raw) == row["size_bytes"] and digest(raw) == row["sha256"], row["id"])
        return raw
    raise ValueError(f"{row['id']}: captured bytes unavailable in the supplied research checkout or cache")
