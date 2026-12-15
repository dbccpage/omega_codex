"""P2-E00 census checker.

Reads pinned Git objects and the committed Wave 1 records. It does not
extract a new layer and it does not assign a disposition. A verdict is
computed from those inputs. No argument is a pass/fail result.
"""

from __future__ import annotations

import ast
import collections
import hashlib
import importlib.util
import json
import re
import subprocess
import sys
import threading
import tomllib
from pathlib import Path
from typing import Any

# Directory shards stay at or under this size. It is a census bound, not a
# property of the source. Raise it only when one directory has no child
# boundary left and a shard would still be a single file.
MAX_LEAF = 400
PARSE_BYTE_CAP = 2_000_000

S0 = "276b6705a345e82c8777e9afe91464195a54b075"
RECOVERY_PIN = "f3532311821e1df22418a8901ff9e5af37ba1e71"
WAVE1_COMMIT = "effe4ed95fa71d3c7d23679b975edd8bc4c92520"

MOSCOW = "experiments/anomalon/omega_engine_moscow/"
RUST = "code/rust/"
V013 = "src/rust/omega_engine/woland_v013/"
GATE = "src/omega_engine/woland/"
WAVE1_ROOT = MOSCOW + "analyze_routine/wave1_20261214/"
OUT_REL = MOSCOW + "analyze_routine/phase2/p2_e00/"

SOURCE_CODE_EXT = {".py", ".rs", ".lean", ".js", ".ts", ".sh"}
TEST_EXT = {".py", ".rs"}

DISPATCH_RE = re.compile(
    r"^\s*(?:pub\s+)?fn\s+dispatch\b|^\s*match\s+(?:cmd|command|op|opcode)\b",
    re.M,
)
PORT_RE = re.compile(r"register_port|registered_ports|PortRegistry")
STRING_PATH_RE = re.compile(
    r"""["']((?:experiments/|code/rust/|src/rust/omega_engine/woland_v013/|src/omega_engine/woland/)[^"']+)["']"""
)
SUBFOLD_RE = re.compile(r"^subfold-(B\d+)-(B\d+)\.json$")
RUST_MOD_RE = re.compile(r"^\s*(?:pub(?:\([^)]*\))?\s+)?mod\s+([A-Za-z_][A-Za-z0-9_]*)\s*([;{])", re.M)
RUST_USE_RE = re.compile(r"^\s*(?:pub(?:\([^)]*\))?\s+)?use\s+([^;]+);", re.M)
CFG_RE = re.compile(r"#\s*\[\s*cfg\s*\(([^]]*)\)\s*\]")


def repo_root_from(start: Path) -> Path:
    for p in [start, *start.parents]:
        if (p / ".git").exists() and (p / "experiments").is_dir():
            return p
    raise RuntimeError("repo root not found")


def load_matryoshka(repo: Path) -> Any:
    path = repo / "experiments/anomalon/omega_engine_moscow/analyze_routine/matryoshka_distill.py"
    spec = importlib.util.spec_from_file_location("matryoshka_distill_p2e00", path)
    if spec is None or spec.loader is None:
        raise RuntimeError(f"cannot load {path}")
    mod = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(mod)
    return mod


def sha256_bytes(data: bytes) -> str:
    return hashlib.sha256(data).hexdigest()


_GIT_SIMPLE_ESCAPES = {
    ord("a"): 0x07,
    ord("b"): 0x08,
    ord("t"): 0x09,
    ord("n"): 0x0A,
    ord("v"): 0x0B,
    ord("f"): 0x0C,
    ord("r"): 0x0D,
    ord("\\"): 0x5C,
    ord('"'): 0x22,
}


def _c_unquote(inner: bytes) -> bytes:
    out = bytearray()
    index = 0
    while index < len(inner):
        byte = inner[index]
        if byte != 0x5C:
            out.append(byte)
            index += 1
            continue
        index += 1
        if index >= len(inner):
            raise ValueError("trailing git escape")
        escaped = inner[index]
        if escaped in _GIT_SIMPLE_ESCAPES:
            out.append(_GIT_SIMPLE_ESCAPES[escaped])
            index += 1
            continue
        if 48 <= escaped <= 55:
            octal = bytearray([escaped])
            index += 1
            while index < len(inner) and len(octal) < 3 and 48 <= inner[index] <= 55:
                octal.append(inner[index])
                index += 1
            out.append(int(bytes(octal), 8))
            continue
        raise ValueError("bad git escape")
    return bytes(out)


def git_path(raw: bytes) -> str:
    """ls-tree quotes bytes above 0x7f unless -z or quotePath is off."""
    if len(raw) >= 2 and raw.startswith(b'"') and raw.endswith(b'"') and b"\\" in raw[1:-1]:
        raw = _c_unquote(raw[1:-1])
    return raw.decode("utf-8")


def admitted_byte_string(blob: bytes, manifest_sha: Any, manifest_size: Any) -> dict[str, Any]:
    """Manifest ranges live in one byte space: the git blob, or that blob with
    each LF expanded to CRLF. A blob that already contains CR is not expanded.
    """
    git_sha = sha256_bytes(blob)
    view: dict[str, Any] = {
        "admitted": None,
        "git_blob_bytes": len(blob),
        "git_blob_sha256": git_sha,
        "relation": "mismatch",
    }
    if isinstance(manifest_size, bool) or not isinstance(manifest_size, int) or not isinstance(manifest_sha, str):
        view["relation"] = "manifest_type"
        return view
    if git_sha == manifest_sha and len(blob) == manifest_size:
        view["admitted"] = blob
        view["relation"] = "git_blob"
        return view
    if b"\r" not in blob:
        expanded = blob.replace(b"\n", b"\r\n")
        if sha256_bytes(expanded) == manifest_sha and len(expanded) == manifest_size:
            view["admitted"] = expanded
            view["relation"] = "lf_to_crlf"
    return view


def dumps(obj: Any) -> str:
    return json.dumps(obj, sort_keys=True, ensure_ascii=False, separators=(",", ":"))


def canonical_hash(obj: Any) -> str:
    return sha256_bytes(dumps(obj).encode("utf-8"))


def integrity_exit(defects: list[str]) -> int:
    return 1 if defects else 0


def segment_coverage(byte_len: int, ranges: list[tuple[int, int]]) -> str:
    """Return covered, empty, or a gap/overlap code. Empty input is not covered."""
    if byte_len < 0:
        return "negative_length"
    if byte_len == 0:
        return "empty_with_segments" if ranges else "empty"
    if not ranges:
        return "gap"
    ordered = sorted(ranges)
    cursor = 0
    for start, end in ordered:
        if end < start:
            return "inverted_range"
        if start < cursor:
            return "overlap"
        if start > cursor:
            return "gap"
        if end == start:
            return "empty_segment"
        cursor = end
    if cursor != byte_len:
        return "gap"
    return "covered"


def coverage_equation(
    manifest_paths: list[str], batch_paths: list[str], empty_paths: list[str]
) -> list[str]:
    defects: list[str] = []
    manifest = list(manifest_paths)
    batched = list(batch_paths)
    empty = list(empty_paths)
    if len(manifest) != len(set(manifest)):
        defects.append("manifest_duplicate_path")
    if len(empty) != len(set(empty)):
        defects.append("empty_duplicate_path")
    manifest_set = set(manifest)
    batched_set = set(batched)
    empty_set = set(empty)
    outside = sorted(batched_set - manifest_set)
    if outside:
        defects.append("batch_outside_manifest:" + str(len(outside)))
    if empty_set - manifest_set:
        defects.append("empty_not_in_manifest")
    if empty_set & batched_set:
        defects.append("empty_also_batched")
    uncovered = sorted(manifest_set - batched_set - empty_set)
    if uncovered:
        defects.append("admitted_without_coverage:" + str(len(uncovered)))
    return defects


def empty_file_defects(byte_size: int, digest: str, segments: list[Any], semantic: Any) -> list[str]:
    defects: list[str] = []
    if byte_size != 0:
        defects.append("not_empty")
    if digest != sha256_bytes(b""):
        defects.append("sha256")
    if segments:
        defects.append("has_segments")
    if semantic is not None:
        defects.append("semantic_invented")
    return defects


def tests_for_paths(obligations: list[dict[str, Any]], paths: set[str]) -> list[str]:
    """Registry rows whose file or source_paths name one of `paths`."""
    chosen: list[str] = []
    for item in obligations:
        named = {str(path) for path in (item.get("source_paths") or [])}
        if item.get("file"):
            named.add(str(item["file"]))
        if named & paths:
            chosen.append(str(item.get("id")))
    return chosen


def batch_segment_defects(batches: list[Any], admitted: dict[str, bytes]) -> list[str]:
    """Check batch rows against admitted git bytes.

    A batch row's sha256 is the whole-file digest, the same value the
    distiller copies onto every segment. The byte_range is the segment.
    Joining those ranges for one path must rebuild the admitted file.
    """
    found: list[str] = []
    ranges: dict[str, list[tuple[int, int]]] = collections.defaultdict(list)
    for batch in batches:
        files = batch.get("files") or []
        recomputed: list[dict[str, Any]] = []
        batch_id = str(batch.get("batch_id"))
        for item in files:
            path = str(item.get("path"))
            span = item.get("byte_range")
            content = admitted.get(path)
            if (
                content is None
                or not isinstance(span, list)
                or len(span) != 2
                or isinstance(span[0], bool)
                or isinstance(span[1], bool)
                or not isinstance(span[0], int)
                or not isinstance(span[1], int)
                or not (0 <= span[0] <= span[1] <= len(content))
            ):
                found.append(f"batch_segment_bytes:{batch_id}:{path}")
                continue
            file_sha = sha256_bytes(content)
            if item.get("sha256") != file_sha:
                found.append(f"batch_file_sha256:{batch_id}:{path}#{item.get('seg_index')}")
            ranges[path].append((span[0], span[1]))
            checked = dict(item)
            checked["sha256"] = file_sha
            recomputed.append(checked)
        if len(recomputed) == len(files) and batch_input_sha256(recomputed) != batch.get("input_sha256"):
            found.append("batch_input_sha256:" + batch_id)
    for path, spans in sorted(ranges.items()):
        content = admitted[path]
        rebuilt = sha256_bytes(b"".join(content[start:end] for start, end in sorted(spans)))
        if rebuilt != sha256_bytes(content):
            found.append("batch_segment_rejoin:" + path)
    return found


def batch_input_sha256(files: list[dict[str, Any]]) -> str:
    """Same byte formula as matryoshka_distill._finalize_batch."""
    hasher = hashlib.sha256()
    for item in files:
        line = f"{item['path']}#{item['seg_index']}:{item['sha256']}\n"
        hasher.update(line.encode("utf-8"))
    return hasher.hexdigest()


def patch_fold_bytes(raw: bytes) -> bytes:
    prefix = b'{"coverage_index":"coverage_index.json",'
    if raw.startswith(prefix):
        return raw
    if not raw.startswith(b"{"):
        raise ValueError("fold JSON does not start with an object")
    return prefix + raw[1:]


def layer_counts(structure_fold_records: int, subfold_records: int) -> dict[str, int]:
    return {
        "structure_fold_records": structure_fold_records,
        "subfold_records": subfold_records,
    }


def assignment_defects(pairs: list[tuple[str, str]], expected_paths: set[str]) -> list[str]:
    defects: list[str] = []
    counts = collections.Counter(path for path, _group in pairs)
    repeated = sorted(path for path, count in counts.items() if count > 1)
    if repeated:
        defects.append("repeated_membership:" + str(len(repeated)))
    if set(counts) != set(expected_paths):
        missing = len(expected_paths - set(counts))
        extra = len(set(counts) - expected_paths)
        defects.append(f"union_mismatch:missing={missing}:extra={extra}")
    if any(not group for _path, group in pairs):
        defects.append("blank_group")
    return defects


def exclusion_index_defects(
    refs: list[dict[str, Any]], arrays: dict[tuple[str, str], list[Any]]
) -> list[str]:
    """refs point at arrays[(path, field)][index]. Hashes must match. No extras."""
    defects: list[str] = []
    seen: set[tuple[str, str, int]] = set()
    for ref in refs:
        key = (ref["path"], ref["field"], ref["index"])
        if key in seen:
            defects.append("repeated_ref:" + ref["path"])
            continue
        seen.add(key)
        array = arrays.get((ref["path"], ref["field"]))
        if array is None or ref["index"] < 0 or ref["index"] >= len(array):
            defects.append("missing_target:" + ref["path"])
            continue
        if canonical_hash(array[ref["index"]]) != ref["sha256"]:
            defects.append("hash_mismatch:" + ref["path"])
    for (path, field), array in arrays.items():
        for index in range(len(array)):
            if (path, field, index) not in seen:
                defects.append(f"unindexed:{path}:{field}:{index}")
    return defects


def preservation_losses(parent: dict[str, Any], child: dict[str, Any]) -> list[str]:
    losses: list[str] = []
    if parent.get("modality") != child.get("modality"):
        losses.append("modality")
    parent_sources = {
        (src.get("path"), src.get("sha256"), tuple(src.get("lines") or []))
        for src in parent.get("sources") or []
        if isinstance(src, dict)
    }
    child_sources = {
        (src.get("path"), src.get("sha256"), tuple(src.get("lines") or []))
        for src in child.get("sources") or []
        if isinstance(src, dict)
    }
    if parent_sources - child_sources:
        losses.append("source")
    for field in ("assumptions", "counterexamples", "residual"):
        parent_items = [canonical_hash(item) for item in parent.get(field) or []]
        child_items = collections.Counter(canonical_hash(item) for item in child.get(field) or [])
        need = collections.Counter(parent_items)
        if need - child_items:
            losses.append(field)
    return losses


def subfold_bounds(name: str) -> tuple[int, int] | None:
    match = SUBFOLD_RE.fullmatch(name)
    if not match:
        return None
    return int(match.group(1)[1:]), int(match.group(2)[1:])


def batch_number(batch_id: str) -> int | None:
    if not re.fullmatch(r"B\d+", batch_id or ""):
        return None
    return int(batch_id[1:])


def range_cover_defects(ranges: list[tuple[int, int]], batch_numbers: list[int]) -> list[str]:
    """Every existing batch number is in exactly one inclusive filename span."""
    defects: list[str] = []
    ordered = sorted(ranges)
    for index, (start, end) in enumerate(ordered):
        if end < start:
            defects.append("inverted_batch_range")
        if index and start <= ordered[index - 1][1]:
            defects.append("overlapping_batch_range")
    missing = 0
    multi = 0
    for number in batch_numbers:
        hits = sum(1 for start, end in ordered if start <= number <= end)
        if hits == 0:
            missing += 1
        elif hits > 1:
            multi += 1
    if missing:
        defects.append("batch_range_missing:" + str(missing))
    if multi:
        defects.append("batch_range_multi:" + str(multi))
    return defects


def epic_for_path(path: str) -> str:
    if path.startswith(MOSCOW):
        rel = path[len(MOSCOW) :]
        top = rel.split("/", 1)[0]
        if top == "woland" or top == "woland_v0001":
            return "P2-E02"
        if top in {"tests", "analyze_routine"}:
            return "P2-E03"
        if "/" not in rel:
            return "P2-E01"
        return {
            "omega_engine": "P2-E04",
            "os": "P2-E05",
            "cogops": "P2-E06",
            "pciv": "P2-E07",
            "eis": "P2-E08",
            "operads": "P2-E09",
            "govt": "P2-E10",
            "operations": "P2-E11",
            "applications": "P2-E12",
            "agents": "P2-E13",
            "pfp": "P2-E14",
            "symbol_game": "P2-E15",
            "_archive": "P2-E16",
        }.get(top, "UNASSIGNED")
    if path.startswith(RUST):
        rel = path[len(RUST) :]
        top = rel.split("/", 1)[0] if "/" in rel else "_rootfiles"
        return {
            "omega_engine": "P2-E17",
            "wdp": "P2-E18",
            "protocol": "P2-E19",
            "runtime": "P2-E19",
            "governance": "P2-E20",
            "three_role_gate": "P2-E20",
            "auth_incompleteness": "P2-E20",
            "po": "P2-E20",
            "core": "P2-E21",
        }.get(top, "P2-E22")
    return "UNASSIGNED"


def _shard(group_id: str, paths: list[str]) -> list[dict[str, Any]]:
    ordered = sorted(paths)
    if len(ordered) <= MAX_LEAF:
        return [{"id": group_id, "paths": ordered}]
    groups = []
    for index in range(0, len(ordered), MAX_LEAF):
        chunk = ordered[index : index + MAX_LEAF]
        groups.append({"id": f"{group_id}#s{index // MAX_LEAF:03d}", "paths": chunk})
    return groups


def _group_directory(prefix: str, files: list[str], group_prefix: str) -> list[dict[str, Any]]:
    direct: list[str] = []
    children: dict[str, list[str]] = collections.defaultdict(list)
    for path in files:
        rest = path[len(prefix) :]
        if "/" not in rest:
            direct.append(path)
        else:
            children[rest.split("/", 1)[0]].append(path)
    groups: list[dict[str, Any]] = []
    if direct:
        groups.extend(_shard(group_prefix + "/_files", direct))
    for name in sorted(children):
        subset = children[name]
        child_prefix = prefix + name + "/"
        child_id = group_prefix + "/" + name
        if len(subset) <= MAX_LEAF:
            groups.append({"id": child_id, "paths": sorted(subset)})
        else:
            groups.extend(_group_directory(child_prefix, subset, child_id))
    return groups


def partition_epic(epic: str, paths: list[str]) -> list[dict[str, Any]]:
    if len(paths) <= MAX_LEAF:
        return [{"id": epic, "parent": epic, "paths": sorted(paths)}]
    buckets: dict[str, list[str]] = collections.defaultdict(list)
    root = MOSCOW if paths[0].startswith(MOSCOW) else RUST
    for path in paths:
        rel = path[len(root) :]
        top = rel.split("/", 1)[0] if "/" in rel else "_rootfiles"
        buckets[top].append(path)
    groups: list[dict[str, Any]] = []
    for top in sorted(buckets):
        subset = buckets[top]
        if top == "_rootfiles":
            for group in _shard(f"{epic}/_rootfiles", subset):
                group["parent"] = epic
                groups.append(group)
            continue
        prefix = root + top + "/"
        group_prefix = f"{epic}/{top}"
        if len(subset) <= MAX_LEAF:
            groups.append({"id": group_prefix, "parent": epic, "paths": sorted(subset)})
        else:
            for group in _group_directory(prefix, subset, group_prefix):
                group["parent"] = epic
                groups.append(group)
    return groups


def kind_guess(path: str, mode: str, modality: str) -> str:
    name = path.rsplit("/", 1)[-1].lower()
    if mode == "120000":
        return "symlink"
    if mode == "160000":
        return "gitlink"
    if modality == "test":
        return "test"
    if modality == "receipt":
        return "receipt"
    if name.endswith((".md", ".rst", ".txt")):
        return "doc"
    if modality == "implementation":
        return "source"
    if name.endswith((".json", ".jsonl", ".yaml", ".yml", ".tsv", ".csv")):
        return "catalog"
    return "doc"


def is_test_path(path: str) -> bool:
    name = path.rsplit("/", 1)[-1].lower()
    return (
        "/tests/" in path
        or name.startswith("test_")
        or name.endswith("_test.py")
        or name.endswith("_test.rs")
        or name.endswith("_tests.rs")
    )


def source_code_path(path: str) -> bool:
    return Path(path).suffix.lower() in SOURCE_CODE_EXT


def inside_repo_path(path: str) -> bool:
    if not path or path.startswith("/") or path.startswith("\\"):
        return False
    if "\\" in path or path.startswith("../") or "/../" in path or path.endswith("/.."):
        return False
    return True


def git(repo: Path, args: list[str], check: bool = True) -> subprocess.CompletedProcess[bytes]:
    return subprocess.run(
        ["git", "-C", str(repo), *args],
        check=check,
        stdout=subprocess.PIPE,
        stderr=subprocess.PIPE,
    )


def rev_parse(repo: Path, rev: str) -> str:
    result = git(repo, ["rev-parse", rev])
    return result.stdout.decode("ascii").strip()


def is_ancestor(repo: Path, ancestor: str, descendant: str) -> bool:
    result = git(repo, ["merge-base", "--is-ancestor", ancestor, descendant], check=False)
    return result.returncode == 0


def ls_tree(repo: Path, commit: str, prefixes: list[str]) -> list[dict[str, Any]]:
    result = git(
        repo,
        ["-c", "core.quotepath=false", "ls-tree", "-r", "-z", "-l", commit, "--", *prefixes],
    )
    rows = []
    for line in result.stdout.split(b"\0"):
        if not line:
            continue
        try:
            left, path_b = line.split(b"\t", 1)
        except ValueError:
            continue
        mode_b, type_b, oid_b, size_b = left.split()
        rows.append(
            {
                "mode": mode_b.decode("ascii"),
                "object_type": type_b.decode("ascii"),
                "git_oid": oid_b.decode("ascii"),
                "byte_size": int(size_b),
                "path": git_path(path_b),
            }
        )
    return rows


def prefix_and_python_census(repo: Path, commit: str) -> tuple[dict[str, int], list[str], int]:
    result = git(repo, ["-c", "core.quotepath=false", "ls-tree", "-r", "-z", "--name-only", commit])
    counts: dict[str, int] = collections.Counter()
    outside_python: list[str] = []
    total = 0
    for raw in result.stdout.split(b"\0"):
        if not raw:
            continue
        path = git_path(raw)
        total += 1
        if _in_scope(path):
            continue
        counts[path.split("/", 1)[0]] += 1
        if path.endswith(".py"):
            outside_python.append(path)
    return dict(counts), outside_python, total


def _in_scope(path: str) -> bool:
    return path.startswith(MOSCOW) or path.startswith(RUST) or path.startswith(V013) or path.startswith(GATE)


def _feed_oids(stdin: Any, oids: list[str]) -> None:
    for oid in oids:
        stdin.write(oid.encode("ascii") + b"\n")
    stdin.close()


def cat_blobs(repo: Path, oids: list[str]) -> dict[str, bytes | None]:
    if not oids:
        return {}
    proc = subprocess.Popen(
        ["git", "-C", str(repo), "cat-file", "--batch"],
        stdin=subprocess.PIPE,
        stdout=subprocess.PIPE,
        stderr=subprocess.DEVNULL,
    )
    assert proc.stdin is not None and proc.stdout is not None
    feeder = threading.Thread(target=_feed_oids, args=(proc.stdin, oids))
    feeder.start()
    found: dict[str, bytes | None] = {}
    for oid in oids:
        header = proc.stdout.readline()
        if header.endswith(b" missing\n"):
            found[oid] = None
            continue
        parts = header.split()
        size = int(parts[2])
        payload = _read_exact(proc.stdout, size)
        newline = proc.stdout.read(1)
        if newline != b"\n":
            raise RuntimeError(f"cat-file framing broke for {oid}")
        found[oid] = payload
    feeder.join()
    proc.wait()
    return found


def hash_blobs(repo: Path, oids: list[str]) -> dict[str, dict[str, Any]]:
    if not oids:
        return {}
    proc = subprocess.Popen(
        ["git", "-C", str(repo), "cat-file", "--batch"],
        stdin=subprocess.PIPE,
        stdout=subprocess.PIPE,
        stderr=subprocess.DEVNULL,
    )
    assert proc.stdin is not None and proc.stdout is not None
    feeder = threading.Thread(target=_feed_oids, args=(proc.stdin, oids))
    feeder.start()
    out: dict[str, dict[str, Any]] = {}
    for index, oid in enumerate(oids, start=1):
        header = proc.stdout.readline()
        if header.endswith(b" missing\n"):
            out[oid] = {"sha256": None, "lfs_pointer": False, "missing": True, "symlink_target": None}
            continue
        size = int(header.split()[2])
        hasher = hashlib.sha256()
        lfs = False
        target = None
        remaining = size
        first = b""
        while remaining:
            chunk = proc.stdout.read(min(1 << 20, remaining))
            if not chunk:
                raise RuntimeError(f"short read for {oid}")
            if not first:
                first = chunk[:120]
                lfs = first.startswith(b"version https://git-lfs.github.com/spec/v1\n")
            hasher.update(chunk)
            remaining -= len(chunk)
        if proc.stdout.read(1) != b"\n":
            raise RuntimeError(f"cat-file framing broke for {oid}")
        if size <= 4096 and not lfs:
            # first may be the whole small blob
            target_bytes = first if size <= len(first) else first
            # re-read is not available; symlink targets are recovered below only when size <= 120
            if size <= 120:
                target = target_bytes[:size].decode("utf-8", errors="replace")
        out[oid] = {
            "sha256": hasher.hexdigest(),
            "lfs_pointer": lfs,
            "missing": False,
            "symlink_target": target if size <= 120 else None,
            "size": size,
        }
        if index % 5000 == 0:
            print(f"hashed {index}/{len(oids)}", file=sys.stderr)
    feeder.join()
    proc.wait()
    return out


def _read_exact(stream: Any, size: int) -> bytes:
    buf = bytearray()
    while len(buf) < size:
        chunk = stream.read(size - len(buf))
        if not chunk:
            break
        buf += chunk
    if len(buf) != size:
        raise RuntimeError("short cat-file read")
    return bytes(buf)


def diff_name_status(repo: Path, left: str, right: str, prefixes: list[str]) -> tuple[list[dict[str, Any]], str]:
    result = git(
        repo,
        ["-c", "core.quotepath=false", "diff", "--name-status", "-z", "-M", left, right, "--", *prefixes],
        check=False,
    )
    warning = result.stderr.decode("utf-8", errors="replace").strip()
    if result.returncode != 0:
        return [{"error": warning[:400]}], warning
    tokens = result.stdout.split(b"\0")
    if tokens and tokens[-1] == b"":
        tokens.pop()
    rows: list[dict[str, Any]] = []
    index = 0
    while index < len(tokens):
        status = tokens[index].decode("utf-8")
        index += 1
        if status.startswith(("R", "C")) and index + 1 < len(tokens):
            old = git_path(tokens[index])
            new = git_path(tokens[index + 1])
            index += 2
            rows.append({"status": status, "old_path": old, "new_path": new})
        elif index < len(tokens):
            path = git_path(tokens[index])
            index += 1
            rows.append({"status": status, "path": path})
    return rows, warning


def object_at(repo: Path, commit: str, path: str) -> dict[str, Any]:
    result = git(repo, ["rev-parse", f"{commit}:{path}"], check=False)
    if result.returncode != 0:
        return {"present": False, "git_oid": None, "object_type": None}
    oid = result.stdout.decode("ascii").strip()
    kind = git(repo, ["cat-file", "-t", oid]).stdout.decode("ascii").strip()
    return {"present": True, "git_oid": oid, "object_type": kind}


def deletion_commit(repo: Path, path: str) -> str | None:
    result = git(
        repo,
        ["log", "--diff-filter=D", "-n", "1", "--format=%H", "--", path],
        check=False,
    )
    text = result.stdout.decode("ascii").strip()
    return text or None


def write_json(path: Path, obj: Any) -> None:
    path.parent.mkdir(parents=True, exist_ok=True)
    path.write_text(dumps(obj) + "\n", encoding="utf-8", newline="\n")


def write_jsonl(path: Path, rows: list[dict[str, Any]]) -> None:
    path.parent.mkdir(parents=True, exist_ok=True)
    with path.open("w", encoding="utf-8", newline="\n") as handle:
        for row in rows:
            handle.write(dumps(row) + "\n")


def member_hash(paths: list[str]) -> str:
    return sha256_bytes(("\n".join(paths) + "\n").encode("utf-8"))


def modality_of(mat: Any, path: str) -> str:
    return mat.infer_modality(path)


def build_python_index(paths: list[str]) -> dict[str, list[str]]:
    index: dict[str, list[str]] = collections.defaultdict(list)
    for path in paths:
        if path.endswith("/__init__.py"):
            key = path[: -len("/__init__.py")].replace("/", ".")
        elif path.endswith(".py"):
            key = path[:-3].replace("/", ".")
        else:
            continue
        index[key].append(path)
        parts = key.split(".")
        for cut in range(1, len(parts)):
            index[".".join(parts[cut:])].append(path)
    return index


def resolve_python(
    path: str, node: ast.AST, index: dict[str, list[str]], known: set[str]
) -> list[dict[str, Any]]:
    edges: list[dict[str, Any]] = []
    if isinstance(node, ast.ImportFrom):
        dots = node.level or 0
        rest = node.module or ""
        if dots:
            parts = path.split("/")[:-1]
            up = dots - 1
            if up > len(parts):
                edges.append(_edge(path, node.lineno, None, None, "unresolved_dynamic", "python_import"))
                return edges
            base = parts[: len(parts) - up] if up else parts
            suffixes = [rest] if rest else [alias.name for alias in node.names]
            for suffix in suffixes:
                rel_parts = list(base)
                if suffix:
                    rel_parts.extend(suffix.split("."))
                rel = "/".join(rel_parts)
                candidates = [item for item in (rel + ".py", rel + "/__init__.py") if item in known]
                if len(candidates) == 1:
                    edges.append(_edge(path, node.lineno, candidates[0], None, "static", "python_import"))
                elif len(candidates) > 1:
                    edges.append(_edge(path, node.lineno, None, rel, "ambiguous", "python_import"))
                else:
                    edges.append(_edge(path, node.lineno, None, rel, "unresolved_dynamic", "python_import"))
            return edges
        module = rest
    elif isinstance(node, ast.Import):
        module = None
        for alias in node.names:
            edges.extend(_resolve_absolute(path, node.lineno, alias.name, index))
        return edges
    else:
        return edges
    edges.extend(_resolve_absolute(path, node.lineno, module, index))
    return edges


def _resolve_absolute(path: str, line: int, module: str, index: dict[str, list[str]]) -> list[dict[str, Any]]:
    top = module.split(".", 1)[0]
    if top in sys.stdlib_module_names:
        return [_edge(path, line, None, module, "external", "python_import")]
    hits = sorted(set(index.get(module, [])))
    if len(hits) == 1:
        return [_edge(path, line, hits[0], None, "static", "python_import")]
    if len(hits) > 1:
        return [_edge(path, line, None, module, "ambiguous", "python_import")]
    return [_edge(path, line, None, module, "external", "python_import")]


def _edge(
    source: str,
    line: int | None,
    target: str | None,
    target_ref: str | None,
    evidence: str,
    kind: str,
) -> dict[str, Any]:
    return {
        "source": source,
        "source_line": line,
        "target": target,
        "target_ref": target_ref,
        "evidence": evidence,
        "kind": kind,
    }


def python_edges_from_source(path: str, text: str, index: dict[str, list[str]], known: set[str]) -> list[dict[str, Any]]:
    try:
        tree = ast.parse(text)
    except SyntaxError:
        return [_edge(path, None, None, None, "unresolved_dynamic", "python_syntax")]
    edges: list[dict[str, Any]] = []

    def walk(node: ast.AST, conditional: bool) -> None:
        if isinstance(node, ast.If):
            for child in node.body:
                walk(child, True)
            for child in node.orelse:
                walk(child, True)
            return
        if isinstance(node, (ast.FunctionDef, ast.AsyncFunctionDef, ast.ClassDef)):
            for child in node.body:
                walk(child, True)
            return
        if isinstance(node, (ast.Import, ast.ImportFrom)):
            for edge in resolve_python(path, node, index, known):
                if conditional and edge["evidence"] == "static":
                    edge["evidence"] = "conditional"
                if is_test_path(path) and edge["evidence"] == "static":
                    edge["evidence"] = "test_only"
                edges.append(edge)
            return
        if isinstance(node, ast.Call):
            name = ""
            func = node.func
            if isinstance(func, ast.Name):
                name = func.id
            elif isinstance(func, ast.Attribute):
                name = func.attr
            if name in {"__import__", "import_module", "spec_from_file_location"}:
                edges.append(_edge(path, node.lineno, None, name, "unresolved_dynamic", "python_import"))
        for child in ast.iter_child_nodes(node):
            if isinstance(child, (ast.If, ast.FunctionDef, ast.AsyncFunctionDef, ast.ClassDef, ast.Import, ast.ImportFrom, ast.Call)):
                walk(child, conditional)
            else:
                for nested in ast.iter_child_nodes(child):
                    walk(nested, conditional)

    # The recursive walk above double-walks. Use a parent-aware single walk instead.
    edges.clear()
    parents: dict[ast.AST, ast.AST | None] = {tree: None}
    stack = [tree]
    while stack:
        current = stack.pop()
        for child in ast.iter_child_nodes(current):
            parents[child] = current
            stack.append(child)
    for node, _parent in parents.items():
        if isinstance(node, (ast.Import, ast.ImportFrom)):
            conditional = _python_conditional(node, parents)
            for edge in resolve_python(path, node, index, known):
                if conditional and edge["evidence"] == "static":
                    edge["evidence"] = "conditional"
                if is_test_path(path) and edge["evidence"] == "static":
                    edge["evidence"] = "test_only"
                edges.append(edge)
        elif isinstance(node, ast.Call):
            func = node.func
            name = func.id if isinstance(func, ast.Name) else func.attr if isinstance(func, ast.Attribute) else ""
            if name in {"__import__", "import_module", "spec_from_file_location"}:
                edges.append(_edge(path, getattr(node, "lineno", None), None, name, "unresolved_dynamic", "python_import"))
    return edges


def _python_conditional(node: ast.AST, parents: dict[ast.AST, ast.AST | None]) -> bool:
    current: ast.AST | None = node
    while current is not None:
        parent = parents.get(current)
        if isinstance(parent, (ast.If, ast.FunctionDef, ast.AsyncFunctionDef, ast.ClassDef)):
            return True
        current = parent
    return False


def rust_module_directory(path: str) -> str:
    """Directory Rust searches for `mod name;` declared in `path`.

    `lib.rs`, `main.rs`, and `mod.rs` search their parent. Any other
    `foo.rs` searches `foo/`, so `lean.rs` resolves `mod compiler` to
    `lean/compiler.rs`.
    """
    parent, name = path.rsplit("/", 1) if "/" in path else ("", path)
    if name in {"mod.rs", "lib.rs", "main.rs"}:
        return parent
    if name.endswith(".rs"):
        stem = name[:-3]
        return f"{parent}/{stem}" if parent else stem
    return parent


def crate_lib_roots(manifests: list[tuple[str, str]]) -> dict[str, str]:
    """Map a Cargo package name to its lib source, when that file is known."""
    roots: dict[str, str] = {}
    for path, text in manifests:
        try:
            data = tomllib.loads(text)
        except tomllib.TOMLDecodeError:
            continue
        package = data.get("package")
        if not isinstance(package, dict) or not isinstance(package.get("name"), str):
            continue
        lib = data.get("lib") if isinstance(data.get("lib"), dict) else {}
        lib_rel = lib.get("path") if isinstance(lib.get("path"), str) else "src/lib.rs"
        parent = path.rsplit("/", 1)[0] if "/" in path else ""
        target = f"{parent}/{lib_rel}" if parent else lib_rel
        roots[package["name"]] = target
    return roots


def rust_edges(
    path: str,
    text: str,
    files: set[str],
    crate_roots: dict[str, str],
) -> list[dict[str, Any]]:
    edges: list[dict[str, Any]] = []
    lines = text.splitlines()
    for number, line in enumerate(lines, start=1):
        cfg = CFG_RE.search(lines[number - 2]) if number > 1 else None
        evidence = "static"
        if cfg and "test" in cfg.group(1):
            evidence = "test_only"
        elif cfg:
            evidence = "conditional"
        if is_test_path(path) and evidence == "static":
            evidence = "test_only"
        match = RUST_MOD_RE.match(line)
        if match:
            name, closer = match.group(1), match.group(2)
            if closer == "{":
                continue
            directory = rust_module_directory(path)
            prefix = f"{directory}/" if directory else ""
            candidates = [f"{prefix}{name}.rs", f"{prefix}{name}/mod.rs"]
            hits = [item for item in candidates if item in files]
            if len(hits) == 1:
                edges.append(_edge(path, number, hits[0], None, evidence, "rust_mod"))
            else:
                edges.append(_edge(path, number, None, name, "unresolved_dynamic", "rust_mod"))
        if "include!" in line or "include_str!" in line:
            edges.append(_edge(path, number, None, "include", "unresolved_dynamic", "rust_include"))
    for match in RUST_USE_RE.finditer(text):
        clause = match.group(1).strip()
        line = text[: match.start()].count("\n") + 1
        head = clause.split("::", 1)[0].split("{", 1)[0].strip()
        if head in {"crate", "self", "super"}:
            edges.append(_edge(path, line, None, clause, "unresolved_dynamic", "rust_use"))
            continue
        target = crate_roots.get(head)
        if target in files:
            edges.append(_edge(path, line, target, head, evidence, "rust_use"))
        else:
            edges.append(_edge(path, line, None, head, "external", "rust_use"))
    return edges


def cargo_edges(path: str, text: str) -> list[dict[str, Any]]:
    try:
        data = tomllib.loads(text)
    except tomllib.TOMLDecodeError:
        return [_edge(path, None, None, None, "unresolved_dynamic", "cargo_dep")]
    edges: list[dict[str, Any]] = []
    for section, evidence in (("dependencies", "static"), ("dev-dependencies", "test_only"), ("build-dependencies", "conditional")):
        block = data.get(section) or {}
        if not isinstance(block, dict):
            continue
        for name, spec in sorted(block.items()):
            if isinstance(spec, dict) and spec.get("path"):
                edges.append(_edge(path, None, None, f"{name}={spec['path']}", evidence, "cargo_path_unresolved"))
            else:
                version = spec if isinstance(spec, str) else (spec.get("version") if isinstance(spec, dict) else None)
                edges.append(_edge(path, None, None, f"{name}@{version}", "external", "cargo_dep"))
    features = data.get("features") or {}
    if isinstance(features, dict):
        for name in sorted(features):
            edges.append(_edge(path, None, None, name, "conditional", "cargo_feature"))
    return edges


def reachable(seeds: list[str], edges: list[dict[str, Any]], follow: set[str]) -> list[str]:
    graph: dict[str, list[str]] = collections.defaultdict(list)
    for edge in edges:
        if edge["evidence"] in follow and edge["target"]:
            graph[edge["source"]].append(edge["target"])
    seen: set[str] = set()
    stack = list(seeds)
    while stack:
        current = stack.pop()
        if current in seen:
            continue
        seen.add(current)
        stack.extend(graph.get(current, []))
    return sorted(seen)


def function_body(text: str, name: str) -> str | None:
    match = re.search(rf"(?m)^def {re.escape(name)}\(.*?(?=^def |\Z)", text, re.S)
    if not match:
        return None
    return match.group(0)


def textbook_suffix(text: str) -> str | None:
    match = re.search(
        r'TEXTBOOK_MD\s*=\s*\(\s*MOSCOW\s*/\s*"([^"]+)"\s*/\s*"([^"]+)"\s*/\s*"([^"]+)"\s*/\s*"([^"]+)"\s*/\s*"([^"]+)"',
        text,
        re.S,
    )
    if not match:
        return None
    return "/".join(match.groups())


def main() -> int:
    if "WindowsApps" in sys.executable:
        print("refusing WindowsApps interpreter", file=sys.stderr)
        return 2
    repo = repo_root_from(Path(__file__).resolve())
    mat = load_matryoshka(repo)
    out_dir = repo / OUT_REL
    defects: list[str] = []
    residuals: list[dict[str, Any]] = []
    print("ls-tree", file=sys.stderr)
    s0_rows = ls_tree(repo, S0, [MOSCOW, RUST])
    main_commit = rev_parse(repo, "origin/main")
    main_rows = ls_tree(repo, main_commit, [MOSCOW, RUST])
    cited_s0 = ls_tree(repo, S0, [V013.rstrip("/"), GATE.rstrip("/")])
    cited_main = ls_tree(repo, main_commit, [V013.rstrip("/"), GATE.rstrip("/")])
    admin_counts, outside_python, tracked_total = prefix_and_python_census(repo, S0)
    print(f"tracked_total={tracked_total} census={len(s0_rows)}", file=sys.stderr)
    if len(s0_rows) + len(cited_s0) + sum(admin_counts.values()) != tracked_total:
        defects.append(
            "population_sum:"
            + str(len(s0_rows))
            + "+"
            + str(len(cited_s0))
            + "+"
            + str(sum(admin_counts.values()))
            + "!="
            + str(tracked_total)
        )

    blob_oids = sorted({row["git_oid"] for row in s0_rows + main_rows + cited_s0 + cited_main if row["object_type"] == "blob"})
    print(f"hashing {len(blob_oids)} blobs", file=sys.stderr)
    hashed = hash_blobs(repo, blob_oids)
    for oid, info in hashed.items():
        if info.get("missing"):
            defects.append("missing_blob:" + oid)

    by_s0 = {row["path"]: row for row in s0_rows}
    by_main = {row["path"]: row for row in main_rows}
    if len(by_s0) != len(s0_rows):
        defects.append("s0_duplicate_path")
    if len(by_main) != len(main_rows):
        defects.append("main_duplicate_path")

    print("diff", file=sys.stderr)
    diff_rows, diff_warning = diff_name_status(repo, S0, main_commit, [MOSCOW, RUST])
    if diff_rows and "error" in diff_rows[0] and "status" not in diff_rows[0]:
        residuals.append({"kind": "rename_detection", "detail": diff_rows[0]["error"]})
        diff_rows = []
    elif diff_warning:
        residuals.append({"kind": "census_tree_diff_stderr", "detail": diff_warning[:400]})
    rename_from: dict[str, dict[str, Any]] = {}
    rename_to: dict[str, dict[str, Any]] = {}
    for row in diff_rows:
        status = row.get("status", "")
        if status[:1] in {"R", "C"}:
            rename_from[row["old_path"]] = row
            rename_to[row["new_path"]] = row

    print("repo diff", file=sys.stderr)
    repo_diff_rows, repo_diff_warning = diff_name_status(repo, S0, main_commit, [])
    if repo_diff_rows and "error" in repo_diff_rows[0] and "status" not in repo_diff_rows[0]:
        residuals.append({"kind": "repository_name_status", "detail": repo_diff_rows[0]["error"]})
        repo_diff_rows = []
    elif repo_diff_warning:
        residuals.append({"kind": "repository_name_status_stderr", "detail": repo_diff_warning[:400]})
    count_proc = git(repo, ["rev-list", "--count", f"{S0}..{main_commit}"], check=False)
    if count_proc.returncode == 0 and count_proc.stdout.strip().isdigit():
        commits_s0_to_main: int | str = int(count_proc.stdout.decode("ascii").strip())
    else:
        commits_s0_to_main = "UNKNOWN"
    repo_status_counts: collections.Counter[str] = collections.Counter()
    repo_top_counts: dict[str, collections.Counter[str]] = collections.defaultdict(collections.Counter)
    repo_status_paths: list[dict[str, Any]] = []
    census_touch = 0
    outside_touch = 0
    for row in repo_diff_rows:
        status = str(row.get("status") or "")
        path = str(row.get("new_path") or row.get("path") or "")
        old = row.get("old_path")
        top_source = str(old or path)
        top = top_source.split("/", 1)[0] if top_source else ""
        touches = any(
            str(item or "").startswith(MOSCOW) or str(item or "").startswith(RUST) for item in (path, old)
        )
        if touches:
            census_touch += 1
        else:
            outside_touch += 1
        repo_status_counts[status] += 1
        repo_top_counts[top][status] += 1
        repo_status_paths.append(
            {
                "new_path": path,
                "old_path": old,
                "status": status,
                "top_level": top,
                "touches_census_trees": touches,
            }
        )
    if census_touch + outside_touch != len(repo_status_paths):
        defects.append("repository_status_partition")

    s0_oid_paths: dict[str, list[str]] = collections.defaultdict(list)
    main_oid_paths: dict[str, list[str]] = collections.defaultdict(list)
    for path, row in by_s0.items():
        if row["object_type"] == "blob":
            s0_oid_paths[row["git_oid"]].append(path)
    for path, row in by_main.items():
        if row["object_type"] == "blob":
            main_oid_paths[row["git_oid"]].append(path)

    print("wave1", file=sys.stderr)
    wave_rows = ls_tree(repo, WAVE1_COMMIT, [WAVE1_ROOT])
    wave_by_path = {row["path"]: row for row in wave_rows}
    needed = [
        WAVE1_ROOT + "plan/distillation/source_manifest.json",
        WAVE1_ROOT + "plan/batch_manifest.json",
        WAVE1_ROOT + "plan/distillation/exclusions.json",
    ]
    l1_paths = sorted(path for path in wave_by_path if "/l1/" in path and path.endswith(".json"))
    l2_paths = sorted(path for path in wave_by_path if "/l2/" in path and path.endswith(".json"))
    load_paths = needed + l1_paths + l2_paths
    loaded = cat_blobs(repo, [wave_by_path[path]["git_oid"] for path in load_paths])
    objects: dict[str, Any] = {}
    raw_folds: dict[str, bytes] = {}
    for path in load_paths:
        blob = loaded[wave_by_path[path]["git_oid"]]
        if blob is None:
            defects.append("wave1_blob_missing:" + path)
            continue
        if path.endswith("/fold.json"):
            raw_folds[path] = blob
        try:
            objects[path] = json.loads(blob.decode("utf-8"))
        except (UnicodeDecodeError, json.JSONDecodeError) as exc:
            defects.append(f"wave1_json:{path}:{exc.__class__.__name__}")

    manifest_rows = objects.get(needed[0]) or []
    batch_rows = objects.get(needed[1]) or []
    exclusion_rows = objects.get(needed[2]) or []
    if not isinstance(manifest_rows, list) or not isinstance(batch_rows, list) or not isinstance(exclusion_rows, list):
        defects.append("wave1_manifest_type")
        manifest_rows, batch_rows, exclusion_rows = [], [], []

    manifest_by_path: dict[str, dict[str, Any]] = {}
    for row in manifest_rows:
        path = str(row.get("path", ""))
        if path in manifest_by_path:
            defects.append("manifest_duplicate_path_row")
        manifest_by_path[path] = row
        if not inside_repo_path(path):
            defects.append("manifest_path_escapes")

    pin_rows = {row["path"]: row for row in ls_tree(repo, RECOVERY_PIN, [MOSCOW, RUST, V013.rstrip("/"), GATE.rstrip("/")])}
    recovery_oids = sorted({row["git_oid"] for row in pin_rows.values() if row["path"] in manifest_by_path and row["object_type"] == "blob"})
    # Hashes for manifest paths may already be in `hashed` when the oid matches S0.
    missing_hash = [oid for oid in recovery_oids if oid not in hashed]
    if missing_hash:
        hashed.update(hash_blobs(repo, missing_hash))

    git_meta: dict[str, dict[str, Any]] = {}
    admitted_bytes: dict[str, bytes] = {}
    segment_lines: list[str] = []
    empty_paths: list[str] = []
    batch_paths: list[str] = []
    for batch in batch_rows:
        for item in batch.get("files") or []:
            batch_paths.append(str(item.get("path")))

    manifest_oids = []
    manifest_oid_of: dict[str, str] = {}
    for path in manifest_by_path:
        row = pin_rows.get(path)
        if row is None or row["object_type"] != "blob":
            defects.append("manifest_path_absent_at_pin:" + path)
            continue
        manifest_oids.append(row["git_oid"])
        manifest_oid_of[path] = row["git_oid"]
    manifest_blobs = cat_blobs(repo, sorted(set(manifest_oids)))
    for path, oid in manifest_oid_of.items():
        blob = manifest_blobs.get(oid)
        if blob is None:
            defects.append("manifest_blob_missing:" + path)
            continue
        info = hashed.get(oid)
        git_digest = sha256_bytes(blob)
        if info and info.get("sha256") != git_digest:
            defects.append("hasher_disagrees:" + path)
        meta = manifest_by_path[path]
        view = admitted_byte_string(blob, meta.get("sha256"), meta.get("bytes"))
        relation = str(view["relation"])
        if len(blob) == 0:
            empty_paths.append(path)
        if view["admitted"] is None:
            defects.append("manifest_bytes_relation:" + relation + ":" + path)
            git_meta[path] = {
                "admitted_sha256": git_digest,
                "bytes": len(blob),
                "git_blob_bytes": len(blob),
                "git_blob_sha256": git_digest,
                "git_oid": oid,
                "newline_relation": relation,
                "sha256": git_digest,
                "total_lines": mat.count_lines(blob),
            }
            continue
        content = view["admitted"]
        admitted_bytes[path] = content
        admitted_sha = sha256_bytes(content)
        line_count = mat.count_lines(content)
        if line_count != meta.get("total_lines"):
            defects.append("manifest_total_lines:" + path)
        git_meta[path] = {
            "admitted_sha256": admitted_sha,
            "bytes": len(content),
            "git_blob_bytes": len(blob),
            "git_blob_sha256": git_digest,
            "git_oid": oid,
            "newline_relation": relation,
            "sha256": admitted_sha,
            "total_lines": line_count,
        }
        ranges = []
        for segment in meta.get("segments") or []:
            start, end = segment.get("byte_start"), segment.get("byte_end")
            if isinstance(start, bool) or isinstance(end, bool) or not isinstance(start, int) or not isinstance(end, int):
                defects.append("segment_type:" + path)
                continue
            ranges.append((start, end))
            expected_line = content.count(b"\n", 0, start) + 1 if 0 <= start <= len(content) else None
            if expected_line != segment.get("line_start"):
                defects.append("segment_line_start:" + path)
            if 0 <= start <= end <= len(content):
                segment_lines.append(
                    f"{path}\t{segment.get('index')}\t{start}\t{end}\t{sha256_bytes(content[start:end])}"
                )
        coverage = segment_coverage(len(content), ranges)
        if len(content) == 0:
            if coverage != "empty":
                defects.append("empty_coverage:" + path)
        elif coverage != "covered":
            defects.append(f"segment_coverage:{coverage}:{path}")
        elif sha256_bytes(b"".join(content[start:end] for start, end in sorted(ranges))) != admitted_sha:
            defects.append("segment_rejoin:" + path)
    defects.extend(batch_segment_defects(batch_rows, admitted_bytes))
    del admitted_bytes
    del manifest_blobs

    equation = coverage_equation(list(manifest_by_path), batch_paths, empty_paths)
    defects.extend(equation)
    for path in empty_paths:
        semantic_defects = empty_file_defects(0, git_meta[path]["sha256"], manifest_by_path[path].get("segments") or [], None)
        defects.extend(f"empty_file:{path}:{item}" for item in semantic_defects)

    forbidden_suffixes = tuple(mat.CALIBRATION_FORBIDDEN_PATHS)
    held_out = []
    for suffix in forbidden_suffixes:
        matches = sorted(path for path in pin_rows if path.endswith(suffix) and path.startswith(MOSCOW))
        if len(matches) != 1:
            defects.append("held_out_path_count:" + suffix)
            continue
        held_out.append(matches[0])
    held_blobs = cat_blobs(repo, [pin_rows[path]["git_oid"] for path in held_out if path in pin_rows])
    held_records = []
    for path in held_out:
        row = pin_rows[path]
        blob = held_blobs[row["git_oid"]]
        held_records.append(
            {
                "path": path,
                "git_oid": row["git_oid"],
                "sha256": sha256_bytes(blob or b""),
                "byte_size": len(blob or b""),
                "in_source_manifest": path in manifest_by_path,
                "in_plan_exclusions": any(item.get("path") == path for item in exclusion_rows),
                "inside_extraction": False,
                "semantic_record": None,
            }
        )
        if path in manifest_by_path:
            defects.append("held_out_was_admitted:" + path)

    citation_defects: list[dict[str, Any]] = []
    l1_by_structure: dict[str, list[dict[str, Any]]] = collections.defaultdict(list)
    l1_batch_numbers: dict[str, list[int]] = collections.defaultdict(list)
    mechanism_paths = {MOSCOW + "woland_v0001/contracts.py"}
    mechanism_l1: dict[str, list[str]] = collections.defaultdict(list)
    validation_manifest = {
        path: {"sha256": meta["admitted_sha256"], "total_lines": meta["total_lines"]} for path, meta in git_meta.items()
    }
    structures = ["cogops", "eis", "omega_engine", "operads", "os", "pciv", "root_notes", "woland"]
    for path in l1_paths:
        obj = objects.get(path)
        if not isinstance(obj, dict):
            defects.append("l1_missing:" + path)
            continue
        try:
            mat.validate_l1(dict(obj))
        except ValueError as exc:
            defects.append(f"validate_l1:{path}:{exc}")
        structure = path.split("/l1/")[1].split("/", 1)[0]
        batch_id = str(obj.get("batch_id") or Path(path).stem)
        number = batch_number(batch_id)
        if number is None:
            defects.append("l1_batch_id:" + path)
        else:
            l1_batch_numbers[structure].append(number)
        for record in obj.get("records") or []:
            if not isinstance(record, dict):
                defects.append("l1_record_type:" + path)
                continue
            record = dict(record)
            record["_batch"] = batch_id
            l1_by_structure[structure].append(record)
            for index, source in enumerate(record.get("sources") or []):
                reason = mat.validate_source(source, validation_manifest)
                if reason:
                    citation_defects.append({"layer": "l1", "path": path, "id": record.get("id"), "index": index, "defect": reason})
                elif isinstance(source, dict) and source.get("path") in mechanism_paths:
                    mechanism_l1[source["path"]].append(str(record.get("id")))
        for source in _source_paths_of(obj):
            if source not in manifest_by_path:
                citation_defects.append({"layer": "l1", "path": path, "id": None, "index": None, "defect": "slop_or_contradiction_path:" + source})

    if citation_defects:
        defects.append("citation_defects:" + str(len(citation_defects)))

    id_defects: list[dict[str, Any]] = []
    exclusion_arrays: dict[str, dict[tuple[str, str], list[Any]]] = {}
    measured_layers: dict[str, dict[str, int]] = {}
    for structure in structures:
        incoming = l1_by_structure.get(structure) or []
        incoming_ids = [record.get("id") for record in incoming]
        if any(not item for item in incoming_ids):
            defects.append("l1_blank_id:" + structure)
        if len(incoming_ids) != len(set(incoming_ids)):
            defects.append("l1_repeated_id:" + structure)
        fold_path = WAVE1_ROOT + f"l2/{structure}/fold.json"
        fold = objects.get(fold_path)
        if not isinstance(fold, dict):
            defects.append("fold_missing:" + structure)
            continue
        try:
            mat.validate_l2(dict(fold))
        except ValueError as exc:
            defects.append(f"validate_l2:{structure}:{exc}")
        receipt = mat.compute_fold_receipt("L2", structure, "fold", incoming, fold)
        _collect_id_defects(id_defects, structure, "fold", receipt)
        sub_records = 0
        sub_ranges = []
        arrays: dict[tuple[str, str], list[Any]] = {}
        _take_arrays(arrays, fold_path, fold)
        for path in l1_paths:
            if f"/l1/{structure}/" not in path:
                continue
            obj = objects.get(path) or {}
            _take_arrays(arrays, path, obj)
        for path in l2_paths:
            if f"/l2/{structure}/" not in path or path.endswith("/fold.json"):
                continue
            obj = objects.get(path)
            if not isinstance(obj, dict):
                continue
            _take_arrays(arrays, path, obj)
            try:
                mat.validate_l2(dict(obj))
            except ValueError as exc:
                defects.append(f"validate_l2_sub:{path}:{exc}")
            name = path.rsplit("/", 1)[-1]
            bounds = subfold_bounds(name)
            if bounds is None:
                defects.append("subfold_name:" + path)
                continue
            sub_ranges.append(bounds)
            sub_incoming = [
                record
                for record in incoming
                if (batch_number(str(record.get("_batch"))) or -1) >= bounds[0]
                and (batch_number(str(record.get("_batch"))) or -1) <= bounds[1]
            ]
            sub_receipt = mat.compute_fold_receipt("L2", structure, name, sub_incoming, obj)
            _collect_id_defects(id_defects, structure, name, sub_receipt)
            sub_records += len(obj.get("records") or [])
        if sub_ranges:
            defects.extend(f"{structure}:{item}" for item in range_cover_defects(sub_ranges, l1_batch_numbers.get(structure) or []))
        exclusion_arrays[structure] = arrays
        counts = layer_counts(len(fold.get("records") or []), sub_records)
        measured_layers[structure] = {
            **counts,
            "l1_records": len(incoming),
            "fold_slop": len(fold.get("slop_exclusions") or []),
            "fold_contradictions": len(fold.get("contradictions") or []),
            "fold_excluded": len(fold.get("fold_excluded") or []),
        }
        incoming_by_id = {record.get("id"): record for record in incoming if record.get("id")}
        for record in fold.get("records") or []:
            if not isinstance(record, dict):
                continue
            for parent_id in record.get("parent_ids") or []:
                parent = incoming_by_id.get(parent_id)
                if parent is None:
                    continue
                losses = preservation_losses(parent, record)
                if losses:
                    residuals.append(
                        {
                            "kind": "preservation",
                            "structure": structure,
                            "id": record.get("id"),
                            "parent_id": parent_id,
                            "losses": losses,
                        }
                    )
            for index, source in enumerate(record.get("sources") or []):
                reason = mat.validate_source(source, validation_manifest)
                if reason:
                    citation_defects.append(
                        {"layer": "l2", "path": fold_path, "id": record.get("id"), "index": index, "defect": reason}
                    )

    if any(item["defect"].startswith("citation") or True for item in citation_defects):
        # citation_defects already counted before the L2 loop appended more.
        pass
    l2_citation = [item for item in citation_defects if item["layer"] == "l2"]
    if l2_citation:
        defects.append("l2_citation_defects:" + str(len(l2_citation)))
    if id_defects:
        defects.append("id_account:" + str(len(id_defects)))

    print("index", file=sys.stderr)
    for structure, arrays in exclusion_arrays.items():
        refs = []
        for (path, field), array in sorted(arrays.items()):
            for index, item in enumerate(array):
                refs.append(
                    {
                        "field": field,
                        "index": index,
                        "layer": _layer_of(path),
                        "path": path,
                        "sha256": canonical_hash(item),
                        "structure": structure,
                    }
                )
        index_doc = {
            "exclusion_is_not_deletion": True,
            "fold": WAVE1_ROOT + f"l2/{structure}/fold.json",
            "measured": _exclusion_measured(arrays),
            "refs": refs,
            "structure": structure,
        }
        index_defects = exclusion_index_defects(refs, arrays)
        defects.extend(f"exclusion_index:{structure}:{item}" for item in index_defects)
        index_path = repo / WAVE1_ROOT / "l2" / structure / "coverage_index.json"
        write_json(index_path, index_doc)
        fold_path = WAVE1_ROOT + f"l2/{structure}/fold.json"
        patched = patch_fold_bytes(raw_folds[fold_path])
        parsed = json.loads(patched.decode("utf-8"))
        original = json.loads(raw_folds[fold_path].decode("utf-8"))
        if parsed.get("coverage_index") != "coverage_index.json":
            defects.append("fold_pointer:" + structure)
        parsed.pop("coverage_index", None)
        if parsed != original:
            defects.append("fold_records_changed:" + structure)
        (repo / fold_path).write_bytes(patched)

    print("census rows", file=sys.stderr)
    manifest_structure = {path: row.get("structure") for path, row in manifest_by_path.items()}
    manifest_lineage = {path: row.get("lineage_id") or "" for path, row in manifest_by_path.items()}
    pairs: list[tuple[str, str]] = []
    epic_paths: dict[str, list[str]] = collections.defaultdict(list)
    for path in by_s0:
        epic = epic_for_path(path)
        epic_paths[epic].append(path)
    groups = []
    for epic in sorted(epic_paths):
        groups.extend(partition_epic(epic, epic_paths[epic]))
    if "P2-E16" not in epic_paths:
        groups.append({"id": "P2-E16", "parent": "P2-E16", "paths": []})
    path_group = {}
    for group in groups:
        for path in group["paths"]:
            pairs.append((path, group["id"]))
            path_group[path] = group["id"]
    defects.extend(assignment_defects(pairs, set(by_s0)))
    if epic_paths.get("UNASSIGNED"):
        defects.append("unassigned_paths:" + str(len(epic_paths["UNASSIGNED"])))

    batch_path_set = set(batch_paths)
    empty_set = set(empty_paths)
    held_set = set(held_out)
    file_rows = []
    for path in sorted(by_s0):
        row = by_s0[path]
        info = hashed.get(row["git_oid"], {}) if row["object_type"] == "blob" else {}
        modality = modality_of(mat, path) if row["object_type"] == "blob" else "design"
        main_row = by_main.get(path)
        rename = rename_from.get(path)
        unique_move = None
        if row["object_type"] == "blob":
            s0_hits = s0_oid_paths.get(row["git_oid"]) or []
            main_hits = main_oid_paths.get(row["git_oid"]) or []
            if len(s0_hits) == 1 and len(main_hits) == 1 and s0_hits[0] != main_hits[0]:
                unique_move = main_hits[0]
        meta = git_meta.get(path)
        wave_class = {
            "admitted": path in manifest_by_path,
            "admitted_sha256": None if meta is None else meta["admitted_sha256"],
            "batch_path": path in batch_path_set,
            "empty_custody": path in empty_set,
            "git_blob_sha256": None if meta is None else meta["git_blob_sha256"],
            "held_out": path in held_set,
            "hash_match": None if meta is None else meta["newline_relation"] in {"git_blob", "lf_to_crlf"},
            "newline_relation": None if meta is None else meta["newline_relation"],
        }
        file_rows.append(
            {
                "byte_size": row["byte_size"] if row["object_type"] == "blob" else None,
                "epic": epic_for_path(path),
                "git_oid": row["git_oid"],
                "kind_guess": kind_guess(path, row["mode"], modality),
                "lfs_pointer": bool(info.get("lfs_pointer")),
                "lineage_id": manifest_lineage.get(path) or None,
                "lineage_source": "wave1_source_manifest" if path in manifest_lineage else "not_in_wave1_manifest",
                "main_git_oid": None if main_row is None else main_row["git_oid"],
                "main_oid_equal": None if main_row is None else main_row["git_oid"] == row["git_oid"],
                "main_path_present": main_row is not None,
                "modality_guess": modality,
                "mode": row["mode"],
                "object_type": row["object_type"],
                "partition_group": path_group.get(path),
                "path": path,
                "rename_new_path": None if rename is None else rename.get("new_path"),
                "rename_status": None if rename is None else rename.get("status"),
                "sha256": info.get("sha256"),
                "symlink_target": info.get("symlink_target") if row["mode"] == "120000" else None,
                "unique_blob_relocated_to": unique_move,
                "unavailable_reason": None
                if row["object_type"] == "blob" and not info.get("lfs_pointer") and not info.get("missing")
                else ("lfs_pointer" if info.get("lfs_pointer") else "non_blob" if row["object_type"] != "blob" else "missing_blob"),
                "wave1_structure_label": manifest_structure.get(path),
                "wave1": wave_class,
            }
        )

    added_rows = []
    for path in sorted(set(by_main) - set(by_s0)):
        row = by_main[path]
        info = hashed.get(row["git_oid"], {}) if row["object_type"] == "blob" else {}
        rename = rename_to.get(path)
        added_rows.append(
            {
                "byte_size": row["byte_size"] if row["object_type"] == "blob" else None,
                "git_oid": row["git_oid"],
                "mode": row["mode"],
                "object_type": row["object_type"],
                "path": path,
                "rename_old_path": None if rename is None else rename.get("old_path"),
                "rename_status": None if rename is None else rename.get("status"),
                "sha256": info.get("sha256"),
            }
        )

    duplicate_rows = []
    grouped: dict[tuple[str, str, int], list[str]] = collections.defaultdict(list)
    for row in file_rows:
        if row["object_type"] == "blob" and row["sha256"] and not row["lfs_pointer"] and row["mode"] in {"100644", "100755"}:
            grouped[(row["sha256"], row["mode"], row["byte_size"])].append(row["path"])
    for (digest, mode, size), paths in sorted(grouped.items()):
        if len(paths) < 2:
            continue
        duplicate_rows.append(
            {"byte_size": size, "count": len(paths), "mode": mode, "paths": sorted(paths), "sha256": digest}
        )

    print("dependencies", file=sys.stderr)
    py_paths = [row["path"] for row in s0_rows + cited_s0 if row["path"].endswith(".py")]
    py_paths.extend(outside_python)
    known_py = set(py_paths)
    py_index = build_python_index(py_paths)
    plan_path = MOSCOW + "analyze_routine/WOLAND_RETINUE_TEST_PLAN.json"
    plan_row = next(row for row in ls_tree(repo, S0, [plan_path]) if row["path"] == plan_path)
    plan_blob = cat_blobs(repo, [plan_row["git_oid"]])[plan_row["git_oid"]] or b""
    plan = json.loads(plan_blob.decode("utf-8"))
    seeds = sorted(path for path in (list(cited_s0_paths(cited_s0)) + _plan_seed_paths(plan)) if path in {row["path"] for row in s0_rows + cited_s0} or path.startswith(V013) or path.startswith(GATE))
    seed_set = set(seeds)
    # Also seed every cited crate file.
    for row in cited_s0:
        seed_set.add(row["path"])
    edges: list[dict[str, Any]] = []
    parsed: set[str] = set()
    queue = sorted(seed_set)
    rust_files = {row["path"] for row in cited_s0 if row["path"].endswith(".rs")}
    rust_files.update(item["path"] for item in s0_rows if item["path"].endswith(".rs"))
    cargo_rows = [
        row
        for row in s0_rows + cited_s0
        if row["path"].endswith("Cargo.toml") and row["object_type"] == "blob"
    ]
    cargo_blobs = cat_blobs(repo, [row["git_oid"] for row in cargo_rows])
    crate_roots = crate_lib_roots(
        [
            (row["path"], (cargo_blobs.get(row["git_oid"]) or b"").decode("utf-8", "replace"))
            for row in cargo_rows
            if cargo_blobs.get(row["git_oid"]) is not None
        ]
    )
    oid_by_path = {row["path"]: row for row in s0_rows + cited_s0}
    while queue and len(parsed) < 8000:
        path = queue.pop(0)
        if path in parsed:
            continue
        parsed.add(path)
        row = oid_by_path.get(path)
        if row is None or row["object_type"] != "blob":
            continue
        if row["byte_size"] > PARSE_BYTE_CAP:
            edges.append(_edge(path, None, None, "over_parse_cap", "unresolved_dynamic", "parse_cap"))
            continue
        blob = cat_blobs(repo, [row["git_oid"]]).get(row["git_oid"])
        if blob is None:
            continue
        text = blob.decode("utf-8", errors="replace")
        new_edges: list[dict[str, Any]] = []
        if path.endswith(".py"):
            new_edges.extend(python_edges_from_source(path, text, py_index, known_py))
        elif path.endswith(".rs"):
            new_edges.extend(rust_edges(path, text, rust_files, crate_roots))
        elif path.endswith("Cargo.toml"):
            new_edges.extend(cargo_edges(path, text))
        for match in STRING_PATH_RE.finditer(text):
            target = match.group(1)
            if target in by_s0 or target.startswith(V013) or target.startswith(GATE):
                new_edges.append(_edge(path, text[: match.start()].count("\n") + 1, target, None, "string_reference", "string_path"))
        if DISPATCH_RE.search(text):
            new_edges.append(_edge(path, None, None, "dispatch_pattern", "unresolved_dynamic", "dispatch_site"))
        if PORT_RE.search(text):
            new_edges.append(_edge(path, None, None, "port_pattern", "unresolved_dynamic", "port_pattern"))
        for edge in new_edges:
            edge["source_git_oid"] = row["git_oid"]
            edges.append(edge)
            if edge["evidence"] == "static" and edge["target"] and edge["target"] not in parsed:
                queue.append(edge["target"])
    if len(parsed) >= 8000 and queue:
        residuals.append({"kind": "dependency_walk_cap", "parsed": len(parsed), "remaining": len(queue)})

    static_nodes = reachable(sorted(seed_set), edges, {"static"})
    test_nodes = reachable(sorted(seed_set), edges, {"static", "test_only"})
    direct_static = [edge for edge in edges if edge["source"] in seed_set and edge["evidence"] == "static"]
    unresolved_classes = collections.Counter(edge["evidence"] for edge in edges if edge["evidence"] in {"unresolved_dynamic", "ambiguous"})

    print("history", file=sys.stderr)
    archive_docs = []
    for name in ("w-000-receipt.json", "w-001-v012-archive.json", "w-014-archive.json"):
        path = MOSCOW + "analyze_routine/" + name
        row = by_s0.get(path)
        if row is None:
            residuals.append({"kind": "archive_receipt_absent", "path": path})
            continue
        blob = cat_blobs(repo, [row["git_oid"]])[row["git_oid"]]
        document = json.loads((blob or b"").decode("utf-8"))
        archive_docs.append(
            {
                "path": path,
                "git_oid": row["git_oid"],
                "w_run_certificate": document.get("w_run_certificate"),
                "from": document.get("from"),
                "to": document.get("to"),
                "kept_live": document.get("kept_live"),
            }
        )
    trace_path = MOSCOW + "tests/test_woland_trace_and_archive_domain.py"
    trace_row = by_s0.get(trace_path)
    trace_blob = b"" if trace_row is None else (cat_blobs(repo, [trace_row["git_oid"]])[trace_row["git_oid"]] or b"")
    suffix = textbook_suffix(trace_blob.decode("utf-8", errors="replace"))
    historical_paths = []
    for item in archive_docs:
        for key in ("from", "to", "kept_live"):
            value = item.get(key)
            if isinstance(value, str) and value:
                historical_paths.append(value)
    if suffix:
        historical_paths.append(MOSCOW + suffix)
    else:
        residuals.append({"kind": "textbook_path", "detail": "TEXTBOOK_MD assignment did not match the extractor"})
    for rel in mat.WAVE0_PATHS:
        historical_paths.append(rel)
    historical_rows = []
    seen_hist: set[str] = set()
    for path in historical_paths:
        if path in seen_hist:
            continue
        seen_hist.add(path)
        at_s0 = object_at(repo, S0, path)
        at_main = object_at(repo, main_commit, path)
        deleted = deletion_commit(repo, path) if not at_s0["present"] else None
        parent_object = None
        if deleted:
            parent_object = object_at(repo, deleted + "^", path)
        historical_rows.append(
            {
                "path": path,
                "present_at_s0": at_s0["present"],
                "s0_git_oid": at_s0["git_oid"],
                "s0_object_type": at_s0["object_type"],
                "present_at_main": at_main["present"],
                "main_git_oid": at_main["git_oid"],
                "deletion_commit": deleted,
                "parent_of_deletion": parent_object,
                "current_replay": "not_run_in_p2_e00",
            }
        )

    obligations = []
    status_counts: dict[str, int] = collections.Counter()
    blocked_023 = None
    for test in plan.get("tests") or []:
        status = str(test.get("status"))
        status_counts[status] += 1
        if test.get("id") == "T-W-RUN-023":
            blocked_023 = {
                "id": test.get("id"),
                "registry_status": status,
                "current_replay": "not_run_in_p2_e00",
            }
        obligations.append(
            {
                "command": test.get("command"),
                "current_replay": "not_run_in_p2_e00",
                "file": test.get("file"),
                "id": test.get("id"),
                "registry_status": status,
                "source_paths": test.get("source_paths") or [],
                "wave_id": test.get("wave_id"),
            }
        )

    canon_path = MOSCOW + "woland_v0001/contracts.py"
    canon_text = _text_at(repo, by_s0, canon_path)
    canon_body = function_body(canon_text, "canonical_json_dumps")
    mechanism = {
        "admitted": False,
        "disposition_assigned": False,
        "id": "M-CAND-canonical-json",
        "implementation_paths": [canon_path],
        "l1_ids": sorted(set(mechanism_l1.get(canon_path, []))),
        "l2_ids": [],
        "observations": {
            "canonical_json_dumps_body_found": canon_body is not None,
            "canonical_body_calls_json_dumps": bool(canon_body and "json.dumps" in canon_body),
            "canonical_body_refuses_float": bool(canon_body and "CANONICAL_JSON_FLOAT_REFUSED" in canon_body),
        },
        "owners": [],
        "residual": "The function body was read as text. This census did not execute it. A registry row is listed only when its file or source_paths name this implementation.",
        "status": "candidate",
        "tests": tests_for_paths(obligations, {canon_path}),
    }
    for record in [item for structure in structures for item in (objects.get(WAVE1_ROOT + f"l2/{structure}/fold.json") or {}).get("records") or []]:
        for source in record.get("sources") or []:
            if isinstance(source, dict) and source.get("path") == canon_path:
                mechanism["l2_ids"].append(record.get("id"))
    mechanism["l2_ids"] = sorted(set(mechanism["l2_ids"]))

    regular = [row for row in file_rows if row["object_type"] == "blob" and not row["lfs_pointer"]]
    measured = {
        "administrative_exclusion_paths": sum(admin_counts.values()),
        "administrative_exclusion_prefixes": dict(sorted(admin_counts.items())),
        "changed_oid_paths": sum(1 for row in file_rows if row["main_path_present"] and row["main_oid_equal"] is False),
        "cited_not_absorbed_paths": len(cited_s0),
        "direct_static_dependency_edges": len(direct_static),
        "duplicate_groups": len(duplicate_rows),
        "executable_source_files": sum(1 for row in regular if source_code_path(row["path"]) and row["modality_guess"] in {"implementation", "test"}),
        "existing_test_files": sum(1 for row in file_rows if is_test_path(row["path"]) and Path(row["path"]).suffix.lower() in TEST_EXT),
        "historical_missing_at_s0": sum(1 for row in historical_rows if not row["present_at_s0"]),
        "historical_missing_at_s0_and_main": sum(1 for row in historical_rows if not row["present_at_s0"] and not row["present_at_main"]),
        "historical_present_at_s0": sum(1 for row in historical_rows if row["present_at_s0"]),
        "lfs_pointers": sum(1 for row in file_rows if row["lfs_pointer"]),
        "main_added_paths_in_census_trees": len(added_rows),
        "main_census_paths": len(by_main),
        "matched_recovery_paths": sum(1 for row in file_rows if row["wave1"]["hash_match"] is True),
        "mode_executable_100755": sum(1 for row in file_rows if row["mode"] == "100755"),
        "non_blob_objects": sum(1 for row in file_rows if row["object_type"] != "blob"),
        "registry_status_counts": dict(sorted(status_counts.items())),
        "s0_census_paths": len(file_rows),
        "s0_moscow_paths": sum(1 for path in by_s0 if path.startswith(MOSCOW)),
        "s0_rust_paths": sum(1 for path in by_s0 if path.startswith(RUST)),
        "static_dependency_edges": sum(1 for edge in edges if edge["evidence"] == "static"),
        "string_reference_edges_in_parsed_files": sum(1 for edge in edges if edge["kind"] == "string_path"),
        "template_families": "UNKNOWN",
        "test_only_edges": sum(1 for edge in edges if edge["evidence"] == "test_only"),
        "conditional_edges": sum(1 for edge in edges if edge["evidence"] == "conditional"),
        "external_edges": sum(1 for edge in edges if edge["evidence"] == "external"),
        "tracked_paths_at_s0": tracked_total,
        "transitive_static_nodes_including_seeds": len(static_nodes),
        "transitive_test_nodes_including_seeds": len(test_nodes),
        "uncovered_wave1_paths": sum(1 for row in file_rows if not row["wave1"]["admitted"] and not row["wave1"]["held_out"]),
        "unique_sha256": len({row["sha256"] for row in regular if row["sha256"]}),
        "unique_git_oids": len({row["git_oid"] for row in file_rows if row["object_type"] == "blob"}),
        "unresolved_edge_classes": dict(sorted(unresolved_classes.items())),
        "wave1_admitted_paths": len(manifest_by_path),
        "wave1_batch_entries": len(batch_paths),
        "wave1_batch_distinct_paths": len(set(batch_paths)),
        "wave1_empty_custody_paths": len(empty_paths),
        "wave1_batches": len(batch_rows),
        "wave1_newline_git_blob": sum(1 for meta in git_meta.values() if meta["newline_relation"] == "git_blob"),
        "wave1_newline_lf_to_crlf": sum(1 for meta in git_meta.values() if meta["newline_relation"] == "lf_to_crlf"),
        "wave1_newline_mismatch": sum(1 for meta in git_meta.values() if meta["newline_relation"] == "mismatch"),
        "wave1_newline_manifest_type": sum(1 for meta in git_meta.values() if meta["newline_relation"] == "manifest_type"),
        "commits_s0_to_main": commits_s0_to_main,
        "repository_name_status_path_count": len(repo_status_paths),
        "repository_name_status_touching_census_trees": census_touch,
        "repository_name_status_outside_census_trees": outside_touch,
    }
    unknown_relations = [
        name
        for name in {meta["newline_relation"] for meta in git_meta.values()}
        if name not in {"git_blob", "lf_to_crlf", "mismatch", "manifest_type"}
    ]
    if unknown_relations:
        defects.append("newline_relation_unknown:" + ",".join(sorted(unknown_relations)))
    for structure, counts in sorted(measured_layers.items()):
        measured[f"l1_records_{structure}"] = counts["l1_records"]
        measured[f"structure_fold_records_{structure}"] = counts["structure_fold_records"]
        measured[f"subfold_records_{structure}"] = counts["subfold_records"]
    measured["l1_records_sum_of_structures"] = sum(counts["l1_records"] for counts in measured_layers.values())
    measured["structure_fold_records_sum"] = sum(counts["structure_fold_records"] for counts in measured_layers.values())
    measured["subfold_records_sum"] = sum(counts["subfold_records"] for counts in measured_layers.values())

    group_rows = []
    for group in groups:
        paths = group["paths"]
        group_rows.append(
            {
                "id": group["id"],
                "member_sha256": member_hash(paths),
                "parent": group["parent"],
                "path_count": len(paths),
                "paths": paths,
            }
        )
    cross_counts: dict[tuple[str, str], int] = collections.Counter()
    for edge in edges:
        if edge["evidence"] != "static" or not edge["target"]:
            continue
        left = path_group.get(edge["source"])
        right = path_group.get(edge["target"])
        if left and right and left != right:
            cross_counts[(left, right)] += 1
    partition_doc = {
        "bound_max_files": MAX_LEAF,
        "cross_group_static_edge_counts": [
            {"count": count, "from_group": left, "to_group": right}
            for (left, right), count in sorted(cross_counts.items())
        ],
        "epics_without_paths": [
            {
                "id": "P2-E23",
                "path_count": None,
                "reason": "PHASE2 names P2-E23 as the seam and gives it no path list. This census assigns no files to it.",
            }
        ],
        "groups": group_rows,
        "partition_defects": assignment_defects(pairs, set(by_s0)),
    }

    review_outputs = []
    phase2_row = pin_rows.get(MOSCOW + "analyze_routine/PHASE2.md")
    if phase2_row:
        review_outputs.append({"class": "phase2_review_output", "git_oid": phase2_row["git_oid"], "path": phase2_row["path"], "commit": RECOVERY_PIN})
    for row in wave_rows:
        review_outputs.append({"class": "phase2_review_output", "git_oid": row["git_oid"], "path": row["path"], "commit": WAVE1_COMMIT})

    head = rev_parse(repo, "HEAD")
    head_parents = git(repo, ["rev-parse", f"{head}^@"]).stdout.decode("ascii").split()
    source_delta = {
        "added_paths": added_rows,
        "current_main": main_commit,
        "deleted_or_absent_s0_paths": [
            {
                "path": row["path"],
                "rename_new_path": row["rename_new_path"],
                "rename_status": row["rename_status"],
                "s0_git_oid": row["git_oid"],
                "unique_blob_relocated_to": row["unique_blob_relocated_to"],
            }
            for row in file_rows
            if not row["main_path_present"]
        ],
        "changed_paths": [
            {"main_git_oid": row["main_git_oid"], "path": row["path"], "s0_git_oid": row["git_oid"]}
            for row in file_rows
            if row["main_path_present"] and row["main_oid_equal"] is False
        ],
        "head": head,
        "head_parents": head_parents,
        "main_is_ancestor_of_head": is_ancestor(repo, main_commit, head),
        "recovery_pin": RECOVERY_PIN,
        "recovery_pin_is_ancestor_of_head": is_ancestor(repo, RECOVERY_PIN, head),
        "s0": S0,
        "s0_is_ancestor_of_head": is_ancestor(repo, S0, head),
        "unchanged_oid_paths": sum(1 for row in file_rows if row["main_oid_equal"] is True),
        "wave1_commit": WAVE1_COMMIT,
        "wave1_commit_is_ancestor_of_head": is_ancestor(repo, WAVE1_COMMIT, head),
        "repository_name_status": {
            "by_top_level": {
                top: dict(sorted(counts.items())) for top, counts in sorted(repo_top_counts.items())
            },
            "census_tree_pathspec_row_count": len(diff_rows),
            "command_scope": "git diff --name-status -z -M S0 origin/main",
            "commits_s0_to_main": commits_s0_to_main,
            "path_count": len(repo_status_paths),
            "paths_file": "repository_name_status.jsonl",
            "paths_outside_census_trees": outside_touch,
            "paths_touching_census_trees": census_touch,
            "status_counts": dict(sorted(repo_status_counts.items())),
        },
    }

    census_manifest = {
        "authority_effect": "None",
        "census_population": "experiments/anomalon/omega_engine_moscow and code/rust at S0",
        "crosswalk_columns": "files.jsonl fields wave1, main_oid_equal, main_path_present, rename_status, unique_blob_relocated_to",
        "dispositions_assigned": False,
        "measured": measured,
        "phase2_review_outputs_excluded_from_population": True,
        "s0": S0,
        "template_families_reason": "No structural rule with a parameter check and a delta check was applied. Exact sha256 groups are duplicate_groups.jsonl. Similar prose was not clustered.",
        "w_run_certificate": False,
    }
    reachability = {
        "absence_of_edge_is_not_irrelevance": True,
        "candidate_only": True,
        "config_reference_count_outside_parsed_files": "UNKNOWN",
        "direct_static_edges": len(direct_static),
        "dispatch_and_port_counts_outside_parsed_files": "UNKNOWN",
        "edges_file": "dependency_edges.jsonl",
        "native_dispatch_parser": "regex on parsed files only; unresolved when the pattern has no bound target",
        "parsed_files": len(parsed),
        "seeds": sorted(seed_set),
        "static_edges": measured["static_dependency_edges"],
        "string_reference_edges_in_parsed_files": measured["string_reference_edges_in_parsed_files"],
        "transitive_static_nodes_including_seeds": static_nodes,
        "transitive_test_nodes_including_seeds": test_nodes,
        "unresolved_edge_classes": measured["unresolved_edge_classes"],
        "walk_cap": 8000,
        "walk_complete": not any(item["kind"] == "dependency_walk_cap" for item in residuals),
    }
    historical = {
        "archive_receipts": archive_docs,
        "current_replay": "not_run_in_p2_e00",
        "dependencies": historical_rows,
        "registry_path": plan_path,
        "registry_top_status": plan.get("status"),
        "registry_status_counts": measured["registry_status_counts"],
        "t_w_run_023": blocked_023,
        "w_run_certificate": False,
    }
    empty_doc = {
        "paths": [
            {
                "byte_size": 0,
                "git_blob_sha256": git_meta[path]["git_blob_sha256"],
                "git_oid": git_meta[path]["git_oid"],
                "newline_relation": git_meta[path]["newline_relation"],
                "path": path,
                "semantic_record": None,
                "sha256": git_meta[path]["admitted_sha256"],
            }
            for path in sorted(empty_paths)
        ],
        "pinned_commit": RECOVERY_PIN,
        "role": "empty_file_custody",
    }
    held_doc = {
        "authority_promotion": False,
        "paths": held_records,
        "pinned_commit": RECOVERY_PIN,
        "plan_exclusion_count": len(exclusion_rows),
        "role": "calibration_held_out",
    }
    segment_digest = sha256_bytes(("\n".join(sorted(segment_lines)) + ("\n" if segment_lines else "")).encode("utf-8"))

    write_json(out_dir / "census_manifest.json", census_manifest)
    write_jsonl(out_dir / "files.jsonl", file_rows)
    write_jsonl(out_dir / "duplicate_groups.jsonl", duplicate_rows)
    write_json(
        out_dir / "template_families.json",
        {
            "families": [],
            "reason": census_manifest["template_families_reason"],
            "validated_template_family_count": "UNKNOWN",
        },
    )
    write_jsonl(out_dir / "dependency_edges.jsonl", edges)
    write_json(out_dir / "reachability.json", reachability)
    write_json(out_dir / "source_delta.json", source_delta)
    write_jsonl(out_dir / "repository_name_status.jsonl", repo_status_paths)
    write_json(out_dir / "historical_replay.json", historical)
    write_jsonl(out_dir / "mechanism_index.jsonl", [mechanism])
    write_jsonl(out_dir / "obligations.jsonl", obligations)
    write_json(out_dir / "partition_map.json", partition_doc)
    write_jsonl(out_dir / "citation_defects.jsonl", citation_defects)
    write_jsonl(out_dir / "id_account_defects.jsonl", id_defects)
    write_jsonl(out_dir / "preservation_residuals.jsonl", residuals)
    write_json(out_dir / "wave1_empty_file_receipt.json", empty_doc)
    write_json(out_dir / "wave1_held_out_receipt.json", held_doc)
    write_jsonl(
        out_dir / "review_output_custody.jsonl",
        review_outputs,
    )
    cited_rows = []
    for row in cited_s0:
        info = hashed.get(row["git_oid"], {})
        main_row = next((item for item in cited_main if item["path"] == row["path"]), None)
        cited_rows.append(
            {
                "byte_size": row["byte_size"],
                "census_population": False,
                "git_oid": row["git_oid"],
                "main_git_oid": None if main_row is None else main_row["git_oid"],
                "main_oid_equal": None if main_row is None else main_row["git_oid"] == row["git_oid"],
                "mode": row["mode"],
                "path": row["path"],
                "role": "cited_not_absorbed",
                "sha256": info.get("sha256"),
            }
        )
    write_jsonl(out_dir / "cited_targets.jsonl", cited_rows)

    output_hashes = {}
    for path in sorted(out_dir.rglob("*")):
        if (
            path.is_file()
            and "__pycache__" not in path.parts
            and path.suffix != ".pyc"
            and path.name not in {"verification_receipt.json", "verification_receipt.sha256"}
        ):
            output_hashes[path.relative_to(repo).as_posix()] = sha256_bytes(path.read_bytes())
    for structure in structures:
        fold_file = repo / WAVE1_ROOT / "l2" / structure / "fold.json"
        index_file = repo / WAVE1_ROOT / "l2" / structure / "coverage_index.json"
        output_hashes[fold_file.relative_to(repo).as_posix()] = sha256_bytes(fold_file.read_bytes())
        output_hashes[index_file.relative_to(repo).as_posix()] = sha256_bytes(index_file.read_bytes())

    exit_status = integrity_exit(defects)
    receipt = {
        "command": [sys.executable, str(Path(__file__).resolve())],
        "current_main": main_commit,
        "defects": defects,
        "exit_status": exit_status,
        "head": head,
        "head_role": "commit_read",
        "input_blobs": {path: wave_by_path[path]["git_oid"] for path in needed if path in wave_by_path},
        "interpreter": sys.executable,
        "measured": measured,
        "output_sha256": output_hashes,
        "recovery_pin": RECOVERY_PIN,
        "residual_counts": {
            "citation_defects": len(citation_defects),
            "id_account_defects": len(id_defects),
            "preservation_residuals": len(residuals),
        },
        "s0": S0,
        "segment_coverage_sha256": segment_digest,
        "wave1_commit": WAVE1_COMMIT,
        "w_run_certificate": False,
    }
    receipt_path = out_dir / "verification_receipt.json"
    write_json(receipt_path, receipt)
    (out_dir / "verification_receipt.sha256").write_text(
        sha256_bytes(receipt_path.read_bytes()) + "\n", encoding="utf-8", newline="\n"
    )
    print(f"exit={exit_status} defects={len(defects)}", file=sys.stderr)
    return exit_status


def cited_s0_paths(rows: list[dict[str, Any]]) -> list[str]:
    return [row["path"] for row in rows]


def _plan_seed_paths(plan: dict[str, Any]) -> list[str]:
    seeds = []
    for test in plan.get("tests") or []:
        if isinstance(test.get("file"), str):
            seeds.append(test["file"])
        for path in test.get("source_paths") or []:
            if isinstance(path, str):
                seeds.append(path)
    return seeds


def _source_paths_of(obj: dict[str, Any]) -> list[str]:
    found = []
    for key in ("slop_exclusions", "contradictions"):
        for item in obj.get(key) or []:
            if isinstance(item, dict):
                paths = item.get("paths") or []
                if item.get("path"):
                    paths = [item.get("path"), *paths]
                for path in paths:
                    if isinstance(path, str):
                        found.append(path)
    return found


def _collect_id_defects(sink: list[dict[str, Any]], structure: str, fold_id: str, receipt: dict[str, Any]) -> None:
    for key in (
        "unaccounted_ids",
        "multi_disposition_ids",
        "foreign_parent_ids",
        "duplicate_incoming_ids",
        "orphan_output_ids",
        "invalid_exclusions",
    ):
        values = receipt.get(key) or []
        if values:
            sink.append({"fold_id": fold_id, "ids": values, "kind": key, "structure": structure})


def _take_arrays(arrays: dict[tuple[str, str], list[Any]], path: str, obj: dict[str, Any]) -> None:
    for field in ("slop_exclusions", "contradictions"):
        value = obj.get(field) or []
        if isinstance(value, list):
            arrays[(path, field)] = value


def _layer_of(path: str) -> str:
    if "/l1/" in path:
        return "l1"
    if path.endswith("/fold.json"):
        return "structure_fold"
    return "subfold"


def _exclusion_measured(arrays: dict[tuple[str, str], list[Any]]) -> dict[str, int]:
    counts = {
        "l1_contradictions": 0,
        "l1_slop": 0,
        "structure_fold_contradictions": 0,
        "structure_fold_slop": 0,
        "subfold_contradictions": 0,
        "subfold_slop": 0,
    }
    for (path, field), array in arrays.items():
        layer = _layer_of(path)
        if field == "slop_exclusions":
            counts[f"{layer}_slop"] += len(array)
        else:
            counts[f"{layer}_contradictions"] += len(array)
    return counts


def _text_at(repo: Path, rows: dict[str, dict[str, Any]], path: str) -> str:
    row = rows.get(path)
    if row is None:
        return ""
    blob = cat_blobs(repo, [row["git_oid"]]).get(row["git_oid"]) or b""
    return blob.decode("utf-8", errors="replace")


if __name__ == "__main__":
    sys.exit(main())
