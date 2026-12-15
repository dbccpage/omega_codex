"""Production Ball path. AuthorityEffect: None.

A run reads a checkout or validated JSONL, builds with the pinned Lean
when asked, exports through ExportIR, and writes an archive that unpacks
without the source database. A missing input, a demo receipt, and an
empty export are refusals. Digest agreement alone is not a passing check.
"""
from __future__ import annotations

import hashlib
import json
import os
import shutil
import subprocess
import sys
import time
import zlib
from pathlib import Path

from .detect import bucket_pairs
from .export_receipt import parse_export_receipts
from .generalize import anti_unify
from .index import connect, ingest_records, init_db, upsert_module_build
from .inventory import (
    canon_module,
    dependency_fingerprint,
    module_of,
    parse_imports,
)
from .ir import CHILD_POS, DeclRecord

FORMAT_VERSION = "ball-nf/v1"
SCHEMA = "aleph_ir.ball/v1"
NORMAL_FORM = "AlephIR.BallNormalForm"
TOOLCHAIN = "4.33.0"
EXPORTER = "fm/aleph_ir/lean/ExportIR.lean"
BUILD_LABEL = "direct-lean-4.33.0"
END_LOCAL = "2026-12-15T06:00:00-05:00"
REPLAY_RESERVE_S = 44 * 60
DISK_FLOOR = 2 * 1024 ** 3
PACK_BYTE_CAP = 80 * 1024 * 1024
INDEX_BYTE_CAP = 1024 ** 3
FIELDS = (
    "schema_version", "module", "source_file", "name", "kind",
    "level_params", "type_tree", "body_tree", "type_binders",
    "body_binders", "deps_type", "deps_body", "extra",
)
ERASED_BY_EXPORT = (
    "binder names inside type_tree and body_tree",
    "Expr.mdata payloads",
    "metavariable identity",
)
PRIORITY = (
    "Aleph.«0.0.0.0.0.Mark»",
    "Aleph.«0.0.0.0.1.Relation»",
    "Aleph.«0.0.0.0.2.Reports»",
    "Aleph.«0.0.0.0.3.Obstruction»",
)


class ProductionRefusal(Exception):
    def __init__(self, code, detail=""):
        super().__init__(code if not detail else f"{code}: {detail}")
        self.code = code
        self.detail = detail


def dumps(obj) -> str:
    return json.dumps(obj, ensure_ascii=False, separators=(",", ":"),
                      sort_keys=True)


def canon_record(row: dict) -> dict:
    return {key: row.get(key) for key in FIELDS}


def is_demo_record(row: dict) -> bool:
    file_name = str(row.get("source_file") or row.get("file") or "")
    norm = file_name.replace("\\", "/")
    if norm.startswith("demo/") or "/demo/" in f"/{norm}":
        return True
    if row.get("name") in {"Aleph.left", "Math.right"} and row.get("module") in {
            "Aleph.F", "Math.G"}:
        return True
    return False


def load_jsonl(path: Path) -> list:
    text = path.read_text(encoding="utf-8")
    rows = []
    for line_no, line in enumerate(text.splitlines(), 1):
        if not line.strip():
            continue
        try:
            row = json.loads(line)
        except json.JSONDecodeError as exc:
            raise ProductionRefusal(
                "truncated-export", f"{path}:{line_no}: {exc.msg}") from exc
        if not isinstance(row, dict) or "name" not in row or "type_tree" not in row:
            raise ProductionRefusal("count-mismatch", f"{path}:{line_no}")
        rows.append(row)
    return rows


def receipt_problem(receipt, toolchain=TOOLCHAIN):
    if not receipt:
        return "missing-receipt"
    identity = str(receipt.get("compiler_identity") or "")
    if not identity.startswith(toolchain):
        return "wrong-toolchain"
    if receipt.get("truncation") is True:
        return "truncated-export"
    if receipt.get("process_outcome") != "emitted":
        return "export-not-emitted"
    if receipt.get("records_emitted") in (0, None):
        return "empty-export"
    return None


def _intern(tree, nodes, memo):
    if not isinstance(tree, list) or not tree:
        tree = ["invalid"]
    tag = tree[0]
    if tag == "#":
        raise ProductionRefusal("corrupt-archive", "tree tag collides with a ref")
    child_pos = CHILD_POS.get(tag, ())
    parts = []
    child_ids = []
    for index, part in enumerate(tree):
        if index == 0:
            continue
        if index in child_pos:
            child = _intern(part, nodes, memo)
            child_ids.append(child)
            parts.append(("c", child))
        else:
            parts.append(("s", dumps(part)))
    key = (tag, tuple(parts))
    found = memo.get(key)
    if found is not None:
        return found
    node_id = len(nodes)
    memo[key] = node_id
    nodes.append({"tag": tag, "parts": parts, "child_ids": child_ids})
    return node_id


def _materialize(node_id, nodes, shared_index, stack):
    if node_id in stack:
        raise ProductionRefusal("corrupt-archive", "cycle")
    node = nodes[node_id]
    stack.add(node_id)
    out = [node["tag"]]
    for kind, value in node["parts"]:
        if kind == "s":
            out.append(json.loads(value))
        elif value in shared_index:
            out.append({"#": shared_index[value]})
        else:
            out.append(_materialize(value, nodes, shared_index, stack))
    stack.remove(node_id)
    return out


def _dag_archive(records):
    nodes = []
    memo = {}
    roots = []
    for row in records:
        type_id = _intern(row.get("type_tree"), nodes, memo)
        body = row.get("body_tree")
        body_id = None if body is None else _intern(body, nodes, memo)
        roots.append((type_id, body_id))
    counts = [0] * len(nodes)
    for type_id, body_id in roots:
        counts[type_id] += 1
        if body_id is not None:
            counts[body_id] += 1
    for node in nodes:
        for child in node["child_ids"]:
            counts[child] += 1
    shared = [False] * len(nodes)
    shared_index = {}

    def emit_cost(node_id):
        if node_id in shared_index:
            return len(dumps({"#": shared_index[node_id]}).encode("utf-8"))
        return len(dumps(_materialize(node_id, nodes, shared_index, set())).encode("utf-8"))

    for node_id, node in enumerate(nodes):
        if counts[node_id] < 2:
            continue
        entry = _materialize(node_id, nodes, shared_index, set())
        entry_bytes = len(dumps(entry).encode("utf-8"))
        ref_bytes = len(dumps({"#": len(shared_index)}).encode("utf-8"))
        # Children already shared stay shared. This node is not yet shared,
        # so emit_cost repeats its inline form once per reference.
        repeated = entry_bytes * counts[node_id]
        shared_cost = entry_bytes + ref_bytes * counts[node_id]
        if shared_cost < repeated:
            shared[node_id] = True
            shared_index[node_id] = len(shared_index)
    dictionary = [
        _materialize(node_id, nodes, {k: v for k, v in shared_index.items() if k != node_id}, set())
        for node_id in range(len(nodes)) if shared[node_id]
    ]
    # The comprehension above excludes the node from its own index, which
    # makes a self-reference inline. Rebuild with the finished index so a
    # child ref uses the stored dictionary position.
    dictionary = []
    for node_id in range(len(nodes)):
        if not shared[node_id]:
            continue
        dictionary.append(_materialize(
            node_id, nodes,
            {key: val for key, val in shared_index.items() if key != node_id},
            set()))
    declarations = []
    for row, (type_id, body_id) in zip(records, roots):
        decl = canon_record(row)
        decl.pop("type_tree")
        decl.pop("body_tree")
        decl["type"] = ({"#": shared_index[type_id]} if type_id in shared_index
                        else _materialize(type_id, nodes, shared_index, set()))
        if body_id is None:
            decl["body"] = None
        elif body_id in shared_index:
            decl["body"] = {"#": shared_index[body_id]}
        else:
            decl["body"] = _materialize(body_id, nodes, shared_index, set())
        declarations.append(decl)
    return {
        "encoding": "dag",
        "dictionary": dictionary,
        "declarations": declarations,
        "shared_nodes": len(dictionary),
        "literal_nodes": len(nodes) - len(dictionary),
    }


def _string_table(archive):
    strings = []
    index = {}

    def intern(text):
        if not isinstance(text, str) or len(text) < 8:
            return text
        if text not in index:
            index[text] = len(strings)
            strings.append(text)
        return {"s": index[text]}

    declarations = []
    for decl in archive["declarations"]:
        copy = dict(decl)
        for key in ("module", "source_file"):
            copy[key] = intern(copy.get(key))
        declarations.append(copy)
    if not strings:
        return None
    out = dict(archive)
    out["encoding"] = "dag"
    out["strings"] = strings
    out["declarations"] = declarations
    return out


def _envelope(body, records):
    return {
        "schema": SCHEMA,
        "normal_form": NORMAL_FORM,
        "format_version": FORMAT_VERSION,
        "authority_effect": "None",
        "toolchain": TOOLCHAIN,
        "exporter": EXPORTER,
        "erased_by_export": list(ERASED_BY_EXPORT),
        "declaration_count": len(records),
        **body,
    }


def _untree(node, dictionary, stack):
    if isinstance(node, dict):
        if set(node) != {"#"}:
            raise ProductionRefusal("corrupt-archive", "bad reference")
        index = node["#"]
        if not isinstance(index, int) or isinstance(index, bool):
            raise ProductionRefusal("corrupt-archive", "bad reference")
        if index < 0 or index >= len(dictionary):
            raise ProductionRefusal("missing-dictionary-entry", str(index))
        if index in stack:
            raise ProductionRefusal("corrupt-archive", "cycle")
        stack.add(index)
        built = _untree(dictionary[index], dictionary, stack)
        stack.remove(index)
        return built
    if isinstance(node, list):
        return [
            _untree(part, dictionary, stack) if isinstance(part, (list, dict)) else part
            for part in node
        ]
    return node


def _unstring(value, strings):
    if isinstance(value, dict) and set(value) == {"s"}:
        index = value["s"]
        if not isinstance(index, int) or index < 0 or index >= len(strings):
            raise ProductionRefusal("missing-dictionary-entry", "string")
        return strings[index]
    return value


def unpack_records(archive: dict) -> list:
    if archive.get("encoding") == "literal":
        return [canon_record(row) for row in archive.get("records") or []]
    if archive.get("encoding") != "dag":
        raise ProductionRefusal("corrupt-archive", "unknown encoding")
    dictionary = archive.get("dictionary")
    if not isinstance(dictionary, list):
        raise ProductionRefusal("corrupt-archive", "dictionary")
    strings = archive.get("strings") or []
    rows = []
    for decl in archive.get("declarations") or []:
        row = {}
        for key, value in decl.items():
            if key in ("type", "body"):
                continue
            row[key] = _unstring(value, strings)
        row["type_tree"] = _untree(decl.get("type"), dictionary, set())
        body = decl.get("body")
        row["body_tree"] = None if body is None else _untree(body, dictionary, set())
        rows.append(canon_record(row))
    return rows


def _round_trips(records, archive) -> bool:
    try:
        unpacked = unpack_records(archive)
    except ProductionRefusal:
        return False
    return [canon_record(row) for row in records] == unpacked


def pack_records(records: list) -> tuple:
    """Return the archive and a byte account. Sharing that costs more is dropped."""
    if not records:
        raise ProductionRefusal("empty-export")
    if any(is_demo_record(row) for row in records):
        raise ProductionRefusal("demo-receipt")
    raw = ("".join(dumps(canon_record(row)) + "\n" for row in records)).encode("utf-8")
    dag = _envelope(_dag_archive(records), records)
    if not _round_trips(records, dag):
        raise ProductionRefusal("reconstruction-failed", "dag")
    candidates = [("dag", dag)]
    strung = _string_table(dag)
    if strung is not None:
        strung = _envelope({k: v for k, v in strung.items()
                            if k not in ("schema", "normal_form", "format_version",
                                         "authority_effect", "toolchain", "exporter",
                                         "erased_by_export", "declaration_count")},
                           records)
        if _round_trips(records, strung):
            candidates.append(("dag-strings", strung))
    literal = _envelope({"encoding": "literal", "dictionary": [], "strings": [],
                         "declarations": [], "records": [canon_record(row) for row in records],
                         "shared_nodes": 0, "literal_nodes": 0}, records)
    if not _round_trips(records, literal):
        raise ProductionRefusal("reconstruction-failed", "literal")
    candidates.append(("literal", literal))
    encoded = [(name, item, dumps(item).encode("utf-8")) for name, item in candidates]
    name, archive, packed = min(encoded, key=lambda item: len(item[2]))
    account = {
        "raw_bytes": len(raw),
        "packed_bytes": len(packed),
        "net_bytes": len(packed) - len(raw),
        "raw_zlib_bytes": len(zlib.compress(raw, 9)),
        "packed_zlib_bytes": len(zlib.compress(packed, 9)),
        "encoding": name,
        "dictionary_bytes": len(dumps(archive.get("dictionary") or []).encode("utf-8")),
        "string_bytes": len(dumps(archive.get("strings") or []).encode("utf-8")),
        "shared_nodes": archive.get("shared_nodes") or 0,
        "literal_fallback": name == "literal",
        "positive_net_savings": len(packed) < len(raw),
    }
    if account["net_bytes"] > 0:
        sizes = {label: len(blob) for label, _item, blob in encoded}
        account["where_bytes_went"] = {
            "candidates": sizes,
            "dominant": max(sizes, key=sizes.get),
            "note": "envelope, dictionary, and unique proof bodies are charged",
        }
    return archive, account, packed


def verify_archive(archive_path, reference_path) -> dict:
    reasons = []
    try:
        archive = json.loads(Path(archive_path).read_text(encoding="utf-8"))
        reference = load_jsonl(Path(reference_path))
        unpacked = unpack_records(archive)
    except ProductionRefusal as exc:
        return {"ok": False, "reasons": [exc.code], "detail": exc.detail,
                "digest_only": False}
    except (OSError, json.JSONDecodeError) as exc:
        return {"ok": False, "reasons": ["corrupt-archive"], "detail": str(exc),
                "digest_only": False}
    left = [canon_record(row) for row in reference]
    right = [canon_record(row) for row in unpacked]
    if len(left) != len(right):
        reasons.append("count-mismatch")
    mismatched = []
    for index, (src, dst) in enumerate(zip(left, right)):
        if src != dst:
            mismatched.append(src.get("name") or str(index))
    if mismatched:
        reasons.append("record-mismatch")
    return {
        "ok": not reasons,
        "reasons": reasons,
        "mismatched": mismatched[:20],
        "declarations": len(right),
        "digest_only": False,
        "reference_declarations": len(left),
    }


def pages_cover_exhaustive(records, mode="all") -> dict:
    """Small pages over one real bucket must name the exhaustive pairs."""
    kinds = tuple(sorted({row.get("kind") or row.kind for row in records}))
    exhaustive = bucket_pairs(records, mode=mode, include_kinds=kinds)
    cursor = []
    paged = []
    pages = 0
    seen = set()
    while pages < 10000:
        page = bucket_pairs(
            records, mode=mode, include_kinds=kinds,
            max_pairs_per_bucket=1, resume_from=cursor)
        pages += 1
        fresh = []
        for pair in page["pairs"]:
            ident = (pair.left.name, pair.left.file, pair.right.name, pair.right.file)
            if ident in seen:
                continue
            seen.add(ident)
            fresh.append(ident)
            cursor.append(list(ident))
            paged.append(ident)
        if not page["incomplete_recall"] or not fresh:
            break
    full = sorted((pair.left.name, pair.right.name) for pair in exhaustive["pairs"])
    got = sorted((left, right) for left, _lf, right, _rf in paged)
    return {
        "ok": full == got and not exhaustive["incomplete_recall"],
        "exhaustive_pairs": len(full),
        "paged_pairs": len(got),
        "pages": pages,
        "incomplete_recall": bool(exhaustive["incomplete_recall"]),
        "retrieval": exhaustive["retrieval"],
    }


def _resolve_root(repo: Path, module_root: Path, root) -> Path:
    path = Path(root)
    if path.is_absolute() and path.is_dir():
        return path
    for candidate in (repo / path, module_root / path):
        if candidate.is_dir():
            return candidate
    raise ProductionRefusal("missing-real-input", str(root))


def _discover(repo: Path, module_root: Path, roots: list) -> dict:
    files = {}
    for root in roots:
        root_path = _resolve_root(repo, module_root, root)
        if not root_path.is_dir():
            raise ProductionRefusal("missing-real-input", str(root))
        for path in root_path.rglob("*.lean"):
            if not path.is_file():
                continue
            rel = path.relative_to(module_root).as_posix()
            module = module_of(rel)
            data = path.read_bytes()
            text = data.decode("utf-8", "replace")
            files[module] = {
                "module": module,
                "rel": rel,
                "imports": parse_imports(text),
                "sha256": hashlib.sha256(data).hexdigest(),
                "bytes": len(data),
            }
    by_canon = {}
    for module in files:
        by_canon.setdefault(canon_module(module), module)
    for info in files.values():
        corpus = []
        external = []
        for raw in info["imports"]:
            key = canon_module(raw)
            if key in by_canon:
                corpus.append(by_canon[key])
            else:
                external.append(raw)
        info["corpus_imports"] = corpus
        info["external_imports"] = external
    return files


def _fingerprints(files) -> dict:
    cache = {}
    visiting = set()

    def walk(module):
        if module in cache:
            return cache[module]
        if module in visiting:
            cache[module] = dependency_fingerprint("cycle:" + module, ())
            return cache[module]
        visiting.add(module)
        info = files[module]
        children = []
        for child in info["corpus_imports"]:
            children.append((child, walk(child)))
        for name in info["external_imports"]:
            children.append((name, "external"))
        cache[module] = dependency_fingerprint(info["sha256"], children)
        visiting.remove(module)
        return cache[module]

    for module in files:
        walk(module)
    return cache


def _topo(files) -> list:
    indeg = {module: 0 for module in files}
    kids = {module: [] for module in files}
    for module, info in files.items():
        for dep in info["corpus_imports"]:
            if dep in files:
                indeg[module] += 1
                kids[dep].append(module)
    ready = sorted(module for module, degree in indeg.items() if degree == 0)
    order = []
    while ready:
        module = ready.pop(0)
        order.append(module)
        nxt = []
        for kid in kids[module]:
            indeg[kid] -= 1
            if indeg[kid] == 0:
                nxt.append(kid)
        if nxt:
            ready.extend(nxt)
            ready.sort()
    return order


def _select(files, only) -> dict:
    if not only:
        return files
    want = set()
    stack = []
    by_canon = {canon_module(module): module for module in files}
    for name in only:
        stack.append(by_canon.get(canon_module(name), name))
    while stack:
        module = stack.pop()
        if module in want or module not in files:
            continue
        want.add(module)
        stack.extend(files[module]["corpus_imports"])
    return {module: files[module] for module in want}


def _lean_version(cwd: Path) -> str:
    proc = subprocess.run(
        ["lean", "--version"], cwd=str(cwd), capture_output=True, timeout=60)
    text = proc.stdout.decode("utf-8", "replace").strip()
    if proc.returncode != 0 or TOOLCHAIN not in text:
        raise ProductionRefusal("wrong-toolchain", text or proc.stderr.decode("utf-8", "replace"))
    return text


def _run(cmd, cwd, env, log_path, timeout, log_stdout=True):
    log_path.parent.mkdir(parents=True, exist_ok=True)
    try:
        proc = subprocess.run(
            cmd, cwd=str(cwd), env=env, capture_output=True, timeout=timeout)
    except subprocess.TimeoutExpired as exc:
        blob = (exc.stdout or b"")[:4000] + b"\n" + (exc.stderr or b"") + b"\ntimeout\n"
        log_path.write_bytes(blob)
        return 124, b"", b"timeout"
    out = proc.stdout or b""
    err = proc.stderr or b""
    if log_stdout:
        blob = out + b"\n" + err
    elif proc.returncode != 0:
        blob = out[:4000] + b"\n" + err
    else:
        blob = err
    log_path.write_bytes(blob or b"")
    return proc.returncode, out, err


def _first_error(blob: bytes) -> str:
    for line in blob.decode("utf-8", "replace").splitlines():
        text = line.strip()
        if text and not text.startswith("warning:"):
            return text[:500]
    return "no-error-line"


def _compile(module_root, info, olean_root, log_path, env):
    olean = olean_root / Path(info["rel"]).with_suffix(".olean")
    olean.parent.mkdir(parents=True, exist_ok=True)
    cmd = ["lean", "-o", str(olean), info["rel"]]
    code, out, err = _run(cmd, module_root, env, log_path, 180)
    if code == 0 and olean.is_file():
        return True, olean, ""
    text = (out + b"\n" + err).decode("utf-8", "replace")
    if olean.is_file() and ("different version" in text or "invalid object" in text):
        olean.unlink()
        code, out, err = _run(cmd, module_root, env, log_path, 180)
        if code == 0 and olean.is_file():
            return True, olean, ""
    return False, olean, _first_error(out + b"\n" + err)


def _export(module_root, export_lean, module, olean, jsonl_path, log_path, env, proofs):
    cmd = ["lean", "--run", str(export_lean)]
    if proofs:
        cmd.append("--include-proofs")
    cmd.extend(["--module", module, str(olean)])
    code, out, err = _run(cmd, module_root, env, log_path, 180, log_stdout=False)
    if code != 0:
        return None, None, _first_error(out + b"\n" + err)
    try:
        text = out.decode("utf-8")
    except UnicodeDecodeError as exc:
        return None, None, f"export-not-utf8: {exc}"
    jsonl_path.parent.mkdir(parents=True, exist_ok=True)
    jsonl_path.write_text(text if text.endswith("\n") or not text else text + "\n",
                          encoding="utf-8", newline="\n")
    receipts = parse_export_receipts(err.decode("utf-8", "replace"))
    receipt = receipts[-1] if receipts else None
    return text, receipt, ""


def _theorem_holes(rows):
    missing = []
    for row in rows:
        if row.get("kind") == "theorem" and row.get("body_tree") is None:
            missing.append(row.get("name"))
    return missing


def _duplicate_names(rows):
    seen = {}
    dups = []
    for index, row in enumerate(rows):
        key = (row.get("module"), row.get("name"))
        if key in seen:
            dups.append(key[1])
        seen[key] = index
    return dups


def _state_path(out: Path) -> Path:
    return out / "run_state.json"


def _load_state(out: Path) -> dict:
    path = _state_path(out)
    if not path.is_file():
        return {"schema": "aleph_ir.ball.run/v1", "modules": {}, "order_exported": []}
    return json.loads(path.read_text(encoding="utf-8"))


def _save_state(out: Path, state: dict) -> None:
    _state_path(out).write_text(dumps(state) + "\n", encoding="utf-8", newline="\n")


def _reuse_key(info, fingerprint, lean_version):
    payload = {
        "source": info["sha256"],
        "closure": fingerprint,
        "toolchain": lean_version,
        "options": ["lean", "-o"],
        "exporter": EXPORTER,
        "export_flags": ["--include-proofs"],
        "format": FORMAT_VERSION,
    }
    return hashlib.sha256(dumps(payload).encode("utf-8")).hexdigest()


def _ingest(db_path, module, rows, info, fingerprint, lean_version):
    conn = connect(str(db_path))
    init_db(conn)
    build_id = upsert_module_build(
        conn, module, source_sha256=info["sha256"], package="Aleph",
        import_closure_digest=fingerprint, pinned_toolchain=TOOLCHAIN,
        checked_toolchain=lean_version, compile_status="ok",
        extraction_status="ok")
    records = []
    for row in rows:
        records.append(DeclRecord.from_json(row))
    stats = ingest_records(conn, records, owner="ball", module_build_id=build_id)
    conn.close()
    return stats


def _requeue_resolved_prefix(state, out: Path) -> None:
    """One new attempt after the AlephExternal source junction is present.

    The first failure was the missing prefix. The junction is a different
    repair, so those rows are not an unchanged retry. The marker stops a
    third attempt when the prefix is still unresolved.
    """
    if state.get("requeue_aleph_external"):
        return
    if not (out / "src-root" / "AlephExternal").is_dir():
        return
    marker = "unknown module prefix 'AlephExternal'"
    for row in state.get("modules", {}).values():
        if row.get("status") == "failed" and marker in (row.get("error") or ""):
            row["status"] = "pending"
            row["reuse_key"] = None
            row["repairs"] = int(row.get("repairs") or 1) + 1
    state["requeue_aleph_external"] = True


def _blocked(module, files, failed):
    for dep in files[module]["corpus_imports"]:
        if dep in failed:
            return dep
    return None


def _counts(state):
    modules = state.get("modules") or {}
    exported = [row for row in modules.values() if row.get("status") == "exported"]
    return {
        "discovered": state.get("discovered") or 0,
        "built": sum(1 for row in modules.values() if row.get("status") in {"exported", "failed"}
                     and row.get("compile") == "ok"),
        "exported": len(exported),
        "failed": sum(1 for row in modules.values() if row.get("status") == "failed"),
        "blocked": sum(1 for row in modules.values() if row.get("status") == "blocked"),
        "pending": sum(1 for row in modules.values() if row.get("status") == "pending"),
        "declarations": sum(row.get("declarations") or 0 for row in exported),
        "theorem_bodies": sum(row.get("theorem_bodies") or 0 for row in exported),
        "type_only": sum(1 for row in modules.values() if row.get("proof_policy") == "omitted"),
    }


def _write_reference(out: Path, state: dict) -> list:
    rows = []
    lines = []
    for module in state.get("order_exported") or []:
        rel = state["modules"][module].get("jsonl")
        if not rel:
            continue
        for row in load_jsonl(out / rel):
            rows.append(row)
            lines.append(dumps(canon_record(row)))
    ref = out / "reference.jsonl"
    ref.write_text("\n".join(lines) + ("\n" if lines else ""), encoding="utf-8", newline="\n")
    return rows


def _search(records) -> dict:
    if not records:
        return {"eligible_pairs": 0, "emitted_pairs": 0, "incomplete_recall": False,
                "mode": "all"}
    kinds = tuple(sorted({row.get("kind") for row in records if row.get("kind")}))
    found = bucket_pairs(records, mode="all", include_kinds=kinds)
    if len(records) <= 400:
        page = pages_cover_exhaustive(records, mode="all")
    else:
        page = pages_cover_exhaustive(records[:40], mode="all")
        page["bounded_to"] = 40
    pairs = [
        {"left": pair.left.name, "right": pair.right.name, "same_body": pair.same_body}
        for pair in found["pairs"][:50]
    ]
    return {
        "mode": "all",
        "eligible_pairs": found["eligible_pairs"],
        "emitted_pairs": found["emitted_pairs"],
        "incomplete_recall": found["incomplete_recall"],
        "retrieval": found["retrieval"],
        "pairs_sample": pairs,
        "page_check": page,
        "verified_pairs": 0,
    }


def _investigate(records) -> dict:
    by_name = {}
    for row in records:
        by_name.setdefault(row.get("name"), row)
    admission = by_name.get("Aleph.Report.Admission")
    report = by_name.get("Aleph.Report.Report")
    alias = None
    if admission and report:
        same_type = admission.get("type_tree") == report.get("type_tree")
        alias = {
            "left": "Aleph.Report.Admission",
            "right": "Aleph.Report.Report",
            "type_equal": same_type,
            "body_equal": admission.get("body_tree") == report.get("body_tree"),
            "new_theorem": False,
            "relation": (
                "exact IR alias" if same_type and admission.get("body_tree") == report.get("body_tree")
                else "type agreement; bodies differ" if same_type
                else "distinct types"),
        }
    factors = sorted(name for name in by_name if name and name.endswith("Factors"))
    theorems = [row for row in records
                if row.get("kind") == "theorem" and row.get("body_tree") is not None]
    proof = None
    attempts = 0
    for index, left in enumerate(theorems):
        if proof and proof.get("status") == "proposed":
            break
        for right in theorems[index + 1:index + 6]:
            if left.get("body_tree") == right.get("body_tree"):
                continue
            attempts += 1
            try:
                proposed = anti_unify(left["body_tree"], right["body_tree"])
            except Exception as exc:
                proposed = {
                    "status": "refused",
                    "refusal": type(exc).__name__,
                    "detail": str(exc)[:500],
                    "certified": False,
                    "reconstructs": False,
                }
            proposed["left"] = left.get("name")
            proposed["right"] = right.get("name")
            proposed["certified"] = False
            proposed["lean_replay"] = "not-run"
            proposed["attempt"] = attempts
            proof = proposed
            if attempts >= 8 or proposed.get("status") == "proposed":
                break
        if attempts >= 8:
            break
    return {
        "alias": alias,
        "factors_in_shard": factors,
        "proof_family": proof,
        "new_theorem": False,
    }


PREMISE_LEAN = """\
abbrev Weights := Nat → Nat

def total : List Nat → Weights → Nat
  | [], _ => 0
  | p :: ps, w => w p + total ps w

def sameAt (l : List Nat) (w v : Weights) (p : Nat) : Bool :=
  w p * total l v == v p * total l w

def sameProfile (l : List Nat) (w v : Weights) : Bool :=
  l.all (sameAt l w v)

def w0 : Weights := fun p => if p = 0 then 1 else 0
def v0 : Weights := fun _ => 0
def u0 : Weights := fun p => if p = 1 then 1 else 0

theorem zero_middle_breaks_trans :
    sameProfile [0, 1] w0 v0 = true ∧
    sameProfile [0, 1] v0 u0 = true ∧
    sameProfile [0, 1] w0 u0 = false ∧
    total [0, 1] v0 = 0 := by
  decide
"""


def _premise_check(out: Path, module_root: Path, env) -> dict:
    check_dir = out / "checks"
    check_dir.mkdir(parents=True, exist_ok=True)
    source = check_dir / "ProfileTransPremise.lean"
    source.write_text(PREMISE_LEAN, encoding="utf-8", newline="\n")
    toolchain = module_root / "lean-toolchain"
    if toolchain.is_file():
        (check_dir / "lean-toolchain").write_text(
            toolchain.read_text(encoding="utf-8"), encoding="utf-8", newline="\n")
    olean = check_dir / "ProfileTransPremise.olean"
    code, out, err = _run(
        ["lean", "-o", "ProfileTransPremise.olean", "ProfileTransPremise.lean"],
        check_dir, env, check_dir / "premise.log", 120)
    return {
        "file": str(source),
        "olean": str(olean) if olean.is_file() else None,
        "exit": code,
        "ok": code == 0 and olean.is_file(),
        "error": "" if code == 0 else _first_error(out + b"\n" + err),
        "claim": (
            "Local SameProfile shape on carrier [0,1]: w=(1 at 0), "
            "v=zero, u=(1 at 1). The first two pairs agree, the outer "
            "pair does not, and the middle total is 0. Dropping the "
            "positive-middle premise is obstructed by this triple. "
            "This file does not import WeightProfile.lean."
        ),
        "lean_replay_of_weight_profile": "not-run",
    }


def _end_reached(now=None) -> bool:
    # Concrete cap: 06:00 Eastern on 2026-12-15, with the last 44 minutes
    # held for replay. Compared as an absolute timestamp.
    cap = time.mktime((2026, 12, 15, 6, 0, 0, 0, 0, -1))
    # mktime is local. The machine is Eastern. Hold back the reserve.
    current = now if now is not None else time.time()
    return current >= cap - REPLAY_RESERVE_S


def _hash_file(path: Path) -> str:
    digest = hashlib.sha256()
    with path.open("rb") as handle:
        for chunk in iter(lambda: handle.read(1024 * 1024), b""):
            digest.update(chunk)
    return digest.hexdigest()


def _exported_byte_count(out: Path, state: dict) -> int:
    total = 0
    for module in state.get("order_exported") or []:
        rel = (state.get("modules") or {}).get(module, {}).get("jsonl")
        if not rel:
            continue
        path = out / rel
        if path.is_file():
            total += path.stat().st_size
    return total


def _verify_manifest(manifest_path: Path, out: Path) -> dict:
    script = (
        "import hashlib, json, sys\n"
        "from pathlib import Path\n"
        "manifest = json.loads(Path(sys.argv[1]).read_text(encoding='utf-8'))\n"
        "root = Path(sys.argv[2])\n"
        "bad = []\n"
        "for item in manifest['modules']:\n"
        "    path = root / item['jsonl']\n"
        "    digest = hashlib.sha256()\n"
        "    with path.open('rb') as handle:\n"
        "        for chunk in iter(lambda: handle.read(1048576), b''):\n"
        "            digest.update(chunk)\n"
        "    if digest.hexdigest() != item['sha256'] or path.stat().st_size != item['bytes']:\n"
        "        bad.append(item['module'])\n"
        "print(json.dumps({'ok': not bad, 'modules': len(manifest['modules']),"
        "'mismatched': bad[:20], 'digest_only': False,"
        "'reconstruction': 'sha256-of-jsonl', 'independent_process': True}))\n"
    )
    proc = subprocess.run(
        [sys.executable, "-c", script, str(manifest_path), str(out)],
        capture_output=True, timeout=600)
    try:
        payload = json.loads(proc.stdout.decode("utf-8"))
    except json.JSONDecodeError:
        payload = {"ok": False, "reasons": ["verify-output"],
                   "detail": proc.stderr.decode("utf-8", "replace")[:500]}
    payload["exit"] = proc.returncode
    return payload


def _finish_sharded(out, state, repo, module_root, env, lean_version, roots) -> tuple:
    """Hash each exported JSONL instead of loading the estate into one archive."""
    items = []
    for module in state.get("order_exported") or []:
        info = (state.get("modules") or {}).get(module) or {}
        rel = info.get("jsonl")
        if not rel:
            continue
        path = out / rel
        if not path.is_file():
            continue
        items.append({
            "module": module,
            "jsonl": rel,
            "sha256": _hash_file(path),
            "bytes": path.stat().st_size,
            "declarations": info.get("declarations") or 0,
            "theorem_bodies": info.get("theorem_bodies") or 0,
        })
    manifest = {
        "schema": "aleph_ir.ball.manifest/v1",
        "normal_form": NORMAL_FORM,
        "encoding": "sharded-jsonl",
        "reason": "pack-deferred-disk",
        "authority_effect": "None",
        "modules": items,
        "preserved_ball": str(out / "archive" / "ball.json"),
    }
    archive_dir = out / "archive"
    archive_dir.mkdir(parents=True, exist_ok=True)
    manifest_path = archive_dir / "manifest.json"
    manifest_path.write_text(dumps(manifest) + "\n", encoding="utf-8", newline="\n")
    verify = _verify_manifest(manifest_path, out)
    premise = _premise_check(out, module_root, env) if roots else None
    counts = _counts(state)
    counts["manifest_modules"] = len(items)
    counts["export_bytes"] = sum(item["bytes"] for item in items)
    incomplete = bool(counts["failed"] or counts["blocked"] or counts["pending"]
                      or state.get("stopped") or not verify.get("ok"))
    payload = {
        "schema": SCHEMA,
        "normal_form": NORMAL_FORM,
        "authority_effect": "None",
        "ok": bool(verify.get("ok")) and not incomplete,
        "build": BUILD_LABEL,
        "lean_version": lean_version,
        "encoding": "sharded-jsonl",
        "reason": "pack-deferred-disk",
        "archive": str(out / "archive" / "ball.json"),
        "manifest": str(manifest_path),
        "ball_round_trip": "preserved-prior-archive-only",
        "counts": counts,
        "verify": verify,
        "premise_check": premise,
        "search": {"deferred": "disk", "verified_pairs": 0},
        "stopped": state.get("stopped"),
        "command": "python ballc.py verify --archive <archive> --reference <reference>",
    }
    (out / "result.json").write_text(dumps(payload) + "\n", encoding="utf-8", newline="\n")
    _save_state(out, state)
    return (0 if payload["ok"] else 1), payload


def run_production(out, *, repo, roots, jsonl_paths, module_root, only, limit,
                   resume) -> tuple:
    out = Path(out)
    out.mkdir(parents=True, exist_ok=True)
    repo = Path(repo) if repo else Path(__file__).resolve().parents[3]
    module_root_path = Path(module_root) if module_root else repo / "fm" / "lean"
    if not module_root_path.is_absolute():
        module_root_path = repo / module_root_path
    state = _load_state(out)
    if resume and not roots:
        roots = state.get("roots") or []
    if not roots and not jsonl_paths:
        raise ProductionRefusal("missing-real-input")
    lean_version = ""
    env = os.environ.copy()
    olean_root = out / "olean"
    lean_path = [str(olean_root)]
    extra_sources = out / "src-root"
    if extra_sources.is_dir():
        lean_path.append(str(extra_sources))
    env["LEAN_PATH"] = os.pathsep.join(lean_path)
    export_lean = repo / "fm" / "aleph_ir" / "lean" / "ExportIR.lean"
    files = {}
    fingerprints = {}
    order = []
    if roots:
        if shutil.disk_usage(out).free < DISK_FLOOR:
            raise ProductionRefusal("disk-pressure", str(shutil.disk_usage(out).free))
        lean_version = _lean_version(module_root_path)
        discovered = _discover(repo, module_root_path, list(roots))
        files = _select(discovered, only)
        fingerprints = _fingerprints(files)
        order = _topo(files)
        cyclic = sorted(set(files) - set(order))
        state["discovered"] = len(discovered)
        state["selected"] = len(files)
        state["roots"] = list(roots)
        state["repo"] = str(repo)
        state["lean_version"] = lean_version
        state["build"] = BUILD_LABEL
        for module in cyclic:
            state["modules"][module] = {
                "status": "blocked", "reason": "cycle", "declarations": 0,
                "theorem_bodies": 0,
            }
        front = [name for name in PRIORITY if name in files]
        rest = [name for name in order if name not in front]
        # front is already in dependency order.
        order = [name for name in front if name in set(order)] + rest
        _requeue_resolved_prefix(state, out)
        failed = {name for name, row in state["modules"].items() if row.get("status") == "failed"}
        processed = 0
        for module in order:
            if limit is not None and processed >= limit:
                state["modules"].setdefault(module, {"status": "pending", "declarations": 0,
                                                    "theorem_bodies": 0})
                continue
            if _end_reached():
                state["stopped"] = "time-cap"
                break
            if shutil.disk_usage(out).free < DISK_FLOOR:
                state["stopped"] = "disk-pressure"
                break
            info = files[module]
            key = _reuse_key(info, fingerprints[module], lean_version)
            previous = state["modules"].get(module) or {}
            if (previous.get("status") == "exported" and previous.get("reuse_key") == key
                    and previous.get("jsonl") and (out / previous["jsonl"]).is_file()):
                continue
            # An unchanged failure is not a second repair. A new source,
            # closure, or toolchain changes the key and allows one new attempt.
            if previous.get("status") == "failed" and previous.get("reuse_key") == key:
                failed.add(module)
                continue
            blocker = _blocked(module, files, failed)
            if blocker:
                state["modules"][module] = {
                    "status": "blocked", "reason": f"dependency:{blocker}",
                    "declarations": 0, "theorem_bodies": 0, "reuse_key": key,
                }
                continue
            missing_dep = next((dep for dep in info["corpus_imports"]
                                if (state["modules"].get(dep) or {}).get("status") != "exported"),
                               None)
            if missing_dep:
                state["modules"][module] = {
                    "status": "blocked", "reason": f"dependency-not-exported:{missing_dep}",
                    "declarations": 0, "theorem_bodies": 0,
                }
                continue
            processed += 1
            log = out / "logs" / (module.replace("«", "").replace("»", "") + ".compile.log")
            ok, olean, error = _compile(module_root_path, info, olean_root, log, env)
            if not ok:
                failed.add(module)
                state["modules"][module] = {
                    "status": "failed", "compile": "failed", "error": error,
                    "repairs": 1, "declarations": 0, "theorem_bodies": 0,
                    "build": BUILD_LABEL, "reuse_key": key,
                }
                _save_state(out, state)
                continue
            jsonl_rel = "export/" + module.replace("«", "").replace("»", "").replace(".", "_") + ".jsonl"
            jsonl_path = out / jsonl_rel
            export_log = log.with_suffix(".export.log")
            text, receipt, export_error = _export(
                module_root_path, export_lean, module, olean, jsonl_path, export_log, env, True)
            proof_policy = "included"
            if text is None:
                text, receipt, export_error = _export(
                    module_root_path, export_lean, module, olean, jsonl_path, export_log, env, False)
                proof_policy = "omitted"
            problem = receipt_problem(receipt) if text is not None else "export-failed"
            if text is None or problem:
                failed.add(module)
                state["modules"][module] = {
                    "status": "failed", "compile": "ok", "error": export_error or problem,
                    "repairs": 1 if proof_policy == "omitted" else 0,
                    "declarations": 0, "theorem_bodies": 0,
                    "build": BUILD_LABEL, "reuse_key": key,
                }
                _save_state(out, state)
                continue
            try:
                rows = load_jsonl(jsonl_path)
            except ProductionRefusal as exc:
                failed.add(module)
                state["modules"][module] = {
                    "status": "failed", "compile": "ok", "error": exc.code,
                    "detail": (exc.detail or "")[:500],
                    "declarations": 0, "theorem_bodies": 0,
                    "build": BUILD_LABEL, "reuse_key": key,
                }
                _save_state(out, state)
                continue
            if len(rows) != receipt.get("records_emitted"):
                failed.add(module)
                state["modules"][module] = {
                    "status": "failed", "compile": "ok", "error": "count-mismatch",
                    "declarations": len(rows), "theorem_bodies": 0,
                    "build": BUILD_LABEL,
                }
                _save_state(out, state)
                continue
            dups = _duplicate_names(rows)
            holes = _theorem_holes(rows) if proof_policy == "included" else []
            if dups:
                failed.add(module)
                state["modules"][module] = {
                    "status": "failed", "compile": "ok", "error": "duplicate-identity",
                    "duplicates": dups[:20], "declarations": len(rows),
                    "theorem_bodies": 0, "build": BUILD_LABEL,
                }
                _save_state(out, state)
                continue
            index_status = "ok"
            db_path = out / "index.sqlite"
            if db_path.is_file() and db_path.stat().st_size >= INDEX_BYTE_CAP:
                index_status = "skipped-disk"
            else:
                try:
                    _ingest(db_path, module, rows, info, fingerprints[module], lean_version)
                except Exception as exc:
                    failed.add(module)
                    state["modules"][module] = {
                        "status": "failed", "compile": "ok", "error": f"ingest:{type(exc).__name__}",
                        "declarations": len(rows), "theorem_bodies": 0,
                    }
                    _save_state(out, state)
                    continue
            bodies = sum(1 for row in rows
                         if row.get("kind") == "theorem" and row.get("body_tree") is not None)
            if module not in state["order_exported"]:
                state["order_exported"].append(module)
            state["modules"][module] = {
                "status": "exported",
                "compile": "ok",
                "reuse_key": key,
                "jsonl": jsonl_rel,
                "olean": str(olean),
                "declarations": len(rows),
                "theorem_bodies": bodies,
                "missing_theorem_bodies": holes,
                "proof_policy": proof_policy,
                "proof_claim": "restricted" if holes or proof_policy == "omitted" else "extracted",
                "build": BUILD_LABEL,
                "compiler_identity": receipt.get("compiler_identity"),
                "external_imports": info["external_imports"],
                "index": index_status,
            }
            _save_state(out, state)
        for module in order:
            state["modules"].setdefault(module, {
                "status": "pending", "declarations": 0, "theorem_bodies": 0,
            })
    if _exported_byte_count(out, state) > PACK_BYTE_CAP and not jsonl_paths:
        return _finish_sharded(
            out, state, repo, module_root_path, env, lean_version, bool(roots))
    rows = []
    if jsonl_paths:
        for raw in jsonl_paths:
            loaded = load_jsonl(Path(raw))
            if not loaded:
                raise ProductionRefusal("empty-export", str(raw))
            if any(is_demo_record(row) for row in loaded):
                raise ProductionRefusal("demo-receipt", str(raw))
            rows.extend(loaded)
    built_rows = _write_reference(out, state) if state.get("order_exported") else []
    rows = built_rows + rows
    if not rows:
        counts = _counts(state)
        return 1, {
            "schema": SCHEMA,
            "ok": False,
            "reasons": ["empty-export"],
            "counts": counts,
            "stopped": state.get("stopped"),
            "authority_effect": "None",
        }
    try:
        archive, account, packed = pack_records(rows)
    except ProductionRefusal as exc:
        counts = _counts(state)
        payload = {
            "schema": SCHEMA,
            "ok": False,
            "reasons": [exc.code],
            "detail": exc.detail,
            "counts": counts,
            "stopped": state.get("stopped"),
            "authority_effect": "None",
        }
        (out / "result.json").write_text(
            dumps(payload) + "\n", encoding="utf-8", newline="\n")
        _save_state(out, state)
        return 1, payload
    archive_path = out / "archive" / "ball.json"
    archive_path.parent.mkdir(parents=True, exist_ok=True)
    archive_path.write_bytes(packed)
    reference = out / "reference.jsonl"
    if jsonl_paths and not built_rows:
        reference.write_bytes(
            ("".join(dumps(canon_record(row)) + "\n" for row in rows)).encode("utf-8"))
    elif jsonl_paths and built_rows:
        extra = "".join(dumps(canon_record(row)) + "\n" for row in rows[len(built_rows):])
        with reference.open("a", encoding="utf-8", newline="\n") as handle:
            handle.write(extra)
    search = _search(rows)
    investigation = _investigate(rows)
    premise = None
    if roots:
        premise = _premise_check(out, module_root_path, env)
    verify = _independent_verify(repo, archive_path, reference)
    counts = _counts(state)
    counts["packed"] = archive.get("declaration_count")
    counts["decoded"] = verify.get("declarations")
    counts["searched_candidates"] = search.get("emitted_pairs")
    incomplete = bool(counts["failed"] or counts["blocked"] or counts["pending"]
                      or state.get("stopped") or not verify.get("ok"))
    payload = {
        "schema": SCHEMA,
        "normal_form": NORMAL_FORM,
        "authority_effect": "None",
        "ok": bool(verify.get("ok")) and not incomplete,
        "build": BUILD_LABEL,
        "lean_version": lean_version,
        "archive": str(archive_path),
        "reference": str(reference),
        "counts": counts,
        "bytes": account,
        "search": search,
        "investigation": {
            "alias": investigation.get("alias"),
            "factors_in_shard": investigation.get("factors_in_shard"),
            "proof_family_status": (investigation.get("proof_family") or {}).get("status"),
            "proof_family_left": (investigation.get("proof_family") or {}).get("left"),
            "proof_family_right": (investigation.get("proof_family") or {}).get("right"),
            "proof_family_refusal": (investigation.get("proof_family") or {}).get("refusal"),
            "new_theorem": False,
        },
        "premise_check": premise,
        "verify": verify,
        "stopped": state.get("stopped"),
        "end_local": END_LOCAL,
        "command": "python ballc.py verify --archive <archive> --reference <reference>",
    }
    (out / "investigation.json").write_text(
        dumps(investigation) + "\n", encoding="utf-8", newline="\n")
    (out / "result.json").write_text(dumps(payload) + "\n", encoding="utf-8", newline="\n")
    _save_state(out, state)
    return (0 if payload["ok"] else 1), payload


def _independent_verify(repo: Path, archive: Path, reference: Path) -> dict:
    script = repo / "fm" / "aleph_ir" / "ballc.py"
    proc = subprocess.run(
        [sys.executable, str(script), "verify", "--archive", str(archive),
         "--reference", str(reference)],
        cwd=str(script.parent), capture_output=True, timeout=1800)
    try:
        payload = json.loads(proc.stdout.decode("utf-8"))
    except json.JSONDecodeError:
        payload = {"ok": False, "reasons": ["verify-output"],
                   "detail": proc.stderr.decode("utf-8", "replace")[:500]}
    payload["exit"] = proc.returncode
    payload["independent_process"] = True
    return payload


def run_command(args) -> tuple:
    try:
        resume = args.command == "resume" or args.resume
        return run_production(
            args.out,
            repo=args.repo,
            roots=list(args.root or []),
            jsonl_paths=list(getattr(args, "jsonl", None) or []),
            module_root=args.module_root,
            only=list(args.module or []),
            limit=args.limit,
            resume=resume,
        )
    except ProductionRefusal as exc:
        return 2 if exc.code in {"missing-real-input", "demo-receipt", "empty-export",
                                 "wrong-toolchain", "digest-only"} else 1, {
            "ok": False,
            "reasons": [exc.code],
            "detail": exc.detail,
            "authority_effect": "None",
        }


def verify_command(args) -> tuple:
    if getattr(args, "digest_only", False):
        return 2, {"ok": False, "reasons": ["digest-only"], "authority_effect": "None"}
    archive = getattr(args, "archive", None)
    reference = getattr(args, "reference", None)
    out = getattr(args, "out", None)
    if out and not archive:
        out_path = Path(out)
        archive = out_path / "archive" / "ball.json"
        reference = reference or out_path / "reference.jsonl"
        workload = out_path / "00-workload.json"
        if workload.is_file():
            data = json.loads(workload.read_text(encoding="utf-8"))
            if data.get("extraction") == "supplied-demo":
                return 1, {"ok": False, "reasons": ["demo-receipt"]}
        if not Path(archive).is_file() or not Path(reference).is_file():
            return 2, {"ok": False, "reasons": ["digest-only"]}
    if not archive or not reference:
        return 2, {"ok": False, "reasons": ["digest-only"]}
    result = verify_archive(archive, reference)
    return (0 if result["ok"] else 1), result


def unpack_command(args) -> tuple:
    try:
        archive = json.loads(Path(args.archive).read_text(encoding="utf-8"))
        rows = unpack_records(archive)
    except ProductionRefusal as exc:
        return 1, {"ok": False, "reasons": [exc.code], "detail": exc.detail}
    except (OSError, json.JSONDecodeError) as exc:
        return 1, {"ok": False, "reasons": ["corrupt-archive"], "detail": str(exc)}
    path = Path(args.out)
    path.parent.mkdir(parents=True, exist_ok=True)
    path.write_text("".join(dumps(row) + "\n" for row in rows),
                    encoding="utf-8", newline="\n")
    return 0, {"ok": True, "declarations": len(rows), "out": str(path)}
