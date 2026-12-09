"""Prepare dag/derivations/ for category-theoretic PostgreSQL storage and load via COPY.

Scans `dag/derivations/` with deterministic UUIDv5 IDs, canonical codes,
category/type/naming classifications, bounded UTF-8 text sections, binary
coproduct metadata, DAG claims, and typed morphisms (`dag_morphism`,
`derivation_claim_morphism`, `object_relocation_morphism`).

Loads into local PostgreSQL (`codex_derivations` schema) using single-transaction
`COPY ... FROM STDIN` batches and verifies zero-NULL columns, idempotency,
and index plans (`GIN`, covering B-Tree, and `HNSW pgvector`).
"""

from __future__ import annotations

import argparse
import hashlib
import json
import os
import re
import sys
import time
import uuid
from collections import Counter
from pathlib import Path, PurePosixPath
from typing import Any

ROOT = Path(__file__).resolve().parents[5]
if str(ROOT) not in sys.path:
    sys.path.insert(0, str(ROOT))

from apps.codex_search.atlas.domain.services.markdown_parser import CARD_FIELDS, normalize_claim_token
from apps.codex_search.atlas.infrastructure.local_postgres import local_postgres_dsn


SCHEMA_SQL_PATH = ROOT / "apps/codex_search/atlas/codex_derivations_schema.sql"
DEFAULT_LAYOUT = ROOT / "dag/derivations_layout.json"
DEFAULT_DAG = ROOT / "dag/derivation_dag.json"
DEFAULT_RELOC = ROOT / "dag/derivations/lean_receipt_relocations.json"
DEFAULT_SUMMARY = ROOT / "dag/derivations_pg_catalog_summary.json"
DERIVATIONS_ROOT = ROOT / "dag/derivations"

SNAKE_PART_RE = re.compile(r"^[a-z0-9]+(?:_[a-z0-9]+)*$")
CLAIM_FILE_RE = re.compile(r"^(der|owe|img|tfq)_([0-9]+)_([a-z0-9_]+)$")
HEADING_RE = re.compile(r"^(#{1,4})\s+(.+?)\s*$")
CLAIM_HEADING_TOKEN_RE = re.compile(r"^(DER|OWE|IMG|TFQ)-([0-9]+)\b", re.IGNORECASE)
CARD_BOLD_RE = re.compile(r"^\s*(?:[-*]\s+)?\*\*([^*]+?)\*\*")
WITNESS_RE = re.compile(r"^(countermodel|obstructs):\s+(.+)$", re.IGNORECASE)

SPECIAL_FILES = frozenset({"README.md", "CLAIM_LEDGER.md", ".gitattributes", ".gitkeep"})
PY_PKG_FILES = frozenset({"__init__.py", "__main__.py"})
DECLARED_EXTS = frozenset({
    ".csv", ".ebnf", ".json", ".jsonl", ".lean", ".log", ".md", ".pdf",
    ".py", ".rs", ".sha256", ".sql", ".svg", ".toml", ".tsv", ".txt", ".yaml",
})
BINARY_EXTS = {
    ".png": ("binary_image", "image/png", "none"),
    ".pdf": ("document_pdf", "application/pdf", "none"),
    ".gz": ("archive_blob", "application/gzip", "gzip"),
    ".zip": ("archive_blob", "application/zip", "zip"),
    ".bin": ("archive_blob", "application/octet-stream", "none"),
    ".uf2": ("archive_blob", "application/octet-stream", "none"),
    ".cnf": ("archive_blob", "text/plain", "none"),
    ".drat": ("archive_blob", "application/octet-stream", "none"),
}
MAX_BODY_BYTES = 512 * 1024
MAX_SECTION_BYTES = 64 * 1024
SKIP_DIRS = frozenset({".git", "__pycache__", ".pytest_cache", ".mypy_cache"})


def _sha256_bytes(data: bytes) -> str:
    return hashlib.sha256(data).hexdigest()


def _truncate_utf8(text: str, max_bytes: int) -> tuple[str, bool]:
    clean = text.replace("\x00", "")
    raw = clean.encode("utf-8")
    if len(raw) <= max_bytes:
        return clean, False
    return raw[:max_bytes].decode("utf-8", errors="ignore"), True


def _normalize_slug(rel_path: str) -> str:
    parts = []
    for part in rel_path.split("/"):
        p = part.lower()
        if p.startswith("."):
            p = "dot_" + p[1:]
        p = re.sub(r"[^a-z0-9_.-]+", "_", p)
        if not p or not p[0].isalnum():
            p = "x_" + p
        parts.append(p)
    joined = "/".join(parts)
    if not joined or not joined[0].isalnum():
        joined = "x_" + joined
    return joined


def _category_for_rel(rel_path: str, categories: dict[str, str]) -> str:
    if "/" not in rel_path:
        return "root"
    top = rel_path.split("/", 1)[0]
    code = re.sub(r"[^a-z0-9_]+", "_", top.lower()).strip("_")
    return code if code in categories else "root"


def _canonical_code(category_code: str, rel_path: str) -> str:
    cat_tok = re.sub(r"[^A-Z0-9]+", "", category_code.upper())[:12] or "ROOT"
    stem = PurePosixPath(rel_path).stem.upper()
    slug_tok = re.sub(r"[^A-Z0-9]+", "-", stem).strip("-")[:20] or "ITEM"
    h8 = hashlib.sha256(rel_path.encode("utf-8")).hexdigest()[:8].upper()
    code = f"DRV-{cat_tok}-{slug_tok}-{h8}"
    return re.sub(r"-+", "-", code)


def _naming_status(rel_path: str) -> str:
    p = PurePosixPath(rel_path)
    parts = p.parts
    dirs = parts[:-1]
    if dirs and any(not SNAKE_PART_RE.fullmatch(d) for d in dirs):
        return "legacy_nonconforming"
    name = p.name
    if name in SPECIAL_FILES or name in PY_PKG_FILES:
        return "canonical_special"
    ext = p.suffix.lower()
    if ext not in DECLARED_EXTS:
        return "legacy_nonconforming"
    stem = p.stem
    if ext == ".md" and CLAIM_FILE_RE.fullmatch(stem):
        return "canonical_claim_md"
    if ext == ".md" and stem.startswith(("der_", "owe_", "img_", "tfq_")):
        return "legacy_nonconforming"
    if SNAKE_PART_RE.fullmatch(stem):
        return "canonical_snake_case"
    return "legacy_nonconforming"


def _classify_artifact(rel_path: str, raw: bytes) -> tuple[str, bool, str, str]:
    """Return (artifact_type_code, is_binary, mime_type, compression_kind)."""
    p = PurePosixPath(rel_path)
    ext = p.suffix.lower()
    name = p.name
    low_path = rel_path.lower()

    if ext in BINARY_EXTS:
        atype, mime, comp = BINARY_EXTS[ext]
        return atype, True, mime, comp

    try:
        raw.decode("utf-8")
    except UnicodeDecodeError:
        return "archive_blob", True, "application/octet-stream", "none"

    if name in {".gitattributes", ".gitkeep"}:
        return "control_file", False, "text/plain", "none"
    if name == "README.md":
        return "topic_readme", False, "text/markdown", "none"
    if name == "CLAIM_LEDGER.md":
        return "claim_ledger", False, "text/markdown", "none"
    if ext == ".md":
        if CLAIM_FILE_RE.fullmatch(p.stem):
            return "claim_prose", False, "text/markdown", "none"
        return "general_prose", False, "text/markdown", "none"
    if ext == ".json":
        if "lean_receipt" in low_path:
            return "lean_receipt", False, "application/json", "none"
        if "gated_execution_receipt" in low_path or "rust_verification" in low_path:
            return "rust_receipt", False, "application/json", "none"
        if any(tok in name.lower() for tok in ("audit", "review", "census", "assessment", "critique")):
            return "audit_record", False, "application/json", "none"
        return "structured_data", False, "application/json", "none"
    if ext in {".jsonl", ".yaml"}:
        return "structured_data", False, "text/plain", "none"
    if ext in {".tsv", ".csv"}:
        return "table_data", False, "text/tab-separated-values", "none"
    if ext in {".py", ".rs", ".sql", ".mjs", ".lean"}:
        return "source_code", False, "text/plain", "none"
    if ext in {".toml", ".ini", ".lock", ".ebnf", ".html"}:
        return "config_manifest", False, "text/plain", "none"
    if ext == ".svg":
        return "figure_asset", False, "image/svg+xml", "none"
    if ext in {".log", ".out", ".patch", ".sha256", ".tex"}:
        return "log_trace", False, "text/plain", "none"
    return "plain_text", False, "text/plain", "none"


def _extract_markdown_sections(
    object_id: str,
    rel_path: str,
    text: str,
    claim_ids_set: set[str],
) -> tuple[str, list[dict[str, Any]], list[tuple[str, str, str]]]:
    """Return (title, section_rows, claim_morphism_tuples)."""
    lines = text.splitlines()
    title = ""
    raw_headings: list[tuple[int, str]] = []
    for idx, line in enumerate(lines, start=1):
        m = HEADING_RE.match(line)
        if m:
            heading_txt = m.group(2).strip()
            if not title:
                title = heading_txt
            raw_headings.append((idx, heading_txt))

    if not title:
        title = PurePosixPath(rel_path).name

    sections: list[dict[str, Any]] = []
    morphisms: set[tuple[str, str, str]] = set()

    if raw_headings:
        for ordinal, (start_ln, htxt) in enumerate(raw_headings):
            end_ln = (raw_headings[ordinal + 1][0] - 1) if (ordinal + 1 < len(raw_headings)) else len(lines)
            end_ln = max(start_ln, end_ln)
            block_lines = lines[start_ln - 1 : end_ln]
            block_txt, _ = _truncate_utf8("\n".join(block_lines), MAX_SECTION_BYTES)
            bold_fields = []
            has_countermodel = False
            has_obstructs = False
            for bl in block_lines[:40]:
                bm = CARD_BOLD_RE.match(bl)
                if bm:
                    bold_fields.append(bm.group(1).strip())
                wm = WITNESS_RE.match(bl.strip())
                if wm:
                    if wm.group(1).lower() == "countermodel":
                        has_countermodel = True
                    else:
                        has_obstructs = True
            if bold_fields[:5] == list(CARD_FIELDS):
                skind = "five_field_claim"
            elif has_obstructs:
                skind = "obstruction"
            elif has_countermodel:
                skind = "countermodel"
            else:
                skind = "heading_section"

            hm = CLAIM_HEADING_TOKEN_RE.match(htxt)
            if hm:
                cand_id = normalize_claim_token(hm.group(1), hm.group(2))
                if cand_id in claim_ids_set:
                    mkind = "ledger_mentions_claim" if rel_path.endswith("CLAIM_LEDGER.md") else "owns_claim"
                    morphisms.add((object_id, cand_id, mkind))

            sections.append(
                {
                    "section_id": str(uuid.uuid5(uuid.NAMESPACE_URL, f"omega_codex:sec:{object_id}:{ordinal}")),
                    "object_id": object_id,
                    "section_ordinal": ordinal,
                    "section_kind_code": skind,
                    "heading": _truncate_utf8(htxt, 512)[0],
                    "start_line": start_ln,
                    "end_line": end_ln,
                    "section_text": block_txt,
                    "text_sha256": hashlib.sha256(block_txt.encode("utf-8")).hexdigest(),
                }
            )
    else:
        body_slice, _ = _truncate_utf8(text, MAX_SECTION_BYTES)
        sections.append(
            {
                "section_id": str(uuid.uuid5(uuid.NAMESPACE_URL, f"omega_codex:sec:{object_id}:0")),
                "object_id": object_id,
                "section_ordinal": 0,
                "section_kind_code": "full_document",
                "heading": _truncate_utf8(title, 512)[0],
                "start_line": 1,
                "end_line": max(1, len(lines)),
                "section_text": body_slice,
                "text_sha256": hashlib.sha256(body_slice.encode("utf-8")).hexdigest(),
            }
        )

    return _truncate_utf8(title, 512)[0], sections, sorted(morphisms)


def _extract_non_md_summary(
    object_id: str,
    rel_path: str,
    artifact_type_code: str,
    text: str,
) -> tuple[str, dict[str, Any], list[dict[str, Any]]]:
    title = PurePosixPath(rel_path).name
    meta: dict[str, Any] = {"ext": PurePosixPath(rel_path).suffix.lower() or "(none)"}
    skind = "full_document"
    summary_text = ""

    if artifact_type_code in {"lean_receipt", "rust_receipt", "audit_record", "structured_data"} and rel_path.endswith(".json"):
        try:
            obj = json.loads(text)
            if isinstance(obj, dict):
                summary_keys = [
                    "schema", "schema_version", "module", "source", "check", "result",
                    "verified", "exit_code", "exit_status", "theorems_checked", "status",
                ]
                for sk in summary_keys:
                    if sk in obj and isinstance(obj[sk], (str, int, float, bool)):
                        meta[sk] = obj[sk]
                if artifact_type_code in {"lean_receipt", "rust_receipt"}:
                    skind = "json_receipt"
                    title = str(obj.get("module") or obj.get("check") or title)
                summary_text = json.dumps(meta, ensure_ascii=False, sort_keys=True)
        except Exception:
            pass

    if not summary_text:
        summary_text, _ = _truncate_utf8(text, 16384)
        if artifact_type_code == "table_data":
            skind = "ledger_entry"

    lines_cnt = max(1, len(text.splitlines()))
    sec = {
        "section_id": str(uuid.uuid5(uuid.NAMESPACE_URL, f"omega_codex:sec:{object_id}:0")),
        "object_id": object_id,
        "section_ordinal": 0,
        "section_kind_code": skind,
        "heading": _truncate_utf8(title, 512)[0],
        "start_line": 1,
        "end_line": lines_cnt,
        "section_text": summary_text,
        "text_sha256": hashlib.sha256(summary_text.encode("utf-8")).hexdigest(),
    }
    return _truncate_utf8(title, 512)[0], meta, [sec]


def collect_catalog_data(
    *,
    repo_root: Path = ROOT,
    derivations_dir: Path = DERIVATIONS_ROOT,
    layout_path: Path = DEFAULT_LAYOUT,
    dag_path: Path = DEFAULT_DAG,
    reloc_path: Path = DEFAULT_RELOC,
    revision: str | None = None,
) -> dict[str, Any]:
    """Scan dag/derivations/ and dag/derivation_dag.json into typed relational payloads."""
    if revision is None:
        import subprocess
        try:
            revision = (
                subprocess.check_output(["git", "-C", str(repo_root), "rev-parse", "HEAD"], text=True).strip()
            )
        except Exception:
            revision = "0" * 40
    if not re.fullmatch(r"[0-9a-f]{40}", revision):
        revision = "0" * 40

    layout = json.loads(layout_path.read_text(encoding="utf-8"))
    categories: list[tuple[str, str, str, int, str]] = [
        ("root", "root", "Derivations Root Ledgers and Maps", 0, "dag/derivations"),
    ]
    cat_codes: dict[str, str] = {"root": "root"}
    extra_order = 500
    for folder, info in sorted(layout.get("folders", {}).items()):
        cc = re.sub(r"[^a-z0-9_]+", "_", folder.lower()).strip("_")
        cat_codes[cc] = folder
        role = info.get("role", "support")
        title = info.get("title", folder)
        if role == "stage" and len(folder) >= 2 and folder[:2].isdigit():
            order = int(folder[:2]) * 10
        else:
            extra_order += 10
            order = extra_order
        categories.append((cc, role, title, order, f"dag/derivations/{folder}"))

    v1 = json.loads(dag_path.read_text(encoding="utf-8")) if dag_path.is_file() else {"nodes": [], "edges": []}
    claims_rows: list[tuple[str, str, str, str, str, str, str]] = []
    claim_ids_set: set[str] = set()
    for n in v1.get("nodes", []):
        cid = n["id"]
        claim_ids_set.add(cid)
        stmt = (n.get("statement") or "").replace("\x00", "")
        title = (n.get("title") or cid).replace("\x00", "")
        claims_rows.append(
            (
                cid,
                n.get("bucket", "OWED"),
                n.get("status_detail", "OPEN_PROOF_OBLIGATION"),
                n.get("layer", "UNPLACED") or "UNPLACED",
                title,
                stmt,
                hashlib.sha256(stmt.encode("utf-8")).hexdigest(),
            )
        )

    dag_morphism_rows: list[tuple[str, str, str, bool, str]] = []
    seen_dm: set[tuple[str, str, str]] = set()
    for e in v1.get("edges", []):
        s, t, k = e["from"], e["to"], e["kind"]
        if s == t or s not in claim_ids_set or t not in claim_ids_set:
            continue
        if (s, k, t) in seen_dm:
            continue
        seen_dm.add((s, k, t))
        note = (e.get("note") or "").replace("\x00", "")
        dag_morphism_rows.append((s, t, k, k != "motivates_bridge", note))

    objects_rows: list[tuple[Any, ...]] = []
    text_rows: list[tuple[Any, ...]] = []
    binary_rows: list[tuple[Any, ...]] = []
    section_rows: list[tuple[Any, ...]] = []
    claim_morphisms: set[tuple[str, str, str]] = set()
    rel_to_oid: dict[str, str] = {}

    type_hist = Counter()
    naming_hist = Counter()
    cat_hist = Counter()
    legacy_samples: list[dict[str, str]] = []

    rel_paths: list[str] = []
    for cur, dirnames, filenames in os.walk(derivations_dir):
        dirnames[:] = sorted(d for d in dirnames if d not in SKIP_DIRS)
        cur_p = Path(cur)
        for fn in sorted(filenames):
            fpath = cur_p / fn
            if fpath.is_symlink():
                continue
            rel = fpath.relative_to(derivations_dir).as_posix()
            rel_paths.append(rel)
    rel_paths.sort()

    for rel in rel_paths:
        fpath = derivations_dir / rel
        raw = fpath.read_bytes()
        sha = _sha256_bytes(raw)
        bsize = len(raw)
        oid = str(uuid.uuid5(uuid.NAMESPACE_URL, f"omega_codex:derivation:{rel}"))
        rel_to_oid[rel] = oid
        rel_to_oid[f"dag/derivations/{rel}"] = oid

        ccode_cat = _category_for_rel(rel, cat_codes)
        ccode = _canonical_code(ccode_cat, rel)
        slug = _normalize_slug(rel)
        ext = PurePosixPath(rel).suffix.lower() or "(none)"
        atype, is_bin, mime, comp = _classify_artifact(rel, raw)
        nstatus = _naming_status(rel)

        type_hist[atype] += 1
        naming_hist[nstatus] += 1
        cat_hist[ccode_cat] += 1
        if nstatus == "legacy_nonconforming" and len(legacy_samples) < 50:
            legacy_samples.append({"rel_path": rel, "category_code": ccode_cat, "artifact_type": atype})

        objects_rows.append(
            (oid, ccode, rel, slug, ext, ccode_cat, atype, nstatus, sha, bsize, revision)
        )

        # Filename claim binding
        cm = CLAIM_FILE_RE.fullmatch(PurePosixPath(rel).stem)
        if cm:
            tok = normalize_claim_token(cm.group(1), cm.group(2))
            if tok in claim_ids_set:
                claim_morphisms.add((oid, tok, "owns_claim"))

        if is_bin:
            binary_rows.append((oid, mime, comp))
            continue

        text = raw.decode("utf-8", errors="ignore")
        body_bounded, body_trunc = _truncate_utf8(text, MAX_BODY_BYTES)
        line_cnt = len(text.splitlines())

        if rel.endswith(".md"):
            title, secs, md_morphs = _extract_markdown_sections(oid, rel, text, claim_ids_set)
            claim_morphisms.update(md_morphs)
            meta = {"ext": ext, "section_count": len(secs), "category": ccode_cat}
        else:
            title, meta, secs = _extract_non_md_summary(oid, rel, atype, text)
            meta["category"] = ccode_cat

        text_rows.append((oid, title, line_cnt, body_bounded, body_trunc, json.dumps(meta, ensure_ascii=False)))
        for s in secs:
            section_rows.append(
                (
                    s["section_id"],
                    s["object_id"],
                    s["section_ordinal"],
                    s["section_kind_code"],
                    s["heading"],
                    s["start_line"],
                    s["end_line"],
                    s["section_text"],
                    s["text_sha256"],
                )
            )

    # Node artifact bindings into dag/derivations/
    for n in v1.get("nodes", []):
        cid = n["id"]
        arts = n.get("artifacts") or {}
        if not isinstance(arts, dict):
            continue
        for rk in ("receipt_json", "rust_receipt_json"):
            rp = arts.get(rk)
            if isinstance(rp, str) and rp in rel_to_oid:
                claim_morphisms.add((rel_to_oid[rp], cid, "receipt_for_claim"))
        for dr in arts.get("doc_refs") or []:
            if isinstance(dr, str):
                p = dr.split("#")[0]
                if p in rel_to_oid:
                    mkind = "ledger_mentions_claim" if p.endswith("CLAIM_LEDGER.md") else "cites_claim"
                    claim_morphisms.add((rel_to_oid[p], cid, mkind))

    # Relocation morphisms pointing into dag/derivations/
    reloc_rows: list[tuple[str, str]] = []
    if reloc_path.is_file():
        reloc_map = json.loads(reloc_path.read_text(encoding="utf-8"))
        for old_p, new_p in sorted(reloc_map.items()):
            if isinstance(old_p, str) and old_p and new_p in rel_to_oid:
                reloc_rows.append((old_p, rel_to_oid[new_p]))

    summary = {
        "revision": revision,
        "object_count": len(objects_rows),
        "text_body_count": len(text_rows),
        "binary_meta_count": len(binary_rows),
        "section_count": len(section_rows),
        "claim_count": len(claims_rows),
        "dag_morphism_count": len(dag_morphism_rows),
        "derivation_claim_morphism_count": len(claim_morphisms),
        "relocation_morphism_count": len(reloc_rows),
        "categories_count": len(categories),
        "artifact_type_counts": dict(sorted(type_hist.items())),
        "naming_status_counts": dict(sorted(naming_hist.items())),
        "top_categories_by_file_count": cat_hist.most_common(15),
        "sample_legacy_nonconforming": legacy_samples[:20],
    }

    return {
        "categories": categories,
        "claims": claims_rows,
        "dag_morphisms": dag_morphism_rows,
        "objects": objects_rows,
        "text_bodies": text_rows,
        "binary_meta": binary_rows,
        "sections": section_rows,
        "claim_morphisms": sorted(claim_morphisms),
        "relocations": reloc_rows,
        "summary": summary,
    }


def apply_schema_and_load(
    data: dict[str, Any],
    *,
    repo_root: Path = ROOT,
    apply_schema: bool = True,
    load_postgres: bool = True,
    verify_postgres: bool = True,
) -> dict[str, Any]:
    """Deploy `codex_derivations` schema, load via COPY, and run read/write/index verification."""
    import psycopg

    dsn = local_postgres_dsn(repo_root)
    report: dict[str, Any] = {}
    with psycopg.connect(dsn) as conn:
        if apply_schema:
            ddl = SCHEMA_SQL_PATH.read_text(encoding="utf-8")
            with conn.cursor() as cur:
                cur.execute(ddl)
            conn.commit()
            report["schema_applied"] = True

        if load_postgres:
            t0 = time.perf_counter()
            with conn.cursor() as cur:
                # 1. Categories
                cur.execute(
                    "CREATE TEMP TABLE stg_cat (LIKE codex_derivations.category_catalog) ON COMMIT DROP"
                )
                with cur.copy("COPY stg_cat FROM STDIN") as cp:
                    for row in data["categories"]:
                        cp.write_row(row)
                cur.execute(
                    """
                    INSERT INTO codex_derivations.category_catalog
                    SELECT * FROM stg_cat
                    ON CONFLICT (category_code) DO UPDATE SET
                        folder_role = EXCLUDED.folder_role,
                        display_title = EXCLUDED.display_title,
                        stage_order = EXCLUDED.stage_order,
                        source_folder = EXCLUDED.source_folder
                    """
                )

                # 2. Objects (staging excludes ingested_at DEFAULT)
                cur.execute(
                    """
                    CREATE TEMP TABLE stg_obj (
                        object_id UUID,
                        canonical_code TEXT,
                        rel_path TEXT,
                        normalized_slug TEXT,
                        file_extension TEXT,
                        category_code TEXT,
                        artifact_type_code TEXT,
                        naming_status_code TEXT,
                        content_sha256 CHAR(64),
                        byte_size BIGINT,
                        ingested_revision TEXT
                    ) ON COMMIT DROP
                    """
                )
                with cur.copy("COPY stg_obj FROM STDIN") as cp:
                    for row in data["objects"]:
                        cp.write_row(row)
                cur.execute(
                    """
                    INSERT INTO codex_derivations.derivation_object (
                        object_id, canonical_code, rel_path, normalized_slug, file_extension,
                        category_code, artifact_type_code, naming_status_code,
                        content_sha256, byte_size, ingested_revision
                    )
                    SELECT * FROM stg_obj
                    ON CONFLICT (object_id) DO UPDATE SET
                        canonical_code = EXCLUDED.canonical_code,
                        rel_path = EXCLUDED.rel_path,
                        normalized_slug = EXCLUDED.normalized_slug,
                        file_extension = EXCLUDED.file_extension,
                        category_code = EXCLUDED.category_code,
                        artifact_type_code = EXCLUDED.artifact_type_code,
                        naming_status_code = EXCLUDED.naming_status_code,
                        content_sha256 = EXCLUDED.content_sha256,
                        byte_size = EXCLUDED.byte_size,
                        ingested_revision = EXCLUDED.ingested_revision,
                        ingested_at = now()
                    """
                )
                cur.execute(
                    "DELETE FROM codex_derivations.derivation_object o WHERE NOT EXISTS (SELECT 1 FROM stg_obj s WHERE s.object_id = o.object_id)"
                )

                # 3. Disjoint text bodies (skipping generated fts_doc)
                cur.execute(
                    """
                    CREATE TEMP TABLE stg_txt (
                        object_id UUID,
                        title TEXT,
                        line_count INTEGER,
                        body_text TEXT,
                        body_truncated BOOLEAN,
                        metadata_jsonb JSONB
                    ) ON COMMIT DROP
                    """
                )
                with cur.copy("COPY stg_txt FROM STDIN") as cp:
                    for row in data["text_bodies"]:
                        cp.write_row(row)
                cur.execute(
                    """
                    INSERT INTO codex_derivations.derivation_text_body (
                        object_id, title, line_count, body_text, body_truncated, metadata_jsonb
                    )
                    SELECT * FROM stg_txt
                    ON CONFLICT (object_id) DO UPDATE SET
                        title = EXCLUDED.title,
                        line_count = EXCLUDED.line_count,
                        body_text = EXCLUDED.body_text,
                        body_truncated = EXCLUDED.body_truncated,
                        metadata_jsonb = EXCLUDED.metadata_jsonb
                    """
                )
                cur.execute(
                    "DELETE FROM codex_derivations.derivation_text_body b WHERE NOT EXISTS (SELECT 1 FROM stg_txt s WHERE s.object_id = b.object_id)"
                )

                # 4. Binary metadata
                cur.execute(
                    "CREATE TEMP TABLE stg_bin (LIKE codex_derivations.derivation_binary_meta) ON COMMIT DROP"
                )
                with cur.copy("COPY stg_bin FROM STDIN") as cp:
                    for row in data["binary_meta"]:
                        cp.write_row(row)
                cur.execute(
                    """
                    INSERT INTO codex_derivations.derivation_binary_meta
                    SELECT * FROM stg_bin
                    ON CONFLICT (object_id) DO UPDATE SET
                        mime_type = EXCLUDED.mime_type,
                        compression_kind = EXCLUDED.compression_kind
                    """
                )
                cur.execute(
                    "DELETE FROM codex_derivations.derivation_binary_meta b WHERE NOT EXISTS (SELECT 1 FROM stg_bin s WHERE s.object_id = b.object_id)"
                )

                # 5. Structured sections
                cur.execute(
                    """
                    CREATE TEMP TABLE stg_sec (
                        section_id UUID,
                        object_id UUID,
                        section_ordinal INTEGER,
                        section_kind_code TEXT,
                        heading TEXT,
                        start_line INTEGER,
                        end_line INTEGER,
                        section_text TEXT,
                        text_sha256 CHAR(64)
                    ) ON COMMIT DROP
                    """
                )
                with cur.copy("COPY stg_sec FROM STDIN") as cp:
                    for row in data["sections"]:
                        cp.write_row(row)
                cur.execute(
                    """
                    INSERT INTO codex_derivations.derivation_section (
                        section_id, object_id, section_ordinal, section_kind_code,
                        heading, start_line, end_line, section_text, text_sha256
                    )
                    SELECT * FROM stg_sec
                    ON CONFLICT (section_id) DO UPDATE SET
                        object_id = EXCLUDED.object_id,
                        section_ordinal = EXCLUDED.section_ordinal,
                        section_kind_code = EXCLUDED.section_kind_code,
                        heading = EXCLUDED.heading,
                        start_line = EXCLUDED.start_line,
                        end_line = EXCLUDED.end_line,
                        section_text = EXCLUDED.section_text,
                        text_sha256 = EXCLUDED.text_sha256
                    """
                )
                cur.execute(
                    "DELETE FROM codex_derivations.derivation_section d WHERE NOT EXISTS (SELECT 1 FROM stg_sec s WHERE s.section_id = d.section_id)"
                )

                # 6. DAG Claims
                cur.execute(
                    """
                    CREATE TEMP TABLE stg_claim (
                        claim_id TEXT,
                        bucket_code TEXT,
                        status_detail TEXT,
                        layer_code TEXT,
                        title TEXT,
                        statement TEXT,
                        statement_sha256 CHAR(64)
                    ) ON COMMIT DROP
                    """
                )
                with cur.copy("COPY stg_claim FROM STDIN") as cp:
                    for row in data["claims"]:
                        cp.write_row(row)
                cur.execute(
                    """
                    INSERT INTO codex_derivations.dag_claim_object (
                        claim_id, bucket_code, status_detail, layer_code, title, statement, statement_sha256
                    )
                    SELECT * FROM stg_claim
                    ON CONFLICT (claim_id) DO UPDATE SET
                        bucket_code = EXCLUDED.bucket_code,
                        status_detail = EXCLUDED.status_detail,
                        layer_code = EXCLUDED.layer_code,
                        title = EXCLUDED.title,
                        statement = EXCLUDED.statement,
                        statement_sha256 = EXCLUDED.statement_sha256
                    """
                )
                cur.execute(
                    "DELETE FROM codex_derivations.dag_claim_object c WHERE NOT EXISTS (SELECT 1 FROM stg_claim s WHERE s.claim_id = c.claim_id)"
                )

                # 7. DAG Morphisms
                cur.execute(
                    """
                    CREATE TEMP TABLE stg_dm (
                        source_claim_id TEXT,
                        target_claim_id TEXT,
                        morphism_kind TEXT,
                        is_deductive BOOLEAN,
                        edge_note TEXT
                    ) ON COMMIT DROP
                    """
                )
                with cur.copy("COPY stg_dm FROM STDIN") as cp:
                    for row in data["dag_morphisms"]:
                        cp.write_row(row)
                cur.execute(
                    """
                    INSERT INTO codex_derivations.dag_morphism (
                        source_claim_id, target_claim_id, morphism_kind, is_deductive, edge_note
                    )
                    SELECT * FROM stg_dm
                    ON CONFLICT (source_claim_id, morphism_kind, target_claim_id) DO UPDATE SET
                        is_deductive = EXCLUDED.is_deductive,
                        edge_note = EXCLUDED.edge_note
                    """
                )
                cur.execute(
                    """
                    DELETE FROM codex_derivations.dag_morphism m
                    WHERE NOT EXISTS (
                        SELECT 1 FROM stg_dm s
                        WHERE s.source_claim_id = m.source_claim_id
                          AND s.morphism_kind = m.morphism_kind
                          AND s.target_claim_id = m.target_claim_id
                    )
                    """
                )

                # 8. Derivation <-> Claim Morphisms
                cur.execute(
                    "CREATE TEMP TABLE stg_dcm (LIKE codex_derivations.derivation_claim_morphism) ON COMMIT DROP"
                )
                with cur.copy("COPY stg_dcm FROM STDIN") as cp:
                    for row in data["claim_morphisms"]:
                        cp.write_row(row)
                cur.execute(
                    "INSERT INTO codex_derivations.derivation_claim_morphism SELECT * FROM stg_dcm ON CONFLICT DO NOTHING"
                )
                cur.execute(
                    """
                    DELETE FROM codex_derivations.derivation_claim_morphism m
                    WHERE NOT EXISTS (
                        SELECT 1 FROM stg_dcm s
                        WHERE s.object_id = m.object_id AND s.claim_id = m.claim_id AND s.morphism_kind = m.morphism_kind
                    )
                    """
                )

                # 9. Relocation Morphisms
                cur.execute(
                    """
                    CREATE TEMP TABLE stg_reloc (
                        old_rel_path TEXT,
                        object_id UUID
                    ) ON COMMIT DROP
                    """
                )
                with cur.copy("COPY stg_reloc FROM STDIN") as cp:
                    for row in data["relocations"]:
                        cp.write_row(row)
                cur.execute(
                    """
                    INSERT INTO codex_derivations.object_relocation_morphism (old_rel_path, object_id)
                    SELECT old_rel_path, object_id FROM stg_reloc
                    ON CONFLICT (old_rel_path) DO UPDATE SET
                        object_id = EXCLUDED.object_id,
                        recorded_at = now()
                    """
                )
            conn.commit()
            report["copy_load_seconds"] = round(time.perf_counter() - t0, 3)

        if verify_postgres:
            # Run ANALYZE in autocommit / normal tx so planner has fresh stats
            with conn.cursor() as cur:
                for tbl in (
                    "category_catalog",
                    "artifact_type_catalog",
                    "naming_status_catalog",
                    "section_kind_catalog",
                    "morphism_kind_catalog",
                    "embedding_model_catalog",
                    "derivation_object",
                    "derivation_text_body",
                    "derivation_binary_meta",
                    "derivation_section",
                    "derivation_embedding",
                    "dag_claim_object",
                    "dag_morphism",
                    "derivation_claim_morphism",
                    "object_relocation_morphism",
                ):
                    cur.execute(f"ANALYZE codex_derivations.{tbl}")
            conn.commit()

            with conn.cursor() as cur:
                cur.execute(
                    """
                    SELECT table_name, column_name
                    FROM information_schema.columns
                    WHERE table_schema = 'codex_derivations' AND is_nullable = 'YES'
                    ORDER BY table_name, ordinal_position
                    """
                )
                nullable_cols = cur.fetchall()
                if nullable_cols:
                    raise RuntimeError(f"Zero-NULL violation in codex_derivations: {nullable_cols}")

                cur.execute(
                    """
                    SELECT
                        (SELECT count(*) FROM codex_derivations.derivation_object),
                        (SELECT count(*) FROM codex_derivations.derivation_text_body),
                        (SELECT count(*) FROM codex_derivations.derivation_binary_meta),
                        (SELECT count(*) FROM codex_derivations.derivation_section),
                        (SELECT count(*) FROM codex_derivations.dag_claim_object),
                        (SELECT count(*) FROM codex_derivations.dag_morphism),
                        (SELECT count(*) FROM codex_derivations.derivation_claim_morphism)
                    """
                )
                counts = cur.fetchone()
                report["db_counts"] = {
                    "objects": counts[0],
                    "text_bodies": counts[1],
                    "binary_meta": counts[2],
                    "sections": counts[3],
                    "claims": counts[4],
                    "dag_morphisms": counts[5],
                    "claim_morphisms": counts[6],
                }
                if counts[1] + counts[2] != counts[0]:
                    raise RuntimeError(f"Coproduct partition mismatch: {counts[1]}+{counts[2]} != {counts[0]}")

                plans: dict[str, list[str]] = {}
                queries = {
                    "fts_gin_body": (
                        "EXPLAIN (ANALYZE, BUFFERS) "
                        "SELECT o.canonical_code, b.title, "
                        "ts_rank_cd(b.fts_doc, websearch_to_tsquery('english', 'obstruction compatibility')) AS rnk "
                        "FROM codex_derivations.derivation_text_body b "
                        "JOIN codex_derivations.derivation_object o ON o.object_id = b.object_id "
                        "WHERE b.fts_doc @@ websearch_to_tsquery('english', 'obstruction compatibility') "
                        "ORDER BY rnk DESC LIMIT 10"
                    ),
                    "jsonb_gin_meta": (
                        "EXPLAIN (ANALYZE, BUFFERS) "
                        "SELECT object_id, title FROM codex_derivations.derivation_text_body "
                        "WHERE metadata_jsonb @> '{\"ext\": \".svg\"}'::jsonb"
                    ),
                    "cat_type_covering": (
                        "EXPLAIN (ANALYZE, BUFFERS) "
                        "SELECT canonical_code, rel_path FROM codex_derivations.derivation_object "
                        "WHERE category_code = '06_wdp' AND artifact_type_code = 'claim_prose'"
                    ),
                    "claim_morphism_join": (
                        "EXPLAIN (ANALYZE, BUFFERS) "
                        "SELECT o.rel_path, m.morphism_kind FROM codex_derivations.derivation_claim_morphism m "
                        "JOIN codex_derivations.derivation_object o ON o.object_id = m.object_id "
                        "WHERE m.claim_id = 'DER-52'"
                    ),
                }
                for qname, sql in queries.items():
                    cur.execute(sql)
                    plans[qname] = [r[0] for r in cur.fetchall()]

                # Verify HNSW pgvector index inside a rolled-back test transaction (no test vectors persisted)
                unit_vec = "[" + ",".join(["0.051031"] * 384) + "]"
                cur.execute("SET LOCAL enable_seqscan = off")
                cur.execute("SET LOCAL enable_indexscan = on")
                cur.execute(
                    """
                    WITH sample AS (
                        SELECT text_sha256 FROM codex_derivations.derivation_section LIMIT 25
                    )
                    INSERT INTO codex_derivations.derivation_embedding (text_sha256, model_code, embedding)
                    SELECT text_sha256, 'fastembed-bge-small-en-v1.5', %s::public.vector(384)
                    FROM sample
                    ON CONFLICT DO NOTHING
                    """,
                    (unit_vec,),
                )
                cur.execute(
                    "EXPLAIN (ANALYZE, BUFFERS) "
                    "SELECT text_sha256, embedding <=> %s::public.vector(384) AS dist "
                    "FROM codex_derivations.derivation_embedding "
                    "ORDER BY embedding <=> %s::public.vector(384) LIMIT 5",
                    (unit_vec, unit_vec),
                )
                plans["pgvector_hnsw"] = [r[0] for r in cur.fetchall()]
                conn.rollback()

                report["nullable_columns"] = 0
                report["explain_plans"] = plans

    return report


def main() -> int:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--summary-out", type=Path, default=DEFAULT_SUMMARY)
    parser.add_argument("--apply-schema", action="store_true")
    parser.add_argument("--load-postgres", action="store_true")
    parser.add_argument("--verify-postgres", action="store_true")
    args = parser.parse_args()

    data = collect_catalog_data()
    pg_report: dict[str, Any] = {}
    if args.apply_schema or args.load_postgres or args.verify_postgres:
        pg_report = apply_schema_and_load(
            data,
            repo_root=ROOT,
            apply_schema=args.apply_schema,
            load_postgres=args.load_postgres,
            verify_postgres=args.verify_postgres,
        )

    out_payload = {"catalog_summary": data["summary"], "postgres_verification": pg_report}
    args.summary_out.write_text(
        json.dumps(out_payload, ensure_ascii=False, indent=2) + "\n",
        encoding="utf-8",
        newline="\n",
    )
    print(json.dumps(out_payload, indent=2))
    return 0


if __name__ == "__main__":
    raise SystemExit(main())

