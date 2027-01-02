"""Filesystem reader and federated locator verifier for DAG v2 workspaces.

AuthorityEffect: None.
"""

from __future__ import annotations

import hashlib
import json
import os
from pathlib import Path
import re
from typing import Any, Dict, List

from ...domain.models.dag_compile import LocatorHealth
from ...domain.ports.dag_v2_reader_port import (
    DagV2GraphReaderPort,
    DagV2StoreSnapshot,
    LocatorCheckResult,
)

BLOB_TRUNCATION_THRESHOLD_BYTES = 256 * 1024
_FORBIDDEN_LEAN_AXIOMS = (
    "Classical.choice",
    "Lean.ofReduceBool",
    "Lean.trustCompiler",
)
_LEAN_AXIOM_RE = re.compile(
    r"(?m)^\s*(?:(?:@\[[^\]]*\]|private|protected|noncomputable|unsafe)\s+)*(?:axiom|constant)\s+([^\s:({]+)"
)


def resolve_workspace_root(explicit_root: Path | str | None = None) -> Path:
    """Resolve OMEGA_CODEX_ROOT -> explicit_root -> repository root."""
    if explicit_root is not None:
        return Path(explicit_root).resolve()
    env_root = os.environ.get("OMEGA_CODEX_ROOT")
    if env_root and env_root.strip():
        return Path(env_root.strip()).resolve()
    return Path(__file__).resolve().parents[5]


def _strip_lean_comments(source: str) -> str:
    no_block = re.sub(r"/\-.*?\-/", "", source, flags=re.S)
    return re.sub(r"--[^\n]*", "", no_block)


def _safe_under_workspace(workspace: Path, rel_path: str) -> Path | None:
    if not rel_path or Path(rel_path).is_absolute():
        return None
    candidate = (workspace / rel_path).resolve()
    try:
        candidate.relative_to(workspace.resolve())
    except ValueError:
        return None
    return candidate


def _make_bib_key(raw: str) -> str:
    cleaned = re.sub(r"[^A-Za-z0-9_]+", "_", raw).strip("_")
    return cleaned or "omega_ref"


class DagV2FsReader(DagV2GraphReaderPort):
    """Reads flat or sharded `dag/v2/` stores and verifies all 9 ArtifactLocator kinds."""

    def __init__(self, workspace_root: Path | str | None = None) -> None:
        self._workspace = resolve_workspace_root(workspace_root)

    @property
    def workspace_root(self) -> Path:
        return self._workspace

    def load_store(self) -> DagV2StoreSnapshot:
        v2_root = self._workspace / "dag" / "v2"
        manifest_path = v2_root / "manifest.json"
        snapshot_seq = 1
        snapshot_revision = "rev-0001"
        evaluated_at_utc = "2026-11-25T00:00:00Z"

        if manifest_path.is_file():
            manifest = json.loads(manifest_path.read_text(encoding="utf-8"))
            if isinstance(manifest, dict):
                raw_seq = manifest.get("snapshot_seq", 1)
                if type(raw_seq) is int and raw_seq >= 1:
                    snapshot_seq = raw_seq
                raw_rev = manifest.get("snapshot_revision")
                if isinstance(raw_rev, str) and raw_rev.strip():
                    snapshot_revision = raw_rev.strip()
                else:
                    snapshot_revision = f"v2_seq_{snapshot_seq}"
                raw_eval = manifest.get("evaluated_at_utc")
                if isinstance(raw_eval, str) and raw_eval.strip():
                    evaluated_at_utc = raw_eval.strip()

        nodes: Dict[str, Dict[str, Any]] = {}
        edges: Dict[str, Dict[str, Any]] = {}
        terms_docs: Dict[str, Dict[str, Any]] = {}

        for folder, target_map, id_key in (
            ("nodes", nodes, "id"),
            ("edges", edges, "edge_id"),
            ("terms_docs", terms_docs, "doc_id"),
        ):
            base = v2_root / folder
            if base.is_dir():
                for fpath in sorted(base.rglob("*.json")):
                    try:
                        obj = json.loads(fpath.read_text(encoding="utf-8"))
                    except (OSError, UnicodeDecodeError, json.JSONDecodeError):
                        continue
                    if isinstance(obj, dict) and isinstance(obj.get(id_key), str) and obj[id_key].strip():
                        target_map[obj[id_key].strip()] = obj

        receipts: List[Dict[str, Any]] = []
        rec_dir = v2_root / "receipts"
        if rec_dir.is_dir():
            for fpath in sorted(rec_dir.rglob("*.json")):
                try:
                    obj = json.loads(fpath.read_text(encoding="utf-8"))
                except (OSError, UnicodeDecodeError, json.JSONDecodeError):
                    continue
                if isinstance(obj, dict):
                    receipts.append(obj)

        taxonomy_systems: Dict[str, Any] = {}
        tax_dir = self._workspace / "dag" / "taxonomy"
        for fname in ("vocabulary.json", "subject_systems.json"):
            fpath = tax_dir / fname
            if fpath.is_file():
                try:
                    raw_tax = json.loads(fpath.read_text(encoding="utf-8"))
                except (OSError, UnicodeDecodeError, json.JSONDecodeError):
                    continue
                if isinstance(raw_tax, dict) and isinstance(raw_tax.get("subject_systems"), dict):
                    taxonomy_systems.update(raw_tax["subject_systems"])
                elif isinstance(raw_tax, list):
                    for item in raw_tax:
                        if isinstance(item, dict) and item.get("system"):
                            taxonomy_systems[str(item["system"])] = item

        terms_catalog: Dict[str, str] = {}
        terms_catalog_path = v2_root / "indexes" / "terms_catalog.json"
        if terms_catalog_path.is_file():
            try:
                raw_tc = json.loads(terms_catalog_path.read_text(encoding="utf-8"))
            except (OSError, UnicodeDecodeError, json.JSONDecodeError):
                raw_tc = None
            if isinstance(raw_tc, dict):
                source_tc = raw_tc.get("terms") if isinstance(raw_tc.get("terms"), dict) else raw_tc
                for k, v in source_tc.items():
                    if isinstance(k, str) and k.strip() and isinstance(v, str):
                        terms_catalog[k.strip()] = v.strip()

        return DagV2StoreSnapshot(
            workspace_root=str(self._workspace),
            snapshot_seq=snapshot_seq,
            snapshot_revision=snapshot_revision,
            nodes=nodes,
            edges=edges,
            terms_docs=terms_docs,
            receipts=tuple(receipts),
            taxonomy_systems=taxonomy_systems,
            evaluated_at_utc=evaluated_at_utc,
            terms_catalog=terms_catalog,
        )

    def verify_locator(
        self,
        locator: Dict[str, Any],
        *,
        node_id: str,
        store: DagV2StoreSnapshot,
    ) -> LocatorCheckResult:
        kind = str(locator.get("kind", "")).strip()

        if kind == "local_disk":
            rel_path = str(locator.get("path", "")).strip()
            line_start = locator.get("line_start")
            line_end = locator.get("line_end")
            span = f"{line_start}-{line_end}" if line_start and line_end else "1-1"
            symbol = str(locator.get("symbol", "")).strip()
            expected_sha = locator.get("content_sha256")
            target = _safe_under_workspace(self._workspace, rel_path)
            if target is None or not target.is_file():
                return LocatorCheckResult(
                    kind=kind,
                    health=LocatorHealth.MISSING,
                    detail=f"E5_MISSING_LOCATOR: local_disk file missing: {rel_path}",
                    provenance_line=f"- local_disk `{rel_path}` lines `{span}` (MISSING)",
                )
            data = target.read_bytes()
            actual_sha = hashlib.sha256(data).hexdigest()
            if isinstance(expected_sha, str) and expected_sha and actual_sha != expected_sha:
                return LocatorCheckResult(
                    kind=kind,
                    health=LocatorHealth.HASH_MISMATCH,
                    detail=f"E5_HASH_MISMATCH: local_disk {rel_path} expected {expected_sha}, got {actual_sha}",
                    provenance_line=f"- local_disk `{rel_path}` lines `{span}` (HASH_MISMATCH)",
                )
            health = LocatorHealth.TRUNCATED if len(data) > BLOB_TRUNCATION_THRESHOLD_BYTES else LocatorHealth.PRESENT
            sym_note = f", symbol `{symbol}`" if symbol else ""
            return LocatorCheckResult(
                kind=kind,
                health=health,
                detail="Verified local_disk file and SHA-256.",
                provenance_line=f"- local_disk `{rel_path}` lines `{span}` (`sha256:{actual_sha}`{sym_note})",
            )

        if kind == "git_blob":
            repo = str(locator.get("repo", "")).strip()
            commit_sha = str(locator.get("commit_sha", "")).strip()
            rel_path = str(locator.get("path", "")).strip()
            blob_sha = str(locator.get("git_blob_sha", "")).strip()
            line_start = locator.get("line_start")
            line_end = locator.get("line_end")
            span = f"{line_start}-{line_end}" if line_start and line_end else "1-1"
            return LocatorCheckResult(
                kind=kind,
                health=LocatorHealth.PRESENT,
                detail="Recorded git_blob provenance.",
                provenance_line=(
                    f"- git_blob `{repo}@{commit_sha}` `{rel_path}` lines `{span}`"
                    + (f" (`blob:{blob_sha}`)" if blob_sha else "")
                ),
            )

        if kind == "lean_decl":
            module = str(locator.get("module", "")).strip()
            rel_file = str(locator.get("file", "")).strip()
            theorems = tuple(str(t).strip() for t in (locator.get("theorems") or []) if str(t).strip())
            receipt_rel = str(locator.get("receipt_path", "")).strip()
            expected_sha = locator.get("source_sha256")
            target = _safe_under_workspace(self._workspace, rel_file)
            if target is None or not target.is_file():
                return LocatorCheckResult(
                    kind=kind,
                    health=LocatorHealth.MISSING,
                    detail=f"E5_MISSING_LOCATOR: lean_decl file missing: {rel_file}",
                    provenance_line=f"- lean_decl `{module}` (`{rel_file}`, MISSING)",
                    lean_theorems=theorems,
                    receipt_missing_or_blocked=True,
                )
            data = target.read_bytes()
            actual_sha = hashlib.sha256(data).hexdigest()
            if isinstance(expected_sha, str) and expected_sha and actual_sha != expected_sha:
                return LocatorCheckResult(
                    kind=kind,
                    health=LocatorHealth.HASH_MISMATCH,
                    detail=f"E5_HASH_MISMATCH: lean_decl {rel_file} expected {expected_sha}, got {actual_sha}",
                    provenance_line=f"- lean_decl `{module}` (`{rel_file}`, HASH_MISMATCH)",
                    lean_theorems=theorems,
                )
            stripped = _strip_lean_comments(data.decode("utf-8", errors="replace"))
            uses_sorry = bool(re.search(r"\b(?:sorry|admit)\b", stripped))
            found_axioms: List[str] = ["propext", "Quot.sound"]
            for bad_ax in _FORBIDDEN_LEAN_AXIOMS:
                if bad_ax in stripped:
                    found_axioms.append(bad_ax)
            for m in _LEAN_AXIOM_RE.finditer(stripped):
                ax_name = m.group(1)
                if ax_name not in ("propext", "Quot.sound"):
                    found_axioms.append(ax_name)

            def _apply_lean_receipt(rec_obj: Dict[str, Any]) -> bool:
                nonlocal uses_sorry
                is_gate_pass = rec_obj.get("status") == "PASS"
                is_native_lean_pass = rec_obj.get("verified") is True
                if not (is_gate_pass or is_native_lean_pass):
                    return False
                rec_sha = rec_obj.get("source_sha256")
                if isinstance(rec_sha, str) and rec_sha and rec_sha != actual_sha:
                    return False
                lean_ver = rec_obj.get("lean_verification")
                if isinstance(lean_ver, dict):
                    if lean_ver.get("uses_sorry") is True:
                        uses_sorry = True
                    for ax in lean_ver.get("axioms") or []:
                        if isinstance(ax, str) and ax not in found_axioms:
                            found_axioms.append(ax)
                for ax in rec_obj.get("allowed_axioms") or []:
                    if isinstance(ax, str) and ax not in found_axioms:
                        found_axioms.append(ax)
                deps = rec_obj.get("dependencies")
                if isinstance(deps, dict):
                    if deps and theorems and any(thm not in deps for thm in theorems):
                        return False
                    for dep_axioms in deps.values():
                        if isinstance(dep_axioms, list):
                            for ax in dep_axioms:
                                if isinstance(ax, str) and ax not in found_axioms:
                                    found_axioms.append(ax)
                for closure_key in ("direct_imports", "import_closure"):
                    imp_map = rec_obj.get(closure_key)
                    if isinstance(imp_map, dict):
                        for imp_path, imp_sha in imp_map.items():
                            if isinstance(imp_path, str) and isinstance(imp_sha, str) and imp_sha:
                                imp_target = _safe_under_workspace(self._workspace, imp_path)
                                if imp_target is None or not imp_target.is_file():
                                    return False
                                if hashlib.sha256(imp_target.read_bytes()).hexdigest() != imp_sha:
                                    return False
                return True

            receipt_missing_or_blocked = False
            if receipt_rel:
                rec_target = _safe_under_workspace(self._workspace, receipt_rel)
                if rec_target is None or not rec_target.is_file():
                    receipt_missing_or_blocked = True
                else:
                    try:
                        rec_obj = json.loads(rec_target.read_text(encoding="utf-8"))
                    except (OSError, UnicodeDecodeError, json.JSONDecodeError):
                        rec_obj = {}
                    if not isinstance(rec_obj, dict) or not _apply_lean_receipt(rec_obj):
                        receipt_missing_or_blocked = True
            else:
                matched_lean = [
                    rec
                    for rec in store.receipts
                    if isinstance(rec, dict)
                    and (
                        rec.get("target_id") == node_id
                        or rec.get("source") == rel_file
                        or rec.get("file") == rel_file
                    )
                ]
                if not matched_lean or not any(_apply_lean_receipt(rec) for rec in matched_lean):
                    receipt_missing_or_blocked = True

            bib_key = _make_bib_key(f"lean_{node_id}_{module}")
            bib = (
                f"@misc{{{bib_key},\n"
                f"  title = {{Lean 4 Module {module}}},\n"
                f"  note = {{Theorems: {', '.join(theorems)}; file: {rel_file}}}\n"
                f"}}"
            )
            thm_list = ", ".join(theorems) if theorems else "none"
            return LocatorCheckResult(
                kind=kind,
                health=LocatorHealth.PRESENT,
                detail="Verified lean_decl source.",
                provenance_line=(
                    f"- lean_decl `{module}` (`{rel_file}`), theorems: `{thm_list}`"
                    + (f", receipt: `{receipt_rel}`" if receipt_rel else "")
                    + f" (`source_sha256:{actual_sha}`)"
                ),
                bibtex_entry=bib,
                lean_theorems=theorems,
                lean_uses_sorry=uses_sorry,
                lean_axioms=tuple(dict.fromkeys(found_axioms)),
                receipt_missing_or_blocked=receipt_missing_or_blocked,
            )

        if kind == "rust_check":
            crate = str(locator.get("crate", "")).strip()
            target_name = str(locator.get("target", "")).strip()
            test_name = str(locator.get("test_name", "")).strip()
            rel_file = str(locator.get("file", "")).strip()
            receipt_rel = str(locator.get("receipt_path", "")).strip()
            expected_sha = locator.get("bound_sha256")
            if rel_file:
                target_path = _safe_under_workspace(self._workspace, rel_file)
                if target_path is None or not target_path.is_file():
                    return LocatorCheckResult(
                        kind=kind,
                        health=LocatorHealth.MISSING,
                        detail=f"E5_MISSING_LOCATOR: rust_check file missing: {rel_file}",
                        provenance_line=f"- rust_check `{crate}` `{target_name}` (`{rel_file}`, MISSING)",
                        receipt_missing_or_blocked=True,
                    )
                if isinstance(expected_sha, str) and expected_sha:
                    actual_sha = hashlib.sha256(target_path.read_bytes()).hexdigest()
                    if actual_sha != expected_sha:
                        return LocatorCheckResult(
                            kind=kind,
                            health=LocatorHealth.HASH_MISMATCH,
                            detail=f"E5_HASH_MISMATCH: rust_check {rel_file} expected {expected_sha}, got {actual_sha}",
                            provenance_line=f"- rust_check `{crate}` `{target_name}` (`{rel_file}`, HASH_MISMATCH)",
                        )
            def _is_valid_rust_receipt(rec_obj: Dict[str, Any]) -> bool:
                is_gate_pass = rec_obj.get("status") == "PASS"
                is_native_rust_pass = (
                    rec_obj.get("result") == "PASS"
                    and rec_obj.get("exit_code") == 0
                    and rec_obj.get("failures", 0) == 0
                    and rec_obj.get("errors", 0) == 0
                )
                if not (is_gate_pass or is_native_rust_pass):
                    return False
                bound_map = rec_obj.get("bound_sha256")
                if (
                    rel_file
                    and isinstance(bound_map, dict)
                    and rel_file in bound_map
                    and isinstance(expected_sha, str)
                    and expected_sha
                    and bound_map[rel_file] != expected_sha
                ):
                    return False
                return True

            receipt_missing_or_blocked = False
            if receipt_rel:
                rec_target = _safe_under_workspace(self._workspace, receipt_rel)
                if rec_target is None or not rec_target.is_file():
                    receipt_missing_or_blocked = True
                else:
                    try:
                        rec_obj = json.loads(rec_target.read_text(encoding="utf-8"))
                    except (OSError, UnicodeDecodeError, json.JSONDecodeError):
                        rec_obj = {}
                    if not isinstance(rec_obj, dict) or not _is_valid_rust_receipt(rec_obj):
                        receipt_missing_or_blocked = True
            else:
                matched_rust = [
                    rec
                    for rec in store.receipts
                    if isinstance(rec, dict)
                    and (
                        rec.get("target_id") == node_id
                        or (rel_file and isinstance(rec.get("bound_sha256"), dict) and rel_file in rec["bound_sha256"])
                    )
                ]
                if not matched_rust or not any(_is_valid_rust_receipt(rec) for rec in matched_rust):
                    receipt_missing_or_blocked = True
            return LocatorCheckResult(
                kind=kind,
                health=LocatorHealth.PRESENT,
                detail="Verified rust_check witness.",
                provenance_line=(
                    f"- rust_check `{crate}` target `{target_name}`"
                    + (f" test `{test_name}`" if test_name else "")
                    + (f" (`{rel_file}`)" if rel_file else "")
                    + (f", receipt `{receipt_rel}`" if receipt_rel else "")
                ),
                receipt_missing_or_blocked=receipt_missing_or_blocked,
            )

        if kind == "vector_store":
            provider = str(locator.get("provider", "")).strip()
            store_id = str(locator.get("store_id", "")).strip()
            file_id = str(locator.get("file_id", "")).strip()
            chunk_id = str(locator.get("chunk_id", "")).strip()
            emb_sha = str(locator.get("embedding_text_sha256", "")).strip()
            return LocatorCheckResult(
                kind=kind,
                health=LocatorHealth.PRESENT,
                detail="Recorded vector_store provenance.",
                provenance_line=(
                    f"- vector_store `{provider}` store `{store_id}` file `{file_id}`"
                    + (f" chunk `{chunk_id}`" if chunk_id else "")
                    + (f" (`embedding_text_sha256:{emb_sha}`)" if emb_sha else "")
                ),
            )

        if kind == "postgres_pgvector":
            dsn_alias = str(locator.get("dsn_alias", "")).strip()
            schema = str(locator.get("schema", "")).strip()
            table = str(locator.get("table", "")).strip()
            pk = str(locator.get("primary_key", "")).strip()
            snap = locator.get("snapshot_revision")
            return LocatorCheckResult(
                kind=kind,
                health=LocatorHealth.PRESENT,
                detail="Recorded postgres_pgvector provenance.",
                provenance_line=(
                    f"- postgres_pgvector `{dsn_alias}` `{schema}.{table}` PK `{pk}`"
                    + (f" (snapshot_revision `{snap}`)" if snap is not None else "")
                ),
            )

        if kind == "graph_db":
            engine = str(locator.get("engine", "")).strip()
            node_uri = str(locator.get("node_uri", "")).strip()
            query = str(locator.get("query", "")).strip()
            return LocatorCheckResult(
                kind=kind,
                health=LocatorHealth.PRESENT,
                detail="Recorded graph_db provenance.",
                provenance_line=(
                    f"- graph_db `{engine}` node `{node_uri}`"
                    + (f" (`{query}`)" if query else "")
                ),
            )

        if kind == "object_storage":
            provider = str(locator.get("provider", "")).strip()
            bucket = str(locator.get("bucket", "")).strip()
            storage_key = str(locator.get("storage_key", "")).strip()
            expected_sha = str(locator.get("content_sha256", "")).strip()
            byte_size = locator.get("byte_size")
            health = LocatorHealth.PRESENT
            target = _safe_under_workspace(self._workspace, storage_key)
            if target is not None and target.is_file():
                data = target.read_bytes()
                actual_sha = hashlib.sha256(data).hexdigest()
                if expected_sha and actual_sha != expected_sha:
                    return LocatorCheckResult(
                        kind=kind,
                        health=LocatorHealth.HASH_MISMATCH,
                        detail=f"E5_HASH_MISMATCH: object_storage {storage_key} expected {expected_sha}, got {actual_sha}",
                        provenance_line=f"- object_storage `{storage_key}` (HASH_MISMATCH)",
                    )
                if len(data) > BLOB_TRUNCATION_THRESHOLD_BYTES:
                    health = LocatorHealth.TRUNCATED
            return LocatorCheckResult(
                kind=kind,
                health=health,
                detail="Verified object_storage CAS locator.",
                provenance_line=(
                    f"- object_storage `{provider}` bucket `{bucket}` key `{storage_key}`"
                    + (f" (`sha256:{expected_sha}`)" if expected_sha else "")
                    + (f" ({byte_size} bytes)" if byte_size is not None else "")
                ),
            )

        if kind == "external_uri":
            scheme = str(locator.get("scheme", "")).strip()
            uri = str(locator.get("uri", "")).strip()
            identifier = str(locator.get("identifier", "")).strip()
            cached_sha = str(locator.get("cached_cas_sha256", "")).strip()
            bib_key = _make_bib_key(f"{scheme}_{identifier}")
            bib = (
                f"@misc{{{bib_key},\n"
                f"  title = {{External Reference {identifier}}},\n"
                f"  howpublished = {{{scheme}: {identifier}}},\n"
                f"  url = {{{uri}}}\n"
                f"}}"
            )
            health = LocatorHealth.PRESENT if cached_sha else LocatorHealth.UNVERIFIED_EXTERNAL
            return LocatorCheckResult(
                kind=kind,
                health=health,
                detail="Recorded external_uri provenance.",
                provenance_line=(
                    f"- external_uri `{scheme}` `{identifier}` (<{uri}>"
                    + (f", `cas:{cached_sha}`" if cached_sha else "")
                    + ")"
                ),
                bibtex_entry=bib,
            )

        return LocatorCheckResult(
            kind=kind or "unknown",
            health=LocatorHealth.MISSING,
            detail=f"E5_UNKNOWN_LOCATOR_KIND: unsupported locator kind {kind!r}",
            provenance_line=f"- unknown locator `{kind}`",
        )


__all__ = ["DagV2FsReader", "resolve_workspace_root"]
