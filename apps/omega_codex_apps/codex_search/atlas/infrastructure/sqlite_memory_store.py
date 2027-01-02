"""SQLite + FTS5 implementation of ResearchMemoryStorePort."""

from __future__ import annotations

from contextlib import AbstractContextManager, closing
import json
from pathlib import Path
import re
import sqlite3
from typing import Any, Callable, Iterable

from omega_engine_applications.omega_codex_apps.codex_search.atlas.domain.models import (
    ExportSummary,
    ResultCard,
    SnapshotRevision,
    SubjectClassification,
)
from omega_engine_applications.omega_codex_apps.codex_search.atlas.domain.rop import AtlasErrorCode, Err, Ok, Refusal, Result
from omega_engine_applications.omega_codex_apps.codex_search.atlas.domain.services import sanitize_fts_query


def _card_subjects_fts_text(c: dict[str, Any]) -> str:
    raw_tax = c.get("subject_taxonomy")
    if isinstance(raw_tax, dict):
        return SubjectClassification.from_dict(raw_tax).fts_text()
    return ""


def init_db(conn: sqlite3.Connection) -> None:
    """Initialize SQLite + FTS5 schema and run backwards-compatible migrations."""
    conn.executescript(
        """
        PRAGMA journal_mode=WAL;
        CREATE TABLE IF NOT EXISTS snapshots (
            snapshot_revision TEXT PRIMARY KEY,
            declared_input_scope TEXT,
            total_cards INTEGER,
            total_sections INTEGER,
            total_chunks INTEGER
        );

        CREATE TABLE IF NOT EXISTS result_cards (
            snapshot_revision TEXT,
            result_id TEXT,
            code TEXT,
            title TEXT,
            layer TEXT,
            bucket TEXT,
            status_detail TEXT,
            effective_status TEXT,
            tripartite_classification TEXT,
            statement TEXT,
            holds_on_json TEXT,
            holds_on_definitions_json TEXT,
            defines_terms_json TEXT,
            discharged_by_json TEXT,
            incoming_dependencies_json TEXT,
            outgoing_dependencies_json TEXT,
            lean_module TEXT,
            lean_file TEXT,
            lean_theorems_json TEXT,
            lean_receipt TEXT,
            rust_checks_json TEXT,
            rust_modules_json TEXT,
            doc_refs_json TEXT,
            verification_mode TEXT,
            receipt_binding_scope TEXT,
            counterexamples_json TEXT,
            card_json TEXT,
            primary_subject_key TEXT DEFAULT '',
            primary_subject_code TEXT DEFAULT '',
            claim_role TEXT DEFAULT '',
            descriptive_slug TEXT DEFAULT '',
            topic_review TEXT DEFAULT '',
            subjects_json TEXT DEFAULT '[]',
            PRIMARY KEY (snapshot_revision, result_id)
        );

        CREATE INDEX IF NOT EXISTS idx_cards_result_id ON result_cards(result_id);
        CREATE INDEX IF NOT EXISTS idx_cards_code ON result_cards(code);
        CREATE INDEX IF NOT EXISTS idx_cards_lean_module ON result_cards(lean_module);
        CREATE INDEX IF NOT EXISTS idx_cards_effective_status ON result_cards(effective_status);

        CREATE TABLE IF NOT EXISTS claim_subjects (
            snapshot_revision TEXT,
            result_id TEXT,
            subject_role TEXT,
            subject_key TEXT,
            subject_system TEXT,
            subject_code TEXT,
            subject_label TEXT
        );
        CREATE INDEX IF NOT EXISTS idx_claim_subj_key ON claim_subjects(subject_key);
        CREATE INDEX IF NOT EXISTS idx_claim_subj_code ON claim_subjects(subject_code);
        CREATE INDEX IF NOT EXISTS idx_claim_subj_rid ON claim_subjects(result_id);

        CREATE TABLE IF NOT EXISTS claim_theorems (
            snapshot_revision TEXT,
            result_id TEXT,
            theorem_name TEXT,
            lean_module TEXT,
            lean_file TEXT
        );
        CREATE INDEX IF NOT EXISTS idx_thm_name ON claim_theorems(theorem_name);
        CREATE INDEX IF NOT EXISTS idx_thm_rid ON claim_theorems(result_id);

        CREATE TABLE IF NOT EXISTS claim_dependencies (
            snapshot_revision TEXT,
            from_id TEXT,
            to_id TEXT,
            kind TEXT,
            note TEXT
        );
        CREATE INDEX IF NOT EXISTS idx_dep_from ON claim_dependencies(from_id);
        CREATE INDEX IF NOT EXISTS idx_dep_to ON claim_dependencies(to_id);

        CREATE TABLE IF NOT EXISTS inference_steps (
            snapshot_revision TEXT,
            step_id TEXT,
            conclusion_id TEXT,
            conclusion_version TEXT,
            method TEXT,
            grouping_origin TEXT,
            applicable_terms_json TEXT,
            verification_type TEXT,
            evidence_receipt TEXT,
            PRIMARY KEY (snapshot_revision, step_id)
        );
        CREATE INDEX IF NOT EXISTS idx_step_conc ON inference_steps(conclusion_id);

        CREATE TABLE IF NOT EXISTS step_premises (
            snapshot_revision TEXT,
            step_id TEXT,
            premise_id TEXT,
            premise_version TEXT,
            edge_kind TEXT,
            is_jointly_required INTEGER,
            note TEXT
        );
        CREATE INDEX IF NOT EXISTS idx_step_prem_step ON step_premises(step_id);
        CREATE INDEX IF NOT EXISTS idx_step_prem_id ON step_premises(premise_id);

        CREATE TABLE IF NOT EXISTS motivation_links (
            snapshot_revision TEXT,
            from_id TEXT,
            from_version TEXT,
            to_id TEXT,
            to_version TEXT,
            kind TEXT,
            note TEXT
        );
        CREATE INDEX IF NOT EXISTS idx_mot_from ON motivation_links(from_id);
        CREATE INDEX IF NOT EXISTS idx_mot_to ON motivation_links(to_id);

        CREATE TABLE IF NOT EXISTS sections (
            snapshot_revision TEXT,
            section_id TEXT,
            doc_id TEXT,
            source_path TEXT,
            source_blob_sha256 TEXT,
            source_category TEXT,
            role TEXT,
            edition TEXT,
            section_status TEXT,
            heading_path_json TEXT,
            line_start INTEGER,
            line_end INTEGER,
            asserted_claims_json TEXT,
            mentioned_claims_json TEXT,
            holds_on_json TEXT,
            word_count INTEGER,
            embedding_text_sha256 TEXT,
            record_sha256 TEXT,
            text TEXT,
            section_json TEXT,
            PRIMARY KEY (snapshot_revision, section_id)
        );
        CREATE INDEX IF NOT EXISTS idx_sec_id ON sections(section_id);
        CREATE INDEX IF NOT EXISTS idx_sec_path ON sections(source_path);
        CREATE INDEX IF NOT EXISTS idx_sec_emb_sha ON sections(embedding_text_sha256);

        CREATE TABLE IF NOT EXISTS chunks (
            snapshot_revision TEXT,
            chunk_id TEXT,
            parent_section_id TEXT,
            doc_id TEXT,
            chunk_ordinal INTEGER,
            total_chunks_in_section INTEGER,
            source_path TEXT,
            source_blob_sha256 TEXT,
            source_category TEXT,
            role TEXT,
            edition TEXT,
            section_status TEXT,
            line_start INTEGER,
            line_end INTEGER,
            asserted_claims_json TEXT,
            mentioned_claims_json TEXT,
            holds_on_json TEXT,
            word_count INTEGER,
            embedding_text_sha256 TEXT,
            record_sha256 TEXT,
            text TEXT,
            chunk_json TEXT,
            PRIMARY KEY (snapshot_revision, chunk_id)
        );
        CREATE INDEX IF NOT EXISTS idx_chk_id ON chunks(chunk_id);
        CREATE INDEX IF NOT EXISTS idx_chk_parent ON chunks(parent_section_id);
        CREATE INDEX IF NOT EXISTS idx_chk_emb_sha ON chunks(embedding_text_sha256);

        CREATE VIRTUAL TABLE IF NOT EXISTS fts_cards USING fts5(
            snapshot_revision UNINDEXED,
            result_id,
            code,
            title,
            statement,
            holds_on,
            lean_theorems,
            counterexamples,
            subjects
        );

        CREATE VIRTUAL TABLE IF NOT EXISTS fts_chunks USING fts5(
            snapshot_revision UNINDEXED,
            chunk_id UNINDEXED,
            parent_section_id UNINDEXED,
            source_path,
            source_category,
            edition,
            section_status,
            asserted_claims,
            holds_on,
            heading_path,
            text
        );

        CREATE TABLE IF NOT EXISTS subject_systems (
            system TEXT PRIMARY KEY,
            domain TEXT NOT NULL,
            label TEXT NOT NULL,
            url TEXT,
            code_pattern TEXT,
            cross_domain_default_edge TEXT NOT NULL DEFAULT 'motivates_bridge'
        );

        CREATE TABLE IF NOT EXISTS edge_transitions (
            snapshot_revision TEXT NOT NULL,
            edge_id TEXT NOT NULL,
            from_id TEXT NOT NULL,
            to_id TEXT NOT NULL,
            kind TEXT NOT NULL,
            is_deductive INTEGER NOT NULL,
            premise_group_ids_json TEXT NOT NULL DEFAULT '[]',
            terms_applied_json TEXT NOT NULL DEFAULT '[]',
            gate_status TEXT NOT NULL DEFAULT 'LEGACY_UNATTESTED',
            gate_receipt_sha256 TEXT,
            note TEXT NOT NULL DEFAULT '',
            note_sha256 TEXT,
            PRIMARY KEY (snapshot_revision, edge_id)
        );
        CREATE INDEX IF NOT EXISTS idx_edge_trans_from ON edge_transitions(snapshot_revision, from_id);
        CREATE INDEX IF NOT EXISTS idx_edge_trans_to ON edge_transitions(snapshot_revision, to_id);

        CREATE TABLE IF NOT EXISTS edge_terms_docs (
            snapshot_revision TEXT NOT NULL,
            edge_id TEXT NOT NULL,
            doc_id TEXT NOT NULL,
            title TEXT NOT NULL,
            rule_ids_json TEXT NOT NULL DEFAULT '[]',
            terms_applied_json TEXT NOT NULL DEFAULT '[]',
            rationale TEXT NOT NULL,
            countermodels_json TEXT NOT NULL DEFAULT '[]',
            witness_locators_json TEXT NOT NULL DEFAULT '[]',
            approval_status TEXT NOT NULL DEFAULT 'PENDING',
            doc_sha256 TEXT NOT NULL,
            reviewer_ref TEXT,
            PRIMARY KEY (snapshot_revision, edge_id, doc_id)
        );

        CREATE TABLE IF NOT EXISTS artifact_locators (
            snapshot_revision TEXT NOT NULL,
            target_kind TEXT NOT NULL,
            target_id TEXT NOT NULL,
            locator_ordinal INTEGER NOT NULL,
            kind TEXT NOT NULL,
            role TEXT NOT NULL,
            locator_payload_json TEXT NOT NULL DEFAULT '{}',
            health_status TEXT NOT NULL DEFAULT 'UNVERIFIED_EXTERNAL',
            content_sha256 TEXT,
            is_truncated INTEGER NOT NULL DEFAULT 0,
            body_omitted INTEGER NOT NULL DEFAULT 0,
            head_excerpt TEXT,
            byte_size INTEGER,
            storage_key TEXT,
            PRIMARY KEY (snapshot_revision, target_kind, target_id, locator_ordinal)
        );
        CREATE INDEX IF NOT EXISTS idx_art_loc_target ON artifact_locators(snapshot_revision, target_kind, target_id);

        CREATE TABLE IF NOT EXISTS gate_receipts (
            snapshot_revision TEXT NOT NULL,
            target_kind TEXT NOT NULL,
            target_id TEXT NOT NULL,
            schema_version TEXT NOT NULL,
            status TEXT NOT NULL,
            mode TEXT,
            checks_json TEXT NOT NULL DEFAULT '[]',
            receipt_sha256 TEXT NOT NULL,
            evaluated_at_utc TEXT NOT NULL,
            PRIMARY KEY (snapshot_revision, target_kind, target_id)
        );

        CREATE TABLE IF NOT EXISTS storage_objects_meta (
            object_sha256 TEXT PRIMARY KEY,
            storage_key TEXT NOT NULL UNIQUE,
            original_path TEXT NOT NULL,
            media_type TEXT NOT NULL,
            size_bytes INTEGER NOT NULL,
            source_category TEXT NOT NULL,
            body_omitted INTEGER NOT NULL DEFAULT 0,
            is_truncated INTEGER NOT NULL DEFAULT 0,
            head_excerpt TEXT,
            head_excerpt_bytes INTEGER NOT NULL DEFAULT 0
        );
        """
    )
    with conn:
        cols = [r[1] for r in conn.execute("PRAGMA table_info(inference_steps)").fetchall()]
        if "grouping_origin" not in cols:
            conn.execute("ALTER TABLE inference_steps ADD COLUMN grouping_origin TEXT DEFAULT 'structural_dag_inferred'")

        rc_cols = {r[1] for r in conn.execute("PRAGMA table_info(result_cards)").fetchall()}
        for col_name, col_ddl in (
            ("primary_subject_key", "TEXT DEFAULT ''"),
            ("primary_subject_code", "TEXT DEFAULT ''"),
            ("claim_role", "TEXT DEFAULT ''"),
            ("descriptive_slug", "TEXT DEFAULT ''"),
            ("topic_review", "TEXT DEFAULT ''"),
            ("subjects_json", "TEXT DEFAULT '[]'"),
            ("outgoing_edge_ids_json", "TEXT DEFAULT '[]'"),
            ("incoming_edge_ids_json", "TEXT DEFAULT '[]'"),
            ("gate_status", "TEXT DEFAULT 'LEGACY_UNATTESTED'"),
            ("statement_sha256", "TEXT DEFAULT ''"),
            ("revision", "INTEGER DEFAULT 1"),
        ):
            if col_name not in rc_cols:
                conn.execute(f"ALTER TABLE result_cards ADD COLUMN {col_name} {col_ddl}")
        conn.execute("CREATE INDEX IF NOT EXISTS idx_cards_primary_subject_key ON result_cards(primary_subject_key)")
        conn.execute("CREATE INDEX IF NOT EXISTS idx_cards_primary_subject_code ON result_cards(primary_subject_code)")
        conn.execute("CREATE INDEX IF NOT EXISTS idx_cards_descriptive_slug ON result_cards(descriptive_slug)")

        fts_cols = [r[1] for r in conn.execute("PRAGMA table_info(fts_cards)").fetchall()]
        if "subjects" not in fts_cols:
            conn.execute("DROP TABLE IF EXISTS fts_cards")
            conn.execute(
                """
                CREATE VIRTUAL TABLE fts_cards USING fts5(
                    snapshot_revision UNINDEXED,
                    result_id,
                    code,
                    title,
                    statement,
                    holds_on,
                    lean_theorems,
                    counterexamples,
                    subjects
                )
                """
            )
            for snap_val, raw_card in conn.execute("SELECT snapshot_revision, card_json FROM result_cards").fetchall():
                c_obj = json.loads(raw_card)
                conn.execute(
                    "INSERT INTO fts_cards VALUES (?,?,?,?,?,?,?,?,?)",
                    (
                        snap_val,
                        c_obj["result_id"],
                        c_obj.get("code", ""),
                        c_obj.get("title", ""),
                        c_obj.get("statement", ""),
                        " ".join(c_obj.get("holds_on", [])),
                        " ".join(c_obj.get("lean_theorems", [])),
                        " ".join(c_obj.get("counterexamples_and_excluded_scope", [])),
                        _card_subjects_fts_text(c_obj),
                    ),
                )


def resolve_snapshot_on_conn(conn: sqlite3.Connection, requested: str | None = None) -> Result[str, Refusal]:
    """Strictly resolve snapshot revision on an open SQLite connection."""
    if requested is not None:
        rev_res = SnapshotRevision.parse(requested)
        if rev_res.is_err:
            return Err(rev_res.unwrap_err())
        req = rev_res.unwrap().value
        rows = conn.execute(
            "SELECT snapshot_revision FROM snapshots WHERE LOWER(snapshot_revision) LIKE LOWER(?) || '%' ORDER BY snapshot_revision ASC",
            (req,),
        ).fetchall()
        if not rows:
            return Err(Refusal(AtlasErrorCode.UNKNOWN_SNAPSHOT, f"Unknown snapshot revision: {requested!r}"))
        if len(rows) > 1:
            matches = [r[0] for r in rows]
            return Err(
                Refusal(
                    AtlasErrorCode.AMBIGUOUS_SNAPSHOT,
                    f"Ambiguous snapshot prefix {requested!r} matches multiple snapshots: {matches}",
                )
            )
        return Ok(rows[0][0])

    row = conn.execute("SELECT snapshot_revision FROM snapshots ORDER BY ROWID DESC LIMIT 1").fetchone()
    if not row:
        return Err(Refusal(AtlasErrorCode.NO_SNAPSHOTS, "No snapshots indexed in database."))
    return Ok(row[0])


class SqliteResearchMemoryStore:
    """SQLite + FTS5 persistence adapter for ResearchMemoryStorePort."""

    def __init__(self, db_path: Path) -> None:
        self._db_path = Path(db_path)

    def _connect(self) -> sqlite3.Connection:
        return sqlite3.connect(str(self._db_path))

    def replace_snapshot(
        self,
        summary: ExportSummary,
        cards_stream_factory: Callable[[], AbstractContextManager[Iterable[str]]],
        sections_stream_factory: Callable[[], AbstractContextManager[Iterable[str]]],
        chunks_stream_factory: Callable[[], AbstractContextManager[Iterable[str]]],
        manifest_stream_factory: Callable[[], AbstractContextManager[Iterable[str]]],
    ) -> Result[dict[str, Any], Refusal]:
        snap = summary.snapshot_revision.value
        self._db_path.parent.mkdir(parents=True, exist_ok=True)
        conn = self._connect()
        init_db(conn)
        try:
            with conn:
                for tbl in (
                    "snapshots",
                    "result_cards",
                    "claim_subjects",
                    "claim_theorems",
                    "claim_dependencies",
                    "inference_steps",
                    "step_premises",
                    "motivation_links",
                    "sections",
                    "chunks",
                    "fts_cards",
                    "fts_chunks",
                ):
                    conn.execute(f"DELETE FROM {tbl} WHERE snapshot_revision = ?", (snap,))

                cards_count = 0
                with cards_stream_factory() as cards_lines:
                    for line in cards_lines:
                        if not line.strip():
                            continue
                        c = json.loads(line)
                        row_snap = c.get("snapshot_revision")
                        row_ver = c.get("claim_version", row_snap)
                        if row_snap != snap or row_ver != snap:
                            raise ValueError(
                                f"Result card {c.get('result_id')} has snapshot_revision={row_snap!r}, "
                                f"claim_version={row_ver!r}, expected {snap!r}"
                            )
                        rid = c["result_id"]
                        raw_tax = c.get("subject_taxonomy")
                        tax_obj = SubjectClassification.from_dict(raw_tax) if isinstance(raw_tax, dict) else None
                        all_subjs = [s.to_dict() for s in tax_obj.all_subjects()] if tax_obj is not None else []
                        conn.execute(
                            """
                            INSERT INTO result_cards (
                                snapshot_revision,
                                result_id,
                                code,
                                title,
                                layer,
                                bucket,
                                status_detail,
                                effective_status,
                                tripartite_classification,
                                statement,
                                holds_on_json,
                                holds_on_definitions_json,
                                defines_terms_json,
                                discharged_by_json,
                                incoming_dependencies_json,
                                outgoing_dependencies_json,
                                lean_module,
                                lean_file,
                                lean_theorems_json,
                                lean_receipt,
                                rust_checks_json,
                                rust_modules_json,
                                doc_refs_json,
                                verification_mode,
                                receipt_binding_scope,
                                counterexamples_json,
                                card_json,
                                primary_subject_key,
                                primary_subject_code,
                                claim_role,
                                descriptive_slug,
                                topic_review,
                                subjects_json,
                                outgoing_edge_ids_json,
                                incoming_edge_ids_json,
                                gate_status,
                                statement_sha256,
                                revision
                            ) VALUES (?,?,?,?,?,?,?,?,?,?,?,?,?,?,?,?,?,?,?,?,?,?,?,?,?,?,?,?,?,?,?,?,?,?,?,?,?,?)
                            """,
                            (
                                snap,
                                rid,
                                c.get("code", ""),
                                c.get("title", ""),
                                c.get("layer", ""),
                                c.get("bucket", ""),
                                c.get("status_detail", ""),
                                c.get("effective_status", ""),
                                c.get("tripartite_classification", ""),
                                c.get("statement", ""),
                                json.dumps(c.get("holds_on", [])),
                                json.dumps(c.get("holds_on_definitions", {})),
                                json.dumps(c.get("defines_terms", [])),
                                json.dumps(c.get("discharged_by", [])),
                                json.dumps(c.get("incoming_dependencies", [])),
                                json.dumps(c.get("outgoing_dependencies", [])),
                                c.get("lean_module"),
                                c.get("lean_file"),
                                json.dumps(c.get("lean_theorems", [])),
                                c.get("lean_receipt"),
                                json.dumps(c.get("rust_checks", [])),
                                json.dumps(c.get("rust_modules", [])),
                                json.dumps(c.get("doc_refs", [])),
                                c.get("verification_mode", "NONE"),
                                c.get("receipt_binding_scope", ""),
                                json.dumps(c.get("counterexamples_and_excluded_scope", [])),
                                line.strip(),
                                tax_obj.primary_subject.key if (tax_obj and tax_obj.primary_subject) else "",
                                tax_obj.primary_subject.code if (tax_obj and tax_obj.primary_subject) else "",
                                tax_obj.claim_role if tax_obj else "",
                                tax_obj.descriptive_slug if tax_obj else "",
                                tax_obj.topic_review if tax_obj else "",
                                json.dumps(all_subjs),
                                json.dumps(c.get("outgoing_edge_ids", [])),
                                json.dumps(c.get("incoming_edge_ids", [])),
                                str(c.get("gate_status", "LEGACY_UNATTESTED")),
                                str(c.get("statement_sha256") or ""),
                                int(c.get("revision", 1)),
                            ),
                        )
                        if tax_obj is not None:
                            for subj in tax_obj.all_subjects():
                                conn.execute(
                                    "INSERT INTO claim_subjects VALUES (?,?,?,?,?,?,?)",
                                    (snap, rid, subj.role, subj.key, subj.system, subj.code, subj.label),
                                )
                        for thm in c.get("lean_theorems", []):
                            conn.execute(
                                "INSERT INTO claim_theorems VALUES (?,?,?,?,?)",
                                (snap, rid, thm, c.get("lean_module"), c.get("lean_file")),
                            )
                        for dep in c.get("incoming_dependencies", []):
                            conn.execute(
                                "INSERT INTO claim_dependencies VALUES (?,?,?,?,?)",
                                (snap, dep["from"], rid, dep["kind"], dep.get("note", "")),
                            )
                        for st in c.get("inference_steps", []):
                            st_ver = st.get("conclusion_version", snap)
                            if st_ver != snap:
                                raise ValueError(
                                    f"Inference step {st.get('step_id')} conclusion_version={st_ver!r} != {snap!r}"
                                )
                            conn.execute(
                                "INSERT INTO inference_steps VALUES (?,?,?,?,?,?,?,?,?)",
                                (
                                    snap,
                                    st["step_id"],
                                    st["conclusion_id"],
                                    st_ver,
                                    st["method"],
                                    st.get("grouping_origin", "structural_dag_inferred"),
                                    json.dumps(st.get("applicable_terms", [])),
                                    st.get("verification_type", ""),
                                    st.get("evidence_receipt"),
                                ),
                            )
                            for pr in st.get("jointly_required_premises", []):
                                pr_ver = pr.get("premise_version", snap)
                                if pr_ver != snap:
                                    raise ValueError(
                                        f"Premise {pr.get('premise_id')} on {st.get('step_id')} has premise_version={pr_ver!r} != {snap!r}"
                                    )
                                conn.execute(
                                    "INSERT INTO step_premises VALUES (?,?,?,?,?,?,?)",
                                    (
                                        snap,
                                        st["step_id"],
                                        pr["premise_id"],
                                        pr_ver,
                                        pr["edge_kind"],
                                        1 if pr.get("is_jointly_required", True) else 0,
                                        pr.get("note", ""),
                                    ),
                                )
                        for ml in c.get("motivation_links", []):
                            conn.execute(
                                "INSERT INTO motivation_links VALUES (?,?,?,?,?,?,?)",
                                (
                                    snap,
                                    ml["from_id"],
                                    ml.get("from_version", snap),
                                    ml["to_id"],
                                    ml.get("to_version", snap),
                                    ml.get("kind", "motivates_bridge"),
                                    ml.get("note", ""),
                                ),
                            )
                        conn.execute(
                            "INSERT INTO fts_cards VALUES (?,?,?,?,?,?,?,?,?)",
                            (
                                snap,
                                rid,
                                c.get("code", ""),
                                c.get("title", ""),
                                c.get("statement", ""),
                                " ".join(c.get("holds_on", [])),
                                " ".join(c.get("lean_theorems", [])),
                                " ".join(c.get("counterexamples_and_excluded_scope", [])),
                                tax_obj.fts_text() if tax_obj is not None else "",
                            ),
                        )
                        cards_count += 1

                sec_count = 0
                with sections_stream_factory() as sections_lines:
                    for line in sections_lines:
                        if not line.strip():
                            continue
                        s = json.loads(line)
                        if s.get("snapshot_revision") != snap:
                            raise ValueError(
                                f"Section {s.get('section_id')} has snapshot_revision={s.get('snapshot_revision')!r} != {snap!r}"
                            )
                        conn.execute(
                            "INSERT INTO sections VALUES (?,?,?,?,?,?,?,?,?,?,?,?,?,?,?,?,?,?,?,?)",
                            (
                                snap,
                                s["section_id"],
                                s["doc_id"],
                                s["source_path"],
                                s["source_blob_sha256"],
                                s["source_category"],
                                s["role"],
                                s["edition"],
                                s["section_status"],
                                json.dumps(s["heading_path"]),
                                s["line_span"][0],
                                s["line_span"][1],
                                json.dumps(s["asserted_claims"]),
                                json.dumps(s["mentioned_claims"]),
                                json.dumps(s["holds_on"]),
                                s["word_count"],
                                s["embedding_text_sha256"],
                                s["record_sha256"],
                                s["text"],
                                line.strip(),
                            ),
                        )
                        sec_count += 1

                chk_count = 0
                with chunks_stream_factory() as chunks_lines:
                    for line in chunks_lines:
                        if not line.strip():
                            continue
                        ck = json.loads(line)
                        if ck.get("snapshot_revision") != snap:
                            raise ValueError(
                                f"Chunk {ck.get('chunk_id')} has snapshot_revision={ck.get('snapshot_revision')!r} != {snap!r}"
                            )
                        conn.execute(
                            "INSERT INTO chunks VALUES (?,?,?,?,?,?,?,?,?,?,?,?,?,?,?,?,?,?,?,?,?,?)",
                            (
                                snap,
                                ck["chunk_id"],
                                ck["parent_section_id"],
                                ck["doc_id"],
                                ck["chunk_ordinal"],
                                ck["total_chunks_in_section"],
                                ck["source_path"],
                                ck["source_blob_sha256"],
                                ck["source_category"],
                                ck["role"],
                                ck["edition"],
                                ck["section_status"],
                                ck["line_span"][0],
                                ck["line_span"][1],
                                json.dumps(ck["asserted_claims"]),
                                json.dumps(ck["mentioned_claims"]),
                                json.dumps(ck["holds_on"]),
                                ck["word_count"],
                                ck["embedding_text_sha256"],
                                ck["record_sha256"],
                                ck["text"],
                                line.strip(),
                            ),
                        )
                        conn.execute(
                            "INSERT INTO fts_chunks VALUES (?,?,?,?,?,?,?,?,?,?,?)",
                            (
                                snap,
                                ck["chunk_id"],
                                ck["parent_section_id"],
                                ck["source_path"],
                                ck["source_category"],
                                ck["edition"],
                                ck["section_status"],
                                " ".join(ck["asserted_claims"]),
                                " ".join(ck["holds_on"]),
                                " > ".join(ck["heading_path"]),
                                ck["text"],
                            ),
                        )
                        chk_count += 1

                man_count = 0
                with manifest_stream_factory() as manifest_lines:
                    for line in manifest_lines:
                        if not line.strip():
                            continue
                        m = json.loads(line)
                        if m.get("snapshot_revision") != snap:
                            raise ValueError(
                                f"Manifest row for {m.get('path')} has snapshot_revision={m.get('snapshot_revision')!r} != {snap!r}"
                            )
                        man_count += 1

                if cards_count != summary.total_result_cards:
                    raise ValueError(
                        f"Result card count mismatch: summary total_result_cards={summary.total_result_cards}, actual={cards_count}"
                    )
                if sec_count != summary.total_exported_sections:
                    raise ValueError(
                        f"Section count mismatch: summary total_exported_sections={summary.total_exported_sections}, actual={sec_count}"
                    )
                if chk_count != summary.total_exported_chunks:
                    raise ValueError(
                        f"Chunk count mismatch: summary total_exported_chunks={summary.total_exported_chunks}, actual={chk_count}"
                    )
                if man_count != summary.manifest_rows:
                    raise ValueError(
                        f"Manifest row count mismatch: summary manifest_rows={summary.manifest_rows}, actual={man_count}"
                    )

                conn.execute(
                    "INSERT INTO snapshots VALUES (?,?,?,?,?)",
                    (snap, summary.declared_input_scope, cards_count, sec_count, chk_count),
                )
        except (ValueError, sqlite3.Error, json.JSONDecodeError) as exc:
            return Err(Refusal(AtlasErrorCode.SNAPSHOT_REVISION_MISMATCH, str(exc)))
        finally:
            conn.close()

        return Ok(
            {
                "db_path": str(self._db_path),
                "snapshot_revision": snap,
                "result_cards_indexed": cards_count,
                "sections_indexed": sec_count,
                "chunks_indexed": chk_count,
            }
        )

    def resolve_snapshot(self, requested: str | None = None) -> Result[str, Refusal]:
        with closing(self._connect()) as conn:
            return resolve_snapshot_on_conn(conn, requested)

    def _get_result_on_conn(
        self, conn: sqlite3.Connection, identifier: str, snap: str, follow_discharge: bool
    ) -> dict[str, Any]:
        row = conn.execute(
            "SELECT card_json FROM result_cards WHERE snapshot_revision = ? AND UPPER(result_id) = UPPER(?)",
            (snap, identifier.strip()),
        ).fetchone()
        matched_via = "result_id"
        if not row:
            row = conn.execute(
                "SELECT card_json FROM result_cards WHERE snapshot_revision = ? AND UPPER(code) = UPPER(?)",
                (snap, identifier.strip()),
            ).fetchone()
            matched_via = "code"
        if not row:
            trows = conn.execute(
                "SELECT result_id FROM claim_theorems WHERE snapshot_revision = ? AND theorem_name = ?",
                (snap, identifier.strip()),
            ).fetchall()
            if trows:
                rids = [r[0] for r in trows]
                row = conn.execute(
                    "SELECT card_json FROM result_cards WHERE snapshot_revision = ? AND result_id = ?",
                    (snap, rids[0]),
                ).fetchone()
                matched_via = f"lean_theorem ({identifier} -> {', '.join(rids)})"
        if not row:
            srows = conn.execute(
                """
                SELECT result_id, card_json
                FROM result_cards
                WHERE snapshot_revision = ? AND descriptive_slug != '' AND LOWER(descriptive_slug) = LOWER(?)
                ORDER BY CASE WHEN bucket = 'DERIVED' THEN 0 ELSE 1 END, result_id
                """,
                (snap, identifier.strip()),
            ).fetchall()
            if srows:
                rids = [r[0] for r in srows]
                row = (srows[0][1],)
                matched_via = (
                    f"descriptive_slug ({identifier})"
                    if len(rids) == 1
                    else f"descriptive_slug ({identifier} -> {', '.join(rids)})"
                )
        if not row:
            return {"found": False, "query": identifier, "snapshot_revision": snap}

        card = json.loads(row[0])
        discharging_cards = []
        if follow_discharge and card.get("discharged_by"):
            for did in card["discharged_by"]:
                drow = conn.execute(
                    "SELECT card_json FROM result_cards WHERE snapshot_revision = ? AND result_id = ?",
                    (snap, did),
                ).fetchone()
                if drow:
                    discharging_cards.append(json.loads(drow[0]))
        return {
            "found": True,
            "matched_via": matched_via,
            "snapshot_revision": snap,
            "result_card": card,
            "discharging_results": discharging_cards,
        }

    def get_result(
        self, identifier: str, snapshot: str | None = None, follow_discharge: bool = True
    ) -> Result[dict[str, Any], Refusal]:
        with closing(self._connect()) as conn:
            snap_res = resolve_snapshot_on_conn(conn, snapshot)
            if snap_res.is_err:
                return Err(snap_res.unwrap_err())
            return Ok(self._get_result_on_conn(conn, identifier, snap_res.unwrap(), follow_discharge))

    def get_card_by_id(self, snapshot: str, result_id: str) -> Result[dict[str, Any] | None, Refusal]:
        with closing(self._connect()) as conn:
            row = conn.execute(
                "SELECT card_json FROM result_cards WHERE snapshot_revision = ? AND result_id = ?",
                (snapshot, result_id),
            ).fetchone()
            return Ok(json.loads(row[0]) if row else None)

    def get_section_by_id(self, snapshot: str, section_id: str) -> Result[dict[str, Any] | None, Refusal]:
        with closing(self._connect()) as conn:
            row = conn.execute(
                "SELECT section_json FROM sections WHERE snapshot_revision = ? AND section_id = ?",
                (snapshot, section_id),
            ).fetchone()
            return Ok(json.loads(row[0]) if row else None)

    def get_dependencies(
        self, result_id: str, depth: int = 2, snapshot: str | None = None
    ) -> Result[dict[str, Any], Refusal]:
        with closing(self._connect()) as conn:
            snap_res = resolve_snapshot_on_conn(conn, snapshot)
            if snap_res.is_err:
                return Err(snap_res.unwrap_err())
            snap = snap_res.unwrap()

            visited = {result_id.upper()}
            frontier = [result_id.upper()]
            edges_traversed: list[dict[str, Any]] = []
            cards_found: dict[str, dict[str, Any]] = {}

            for _ in range(depth):
                next_frontier: list[str] = []
                for cur in frontier:
                    row = conn.execute(
                        "SELECT card_json FROM result_cards WHERE snapshot_revision = ? AND UPPER(result_id) = ?",
                        (snap, cur),
                    ).fetchone()
                    if not row:
                        continue
                    c = json.loads(row[0])
                    node_info: dict[str, Any] = {
                        "result_id": c["result_id"],
                        "title": c["title"],
                        "bucket": c["bucket"],
                        "status_detail": c["status_detail"],
                        "effective_status": c["effective_status"],
                        "holds_on": c["holds_on"],
                        "discharged_by": c["discharged_by"],
                    }
                    if c.get("primary_subject_code"):
                        node_info["primary_subject_code"] = c["primary_subject_code"]
                    if c.get("descriptive_slug"):
                        node_info["descriptive_slug"] = c["descriptive_slug"]
                    cards_found[c["result_id"]] = node_info
                    for d in c.get("discharged_by", []):
                        edges_traversed.append({"from": d, "to": c["result_id"], "kind": "discharges"})
                        if d.upper() not in visited:
                            visited.add(d.upper())
                            next_frontier.append(d.upper())
                    for inc in c.get("incoming_dependencies", []):
                        u = inc["from"]
                        edges_traversed.append(
                            {
                                "from": u,
                                "to": c["result_id"],
                                "kind": inc["kind"],
                                "note": inc.get("note", ""),
                            }
                        )
                        if u.upper() not in visited:
                            visited.add(u.upper())
                            next_frontier.append(u.upper())
                frontier = next_frontier

            for cur in frontier:
                row = conn.execute(
                    "SELECT card_json FROM result_cards WHERE snapshot_revision = ? AND UPPER(result_id) = ?",
                    (snap, cur),
                ).fetchone()
                if row:
                    c = json.loads(row[0])
                    node_info: dict[str, Any] = {
                        "result_id": c["result_id"],
                        "title": c["title"],
                        "bucket": c["bucket"],
                        "status_detail": c["status_detail"],
                        "effective_status": c["effective_status"],
                        "holds_on": c["holds_on"],
                        "discharged_by": c["discharged_by"],
                    }
                    if c.get("primary_subject_code"):
                        node_info["primary_subject_code"] = c["primary_subject_code"]
                    if c.get("descriptive_slug"):
                        node_info["descriptive_slug"] = c["descriptive_slug"]
                    cards_found[c["result_id"]] = node_info

            return Ok(
                {
                    "root_result_id": result_id,
                    "snapshot_revision": snap,
                    "depth": depth,
                    "nodes": cards_found,
                    "edges": edges_traversed,
                }
            )

    def iter_result_cards(self, snapshot: str | None = None) -> Result[tuple[str, list[dict[str, Any]]], Refusal]:
        with closing(self._connect()) as conn:
            conn.execute("BEGIN")
            snap_res = resolve_snapshot_on_conn(conn, snapshot)
            if snap_res.is_err:
                return Err(snap_res.unwrap_err())
            snap = snap_res.unwrap()
            rows = conn.execute(
                "SELECT card_json FROM result_cards WHERE snapshot_revision = ? ORDER BY result_id",
                (snap,),
            ).fetchall()
            return Ok((snap, [json.loads(raw) for (raw,) in rows]))

    def get_active_embedding_hashes(
        self, previous: str, current: str | None = None
    ) -> Result[tuple[str, str, set[str], list[tuple[str, str]]], Refusal]:
        query = """
            SELECT embedding_text_sha256, min(record_id) FROM (
                SELECT embedding_text_sha256, section_id AS record_id FROM sections
                WHERE snapshot_revision = ? AND edition = 'active_codex' AND role != 'generated_index'
                UNION ALL
                SELECT embedding_text_sha256, chunk_id AS record_id FROM chunks
                WHERE snapshot_revision = ? AND edition = 'active_codex' AND role != 'generated_index'
            ) GROUP BY embedding_text_sha256 ORDER BY embedding_text_sha256
        """
        with closing(self._connect()) as conn:
            conn.execute("BEGIN")
            b_res = resolve_snapshot_on_conn(conn, previous)
            if b_res.is_err:
                return Err(b_res.unwrap_err())
            a_res = resolve_snapshot_on_conn(conn, current)
            if a_res.is_err:
                return Err(a_res.unwrap_err())
            before, after = b_res.unwrap(), a_res.unwrap()
            known = {row[0] for row in conn.execute(query, (before, before))}
            after_pairs = [(d, rid) for d, rid in conn.execute(query, (after, after))]
            return Ok((before, after, known, after_pairs))

    def get_active_claim_sections(
        self, snapshot: str | None, source_path: str
    ) -> Result[tuple[str, list[tuple[str, str, int, int, str]]], Refusal]:
        with closing(self._connect()) as conn:
            snap_res = resolve_snapshot_on_conn(conn, snapshot)
            if snap_res.is_err:
                return Err(snap_res.unwrap_err())
            snap = snap_res.unwrap()
            rows = conn.execute(
                """
                SELECT asserted_claims_json, heading_path_json, line_start, line_end, source_blob_sha256
                FROM sections WHERE snapshot_revision = ? AND source_path = ?
                AND edition = 'active_codex' AND role = 'derivation_text'
                ORDER BY line_start
                """,
                (snap, source_path),
            ).fetchall()
            return Ok((snap, rows))

    def search(
        self,
        query: str,
        limit: int = 10,
        snapshot: str | None = None,
        include_historical: bool = False,
        subject: str | None = None,
    ) -> Result[dict[str, Any], Refusal]:
        with closing(self._connect()) as conn:
            snap_res = resolve_snapshot_on_conn(conn, snapshot)
            if snap_res.is_err:
                return Err(snap_res.unwrap_err())
            snap = snap_res.unwrap()

            allowed_rids: set[str] | None = None
            allowed_cards_by_rid: dict[str, dict[str, Any]] = {}
            if subject and subject.strip():
                allowed_rids = set()
                for rid_val, raw_c in conn.execute(
                    "SELECT result_id, card_json FROM result_cards WHERE snapshot_revision = ? ORDER BY result_id",
                    (snap,),
                ).fetchall():
                    c_parsed = json.loads(raw_c)
                    if ResultCard.from_dict(c_parsed).matches_subject(subject):
                        allowed_rids.add(rid_val)
                        allowed_cards_by_rid[rid_val] = c_parsed

            exact_matches: list[dict[str, Any]] = []
            cand_tokens = re.findall(r"\b(?:DER|OWE|TFQ|IMG)[-_][0-9]{1,5}\b|\b[A-Za-z0-9_]{4,}\b", query)
            for slug_tok in re.findall(r"\b[a-z0-9]+(?:-[a-z0-9]+)+\b", query.lower()):
                if not re.match(r"^(?:der|owe|tfq|img)-[0-9]{1,5}$", slug_tok):
                    cand_tokens.append(slug_tok)
            seen_exact: set[str] = set()
            for tok in cand_tokens:
                norm_tok = tok.replace("_", "-") if re.match(r"^(?:DER|OWE|TFQ|IMG)_", tok, re.IGNORECASE) else tok
                res = self._get_result_on_conn(conn, norm_tok, snap, follow_discharge=True)
                if res.get("found"):
                    rid = res["result_card"]["result_id"]
                    if allowed_rids is not None and rid not in allowed_rids:
                        continue
                    if rid not in seen_exact:
                        seen_exact.add(rid)
                        exact_matches.append(res)

            fts_q = sanitize_fts_query(query)

            def _format_card_hit(c: dict[str, Any], score: float) -> dict[str, Any]:
                hit: dict[str, Any] = {
                    "result_id": c["result_id"],
                    "bm25_score": score,
                    "code": c["code"],
                    "title": c["title"],
                    "bucket": c["bucket"],
                    "status_detail": c["status_detail"],
                    "effective_status": c["effective_status"],
                    "verification_types": c.get("verification_types", []),
                    "holds_on": c["holds_on"],
                    "discharged_by": c["discharged_by"],
                    "statement": c["statement"],
                    "lean_theorems": c["lean_theorems"][:10],
                    "rust_checks": c["rust_checks"],
                }
                if isinstance(c.get("subject_taxonomy"), dict):
                    hit["subject_taxonomy"] = SubjectClassification.from_dict(c["subject_taxonomy"]).compact_dict()
                return hit

            card_hits: list[dict[str, Any]] = []
            if limit > 0:
                if allowed_rids is not None:
                    if allowed_rids and fts_q == '""':
                        for rid in sorted(allowed_rids)[:limit]:
                            card_hits.append(_format_card_hit(allowed_cards_by_rid[rid], 0.0))
                    elif allowed_rids and fts_q != '""':
                        cursor_cards = conn.execute(
                            """
                            SELECT result_id, bm25(fts_cards) AS score
                            FROM fts_cards
                            WHERE snapshot_revision = ? AND fts_cards MATCH ?
                            ORDER BY score ASC
                            """,
                            (snap, fts_q),
                        )
                        for rid, score in cursor_cards:
                            if rid not in allowed_rids:
                                continue
                            card_hits.append(_format_card_hit(allowed_cards_by_rid[rid], score))
                            if len(card_hits) >= limit:
                                break
                elif fts_q != '""':
                    for rid, score in conn.execute(
                        """
                        SELECT result_id, bm25(fts_cards) AS score
                        FROM fts_cards
                        WHERE snapshot_revision = ? AND fts_cards MATCH ?
                        ORDER BY score ASC
                        LIMIT ?
                        """,
                        (snap, fts_q, limit),
                    ).fetchall():
                        crow = conn.execute(
                            "SELECT card_json FROM result_cards WHERE snapshot_revision = ? AND result_id = ?",
                            (snap, rid),
                        ).fetchone()
                        if crow:
                            card_hits.append(_format_card_hit(json.loads(crow[0]), score))

            chunk_hits: list[dict[str, Any]] = []
            seen_chunk_shas: set[str] = set()
            inc_hist_flag = 1 if include_historical else 0
            if limit > 0 and fts_q != '""' and (allowed_rids is None or bool(allowed_rids)):
                cursor = conn.execute(
                    """
                    SELECT
                        fts_chunks.chunk_id,
                        bm25(fts_chunks) AS score,
                        chunks.chunk_json,
                        chunks.embedding_text_sha256
                    FROM fts_chunks
                    JOIN chunks
                      ON chunks.snapshot_revision = fts_chunks.snapshot_revision
                     AND chunks.chunk_id = fts_chunks.chunk_id
                    WHERE fts_chunks.snapshot_revision = ?
                      AND fts_chunks MATCH ?
                      AND chunks.role != 'generated_index'
                      AND (? = 1 OR chunks.edition NOT IN ('tfqm_pinned', 'archive_snapshot', 'recovered_source'))
                    ORDER BY score ASC
                    """,
                    (snap, fts_q, inc_hist_flag),
                )
                for _, score, cjson, emb_sha in cursor:
                    if emb_sha in seen_chunk_shas:
                        continue
                    ck = json.loads(cjson)
                    if allowed_rids is not None and not any(cid in allowed_rids for cid in ck.get("asserted_claims", [])):
                        continue
                    seen_chunk_shas.add(emb_sha)
                    chunk_hits.append(
                        {
                            "chunk_id": ck["chunk_id"],
                            "parent_section_id": ck["parent_section_id"],
                            "bm25_score": score,
                            "source_path": ck["source_path"],
                            "line_span": ck["line_span"],
                            "source_blob_sha256": ck.get("source_blob_sha256"),
                            "source_category": ck["source_category"],
                            "edition": ck["edition"],
                            "role": ck["role"],
                            "section_status": ck["section_status"],
                            "asserted_claims": ck["asserted_claims"],
                            "holds_on": ck["holds_on"],
                            "claims_by_id": ck["claims_by_id"],
                            "word_count": ck["word_count"],
                            "embedding_text_sha256": ck["embedding_text_sha256"],
                            "text": ck["text"],
                        }
                    )
                    if len(chunk_hits) >= limit:
                        break

            out: dict[str, Any] = {
                "query": query,
                "fts_query": fts_q,
                "snapshot_revision": snap,
                "include_historical": include_historical,
                "exact_matches": exact_matches,
                "result_card_hits": card_hits[:limit],
                "chunk_hits": chunk_hits[:limit],
            }
            if subject is not None:
                out["subject_filter"] = subject
            return Ok(out)

    def resolve_bundle_and_replace(
        self,
        validate_fn: Callable[[], Result[Any, Refusal]],
        stream_fn: Callable[[Any, Callable[[Iterable[str], Iterable[str], Iterable[str], Iterable[str]], Result[dict[str, Any], Refusal]]], Result[dict[str, Any], Refusal]],
    ) -> Result[dict[str, Any], Refusal]:
        val_res = validate_fn()
        if val_res.is_err:
            return Err(val_res.unwrap_err())
        bundle = val_res.unwrap()
        return stream_fn(
            bundle,
            lambda cards, secs, chks, mans: self.replace_snapshot(bundle.summary, cards, secs, chks, mans),
        )

    def upsert_dag_v2_snapshot(
        self,
        snapshot_revision: str,
        subject_systems: Iterable[dict[str, Any]],
        edges: Iterable[dict[str, Any]],
        terms_docs: Iterable[dict[str, Any]],
        locators: Iterable[dict[str, Any]],
        gate_receipts: Iterable[dict[str, Any]],
        storage_objects: Iterable[dict[str, Any]],
    ) -> Result[dict[str, Any], Refusal]:
        self._db_path.parent.mkdir(parents=True, exist_ok=True)
        conn = self._connect()
        init_db(conn)
        counts = {
            "subject_systems": 0,
            "edges": 0,
            "terms_docs": 0,
            "locators": 0,
            "gate_receipts": 0,
            "storage_objects": 0,
        }
        try:
            with conn:
                for tbl in ("edge_transitions", "edge_terms_docs", "artifact_locators", "gate_receipts"):
                    conn.execute(f"DELETE FROM {tbl} WHERE snapshot_revision = ?", (snapshot_revision,))
                for sys_row in subject_systems:
                    conn.execute(
                        """
                        INSERT OR REPLACE INTO subject_systems
                        (system, domain, label, url, code_pattern, cross_domain_default_edge)
                        VALUES (?,?,?,?,?,?)
                        """,
                        (
                            sys_row["system"],
                            sys_row["domain"],
                            sys_row["label"],
                            sys_row.get("url"),
                            sys_row.get("code_pattern"),
                            sys_row.get("cross_domain_default_edge", "motivates_bridge"),
                        ),
                    )
                    counts["subject_systems"] += 1
                for e in edges:
                    conn.execute(
                        """
                        INSERT OR REPLACE INTO edge_transitions
                        (snapshot_revision, edge_id, from_id, to_id, kind, is_deductive,
                         premise_group_ids_json, terms_applied_json, gate_status,
                         gate_receipt_sha256, note, note_sha256)
                        VALUES (?,?,?,?,?,?,?,?,?,?,?,?)
                        """,
                        (
                            snapshot_revision,
                            e["edge_id"],
                            e["from_id"],
                            e["to_id"],
                            e["kind"],
                            1 if e.get("is_deductive", e["kind"] != "motivates_bridge") else 0,
                            json.dumps(e.get("premise_group_ids", [])),
                            json.dumps(e.get("terms_applied", [])),
                            e.get("gate_status", "LEGACY_UNATTESTED"),
                            e.get("gate_receipt_sha256"),
                            e.get("note", ""),
                            e.get("note_sha256"),
                        ),
                    )
                    counts["edges"] += 1
                for d in terms_docs:
                    conn.execute(
                        """
                        INSERT OR REPLACE INTO edge_terms_docs
                        (snapshot_revision, edge_id, doc_id, title, rule_ids_json,
                         terms_applied_json, rationale, countermodels_json,
                         witness_locators_json, approval_status, doc_sha256, reviewer_ref)
                        VALUES (?,?,?,?,?,?,?,?,?,?,?,?)
                        """,
                        (
                            snapshot_revision,
                            d["edge_id"],
                            d["doc_id"],
                            d["title"],
                            json.dumps(d.get("rule_ids", [])),
                            json.dumps(d.get("terms_applied", [])),
                            d["rationale"],
                            json.dumps(d.get("countermodels_and_excluded_scope", [])),
                            json.dumps(d.get("witness_locators", [])),
                            d.get("approval_status", "PENDING"),
                            d["doc_sha256"],
                            d.get("reviewer_ref"),
                        ),
                    )
                    counts["terms_docs"] += 1
                for loc in locators:
                    conn.execute(
                        """
                        INSERT OR REPLACE INTO artifact_locators
                        (snapshot_revision, target_kind, target_id, locator_ordinal, kind, role,
                         locator_payload_json, health_status, content_sha256, is_truncated,
                         body_omitted, head_excerpt, byte_size, storage_key)
                        VALUES (?,?,?,?,?,?,?,?,?,?,?,?,?,?)
                        """,
                        (
                            snapshot_revision,
                            loc["target_kind"],
                            loc["target_id"],
                            int(loc["locator_ordinal"]),
                            loc["kind"],
                            loc["role"],
                            json.dumps(loc.get("locator_payload", {})),
                            loc.get("health_status", "UNVERIFIED_EXTERNAL"),
                            loc.get("content_sha256"),
                            1 if loc.get("is_truncated") else 0,
                            1 if loc.get("body_omitted") else 0,
                            loc.get("head_excerpt"),
                            loc.get("byte_size"),
                            loc.get("storage_key"),
                        ),
                    )
                    counts["locators"] += 1
                for rec in gate_receipts:
                    conn.execute(
                        """
                        INSERT OR REPLACE INTO gate_receipts
                        (snapshot_revision, target_kind, target_id, schema_version,
                         status, mode, checks_json, receipt_sha256, evaluated_at_utc)
                        VALUES (?,?,?,?,?,?,?,?,?)
                        """,
                        (
                            snapshot_revision,
                            rec["target_kind"],
                            rec["target_id"],
                            rec["schema_version"],
                            rec["status"],
                            rec.get("mode"),
                            json.dumps(rec.get("checks", [])),
                            rec["receipt_sha256"],
                            rec["evaluated_at_utc"],
                        ),
                    )
                    counts["gate_receipts"] += 1
                for sto in storage_objects:
                    conn.execute(
                        """
                        INSERT OR REPLACE INTO storage_objects_meta
                        (object_sha256, storage_key, original_path, media_type, size_bytes,
                         source_category, body_omitted, is_truncated, head_excerpt, head_excerpt_bytes)
                        VALUES (?,?,?,?,?,?,?,?,?,?)
                        """,
                        (
                            sto["object_sha256"],
                            sto["storage_key"],
                            sto["original_path"],
                            sto.get("media_type", "text/plain"),
                            int(sto["size_bytes"]),
                            sto.get("source_category", "dag_v2_locator"),
                            1 if sto.get("body_omitted") else 0,
                            1 if sto.get("is_truncated") else 0,
                            sto.get("head_excerpt"),
                            int(sto.get("head_excerpt_bytes", 0)),
                        ),
                    )
                    counts["storage_objects"] += 1
        except (KeyError, sqlite3.Error, ValueError) as exc:
            return Err(Refusal(AtlasErrorCode.STORAGE_ERROR, str(exc)))
        finally:
            conn.close()
        return Ok(counts)

    def get_edge(self, edge_id: str, snapshot: str | None = None) -> Result[dict[str, Any] | None, Refusal]:
        with closing(self._connect()) as conn:
            snap_res = resolve_snapshot_on_conn(conn, snapshot)
            if snap_res.is_err:
                return Err(snap_res.unwrap_err())
            snap = snap_res.unwrap()
            row = conn.execute(
                """
                SELECT edge_id, from_id, to_id, kind, is_deductive, premise_group_ids_json,
                       terms_applied_json, gate_status, gate_receipt_sha256, note, note_sha256
                FROM edge_transitions
                WHERE snapshot_revision = ? AND edge_id = ?
                """,
                (snap, edge_id),
            ).fetchone()
            if not row:
                return Ok(None)
            docs = conn.execute(
                """
                SELECT doc_id, title, rule_ids_json, terms_applied_json, rationale,
                       countermodels_json, witness_locators_json, approval_status, doc_sha256, reviewer_ref
                FROM edge_terms_docs
                WHERE snapshot_revision = ? AND edge_id = ?
                ORDER BY doc_id ASC
                """,
                (snap, edge_id),
            ).fetchall()
            return Ok(
                {
                    "snapshot_revision": snap,
                    "edge_id": row[0],
                    "from_id": row[1],
                    "to_id": row[2],
                    "kind": row[3],
                    "is_deductive": bool(row[4]),
                    "premise_group_ids": json.loads(row[5]),
                    "terms_applied": json.loads(row[6]),
                    "gate_status": row[7],
                    "gate_receipt_sha256": row[8],
                    "note": row[9],
                    "note_sha256": row[10],
                    "edge_terms_docs": [
                        {
                            "doc_id": d[0],
                            "title": d[1],
                            "rule_ids": json.loads(d[2]),
                            "terms_applied": json.loads(d[3]),
                            "rationale": d[4],
                            "countermodels_and_excluded_scope": json.loads(d[5]),
                            "witness_locators": json.loads(d[6]),
                            "approval_status": d[7],
                            "doc_sha256": d[8],
                            "reviewer_ref": d[9],
                        }
                        for d in docs
                    ],
                }
            )

    def list_node_edges(
        self,
        node_id: str,
        snapshot: str | None = None,
        include_non_deductive: bool = True,
    ) -> Result[dict[str, Any], Refusal]:
        with closing(self._connect()) as conn:
            snap_res = resolve_snapshot_on_conn(conn, snapshot)
            if snap_res.is_err:
                return Err(snap_res.unwrap_err())
            snap = snap_res.unwrap()
            clause = "" if include_non_deductive else "AND is_deductive = 1"
            out_rows = conn.execute(
                f"""
                SELECT edge_id, from_id, to_id, kind, is_deductive, terms_applied_json, gate_status, note
                FROM edge_transitions
                WHERE snapshot_revision = ? AND from_id = ? {clause}
                ORDER BY edge_id ASC
                """,
                (snap, node_id),
            ).fetchall()
            in_rows = conn.execute(
                f"""
                SELECT edge_id, from_id, to_id, kind, is_deductive, terms_applied_json, gate_status, note
                FROM edge_transitions
                WHERE snapshot_revision = ? AND to_id = ? {clause}
                ORDER BY edge_id ASC
                """,
                (snap, node_id),
            ).fetchall()

            def _fmt(r: tuple[Any, ...]) -> dict[str, Any]:
                return {
                    "edge_id": r[0],
                    "from_id": r[1],
                    "to_id": r[2],
                    "kind": r[3],
                    "is_deductive": bool(r[4]),
                    "terms_applied": json.loads(r[5]),
                    "gate_status": r[6],
                    "note": r[7],
                }

            return Ok(
                {
                    "snapshot_revision": snap,
                    "node_id": node_id,
                    "outgoing": [_fmt(r) for r in out_rows],
                    "incoming": [_fmt(r) for r in in_rows],
                }
            )

    def get_artifact_locators(
        self,
        target_id: str,
        target_kind: str = "node",
        snapshot: str | None = None,
    ) -> Result[list[dict[str, Any]], Refusal]:
        with closing(self._connect()) as conn:
            snap_res = resolve_snapshot_on_conn(conn, snapshot)
            if snap_res.is_err:
                return Err(snap_res.unwrap_err())
            snap = snap_res.unwrap()
            rows = conn.execute(
                """
                SELECT locator_ordinal, kind, role, locator_payload_json, health_status,
                       content_sha256, is_truncated, body_omitted, head_excerpt, byte_size, storage_key
                FROM artifact_locators
                WHERE snapshot_revision = ? AND target_kind = ? AND target_id = ?
                ORDER BY locator_ordinal ASC
                """,
                (snap, target_kind, target_id),
            ).fetchall()
            return Ok(
                [
                    {
                        "locator_ordinal": r[0],
                        "kind": r[1],
                        "role": r[2],
                        "locator_payload": json.loads(r[3]),
                        "health_status": r[4],
                        "content_sha256": r[5],
                        "is_truncated": bool(r[6]),
                        "body_omitted": bool(r[7]),
                        "head_excerpt": r[8],
                        "byte_size": r[9],
                        "storage_key": r[10],
                    }
                    for r in rows
                ]
            )

    def get_gate_receipt(
        self,
        target_id: str,
        target_kind: str = "node",
        snapshot: str | None = None,
    ) -> Result[dict[str, Any] | None, Refusal]:
        with closing(self._connect()) as conn:
            snap_res = resolve_snapshot_on_conn(conn, snapshot)
            if snap_res.is_err:
                return Err(snap_res.unwrap_err())
            snap = snap_res.unwrap()
            row = conn.execute(
                """
                SELECT schema_version, status, mode, checks_json, receipt_sha256, evaluated_at_utc
                FROM gate_receipts
                WHERE snapshot_revision = ? AND target_kind = ? AND target_id = ?
                """,
                (snap, target_kind, target_id),
            ).fetchone()
            if not row:
                return Ok(None)
            return Ok(
                {
                    "snapshot_revision": snap,
                    "target_kind": target_kind,
                    "target_id": target_id,
                    "schema_version": row[0],
                    "status": row[1],
                    "mode": row[2],
                    "checks": json.loads(row[3]),
                    "receipt_sha256": row[4],
                    "evaluated_at_utc": row[5],
                }
            )

    def list_subject_systems(self) -> Result[list[dict[str, Any]], Refusal]:
        with closing(self._connect()) as conn:
            init_db(conn)
            rows = conn.execute(
                "SELECT system, domain, label, url, code_pattern, cross_domain_default_edge FROM subject_systems ORDER BY system ASC"
            ).fetchall()
            return Ok(
                [
                    {
                        "system": r[0],
                        "domain": r[1],
                        "label": r[2],
                        "url": r[3],
                        "code_pattern": r[4],
                        "cross_domain_default_edge": r[5],
                    }
                    for r in rows
                ]
            )
