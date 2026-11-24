"""SQLite + FTS5 implementation of ResearchMemoryStorePort."""

from __future__ import annotations

from contextlib import AbstractContextManager, closing
import json
from pathlib import Path
import re
import sqlite3
from typing import Any, Callable, Iterable

from apps.codex_search.atlas.domain.models import ExportSummary, SnapshotRevision
from apps.codex_search.atlas.domain.rop import AtlasErrorCode, Err, Ok, Refusal, Result
from apps.codex_search.atlas.domain.services import sanitize_fts_query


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
            PRIMARY KEY (snapshot_revision, result_id)
        );

        CREATE INDEX IF NOT EXISTS idx_cards_result_id ON result_cards(result_id);
        CREATE INDEX IF NOT EXISTS idx_cards_code ON result_cards(code);
        CREATE INDEX IF NOT EXISTS idx_cards_lean_module ON result_cards(lean_module);
        CREATE INDEX IF NOT EXISTS idx_cards_effective_status ON result_cards(effective_status);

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
            counterexamples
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
        """
    )
    cols = [r[1] for r in conn.execute("PRAGMA table_info(inference_steps)").fetchall()]
    if "grouping_origin" not in cols:
        conn.execute("ALTER TABLE inference_steps ADD COLUMN grouping_origin TEXT DEFAULT 'structural_dag_inferred'")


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
                        conn.execute(
                            "INSERT INTO result_cards VALUES (?,?,?,?,?,?,?,?,?,?,?,?,?,?,?,?,?,?,?,?,?,?,?,?,?,?,?)",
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
                            ),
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
                            "INSERT INTO fts_cards VALUES (?,?,?,?,?,?,?,?)",
                            (
                                snap,
                                rid,
                                c.get("code", ""),
                                c.get("title", ""),
                                c.get("statement", ""),
                                " ".join(c.get("holds_on", [])),
                                " ".join(c.get("lean_theorems", [])),
                                " ".join(c.get("counterexamples_and_excluded_scope", [])),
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
                    cards_found[c["result_id"]] = {
                        "result_id": c["result_id"],
                        "title": c["title"],
                        "bucket": c["bucket"],
                        "status_detail": c["status_detail"],
                        "effective_status": c["effective_status"],
                        "holds_on": c["holds_on"],
                        "discharged_by": c["discharged_by"],
                    }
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
                    cards_found[c["result_id"]] = {
                        "result_id": c["result_id"],
                        "title": c["title"],
                        "bucket": c["bucket"],
                        "status_detail": c["status_detail"],
                        "effective_status": c["effective_status"],
                        "holds_on": c["holds_on"],
                        "discharged_by": c["discharged_by"],
                    }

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
    ) -> Result[dict[str, Any], Refusal]:
        with closing(self._connect()) as conn:
            snap_res = resolve_snapshot_on_conn(conn, snapshot)
            if snap_res.is_err:
                return Err(snap_res.unwrap_err())
            snap = snap_res.unwrap()

            exact_matches: list[dict[str, Any]] = []
            cand_tokens = re.findall(r"\b(?:DER|OWE|TFQ|IMG)[-_][0-9]{1,5}\b|\b[A-Za-z0-9_]{4,}\b", query)
            seen_exact: set[str] = set()
            for tok in cand_tokens:
                norm_tok = tok.replace("_", "-") if re.match(r"^(?:DER|OWE|TFQ|IMG)_", tok, re.IGNORECASE) else tok
                res = self._get_result_on_conn(conn, norm_tok, snap, follow_discharge=True)
                if res.get("found"):
                    rid = res["result_card"]["result_id"]
                    if rid not in seen_exact:
                        seen_exact.add(rid)
                        exact_matches.append(res)

            fts_q = sanitize_fts_query(query)

            card_hits: list[dict[str, Any]] = []
            for row in conn.execute(
                """
                SELECT result_id, bm25(fts_cards) AS score
                FROM fts_cards
                WHERE snapshot_revision = ? AND fts_cards MATCH ?
                ORDER BY score ASC
                LIMIT ?
                """,
                (snap, fts_q, limit * 2),
            ).fetchall():
                rid, score = row
                crow = conn.execute(
                    "SELECT card_json FROM result_cards WHERE snapshot_revision = ? AND result_id = ?",
                    (snap, rid),
                ).fetchone()
                if crow:
                    c = json.loads(crow[0])
                    card_hits.append(
                        {
                            "result_id": rid,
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
                    )

            chunk_hits: list[dict[str, Any]] = []
            seen_chunk_shas: set[str] = set()
            inc_hist_flag = 1 if include_historical else 0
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
                seen_chunk_shas.add(emb_sha)
                ck = json.loads(cjson)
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

            return Ok(
                {
                    "query": query,
                    "fts_query": fts_q,
                    "snapshot_revision": snap,
                    "include_historical": include_historical,
                    "exact_matches": exact_matches,
                    "result_card_hits": card_hits[:limit],
                    "chunk_hits": chunk_hits[:limit],
                }
            )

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
