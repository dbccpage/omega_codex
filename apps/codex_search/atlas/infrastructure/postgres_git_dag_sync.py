"""Transactional, bounded PostgreSQL projection of one committed DAG edition."""

from __future__ import annotations

import hashlib
import json
from collections import Counter
from collections.abc import Iterable
from datetime import UTC, datetime
from itertools import chain
from pathlib import Path
from typing import Any

import psycopg
from psycopg import sql
from psycopg.types.json import Jsonb
from sqlalchemy import create_engine
from sqlalchemy.orm import sessionmaker
from sqlalchemy.pool import NullPool

from apps.codex_search.atlas.domain.models import EdgeTransitionV2
from apps.codex_search.atlas.domain.services import (
    compute_claim_content_sha256,
    split_section_into_bounded_chunks,
)
from apps.codex_search.atlas.infrastructure.git_dag_projection import (
    INPUT_SCOPE,
    PROJECTION_VERSION,
    canonical_bytes,
    committed_dag,
    sha256,
)
from apps.codex_studio.backend.domain.models.corpus import AtlasFileDescriptor
from apps.codex_studio.backend.domain.models.relvars import Sha256Digest
from apps.codex_studio.backend.domain.services.corpus_mapper import (
    build_corpus_snapshot,
)
from apps.codex_studio.backend.infrastructure.filesystem.corpus_reader import (
    _EXT_TO_MEDIA,
)
from apps.codex_studio.backend.infrastructure.persistence.ingest_repository import (
    PostgresCorpusIngestRepository,
)

SCHEMA = Path(__file__).resolve().parents[1] / "postgres_dag_sync_schema.sql"
JSON_COLUMNS = {
    "card_json",
    "packet_context",
    "human_review_record",
    "evidence_state",
    "subject_taxonomy",
    "section_json",
    "locator_payload",
    "witness_locators",
    "checks",
}
# Complete revision scans here verify immutable publication seals. They are not
# interactive search queries, and intentionally inspect every row of that edition.
SEALED_TABLES = {
    "claim_versions": ("claim_version", "claim_id"),
    "term_versions": ("term_version", "term_id"),
    "claim_subjects": ("claim_version", "claim_id,subject_role,subject_key"),
    "claim_version_terms": ("claim_version", "claim_id,term_id,term_role"),
    "inference_steps": ("conclusion_version", "step_id"),
    "step_premises": ("conclusion_version", "step_id,premise_claim_id,edge_kind"),
    "motivation_links": ("to_version", "from_claim_id,to_claim_id,link_kind"),
    "evidence_links": ("claim_version", "evidence_id"),
    "verification_runs": ("claim_version", "run_id"),
    "claim_sections": ("snapshot_revision", "section_id"),
    "retrieval_chunks": ("snapshot_revision", "chunk_id"),
    "edge_transitions": ("snapshot_revision", "edge_id"),
    "edge_terms_docs": ("snapshot_revision", "doc_id,edge_id"),
    "artifact_locators": ("snapshot_revision", "target_kind,target_id,locator_ordinal"),
    "gate_receipts": ("snapshot_revision", "target_kind,target_id"),
    "dag_receipt_refs": ("snapshot_revision", "source_path"),
}


def _row_bytes(row: dict) -> bytes:
    return canonical_bytes(
        {
            k: {"sha256": sha256(v), "bytes": len(v)} if isinstance(v, bytes) else v
            for k, v in row.items()
        }
    )


class CopyBatches:
    """Bound each COPY batch by row count and serialized bytes; never commit here."""

    def __init__(
        self, conn: Any, batch_size: int = 128, max_batch_bytes: int = 1024 * 1024
    ) -> None:
        if type(batch_size) is not int or not 1 <= batch_size <= 1024:
            raise ValueError("batch_size must be between 1 and 1024")
        self.conn, self.batch_size, self.max_batch_bytes = (
            conn,
            batch_size,
            max_batch_bytes,
        )
        self.counts: Counter = Counter()
        self.max_rows = self.max_bytes = 0
        self.digest = hashlib.sha256()

    def insert(self, table: str, rows: Iterable[dict]) -> None:
        batch, columns, size = [], None, 0

        def flush() -> None:
            nonlocal batch, size
            if not batch:
                return
            statement = sql.SQL("COPY {}.{} ({}) FROM STDIN").format(
                sql.Identifier("omega_memory"),
                sql.Identifier(table),
                sql.SQL(",").join(map(sql.Identifier, columns)),
            )
            with self.conn.cursor() as cur, cur.copy(statement) as copy:
                for row in batch:
                    copy.write_row(
                        tuple(
                            Jsonb(row[k])
                            if k in JSON_COLUMNS and row[k] is not None
                            else row[k]
                            for k in columns
                        )
                    )
            self.max_rows = max(self.max_rows, len(batch))
            self.max_bytes = max(self.max_bytes, size)
            self.counts[table] += len(batch)
            batch, size = [], 0

        for row in rows:
            if columns is None:
                columns = tuple(row)
            if tuple(row) != columns:
                raise ValueError(f"Inconsistent COPY columns for {table}")
            raw = _row_bytes(row)
            row_size = len(raw) + sum(
                len(v) for v in row.values() if isinstance(v, bytes)
            )
            if row_size > 32 * 1024 * 1024:
                raise ValueError(f"Row exceeds bounded COPY limit: {table}")
            if batch and (
                len(batch) >= self.batch_size or size + row_size > self.max_batch_bytes
            ):
                flush()
            self.digest.update(table.encode() + b"\0" + raw + b"\n")
            batch.append(row)
            size += row_size
        flush()


def database_seal(conn: Any, revision: str) -> tuple[str, dict]:
    digest, counts = hashlib.sha256(), {}
    conn.execute("SET LOCAL TIME ZONE 'UTC'")
    for table, (version_column, order) in sorted(SEALED_TABLES.items()):
        statement = sql.SQL(
            "SELECT to_jsonb(t)-'fts_doc'-'embedding'-'embedding_model'-'embedding_model_version' "
            "FROM omega_memory.{} t WHERE {}=%s ORDER BY {}"
        ).format(
            sql.Identifier(table),
            sql.Identifier(version_column),
            sql.SQL(",").join(sql.Identifier(k) for k in order.split(",")),
        )
        count = 0
        with conn.cursor(name=f"seal_{table}") as cur:
            cur.itersize = 128
            cur.execute(statement, (revision,))
            for (value,) in cur:
                digest.update(table.encode() + b"\0" + canonical_bytes(value) + b"\n")
                count += 1
        counts[table] = count
    return digest.hexdigest(), counts


def _claim_row(card: dict) -> dict:
    columns = [
        "code",
        "title",
        "layer",
        "bucket",
        "status_detail",
        "effective_status",
        "tripartite_classification",
        "human_reviewed",
        "human_review_record",
        "verification_types",
        "evidence_state",
        "statement",
        "holds_on",
        "defines_terms",
        "discharged_by",
        "lean_module",
        "lean_file",
        "lean_theorems",
        "lean_receipt",
        "rust_checks",
        "doc_refs",
        "receipt_binding_scope",
        "primary_subject_key",
        "primary_subject_code",
        "claim_role",
        "descriptive_slug",
        "subject_taxonomy",
        "outgoing_edge_ids",
        "incoming_edge_ids",
        "gate_status",
        "statement_sha256",
    ]
    row = {"claim_id": card["result_id"], "claim_version": card["claim_version"]}
    row.update({c: card.get(c) for c in columns})
    row.update(
        {
            "counterexamples": card.get("counterexamples_and_excluded_scope", []),
            "node_revision": card.get("revision", 1),
            "content_sha256": compute_claim_content_sha256(card),
            "card_json": card,
            "packet_context": {
                k: card.get(k)
                for k in (
                    "source_spans",
                    "negative_witnesses",
                    "verification_mode",
                    "projection_scope",
                )
            },
        }
    )
    return row


def _term_rows(projection: Any) -> Iterable[dict]:
    for term, supplier in sorted(projection.dag["terms_catalog"].items()):
        node = projection.nodes[supplier]
        yield {
            "term_id": term,
            "term_version": projection.revision,
            "defining_claim_id": supplier,
            "title": node["title"],
            "definition_statement": node["statement"],
            "scope_notes": json.dumps(
                {"suppliers": sorted(projection.definers.get(term, []))}
            ),
            "content_sha256": sha256(
                canonical_bytes([term, supplier, node["statement"]])
            ),
        }


def _related_rows(projection: Any, table: str) -> Iterable[dict]:
    revision = projection.revision
    for card in projection.cards():
        identifier = card["result_id"]
        if table == "claim_subjects":
            tax = card.get("subject_taxonomy") or {}
            subjects = (
                [tax["primary_subject"]] if tax.get("primary_subject") else []
            ) + tax.get("secondary_subjects", [])
            for subject in subjects:
                yield {
                    "claim_id": identifier,
                    "claim_version": revision,
                    "subject_role": subject.get("role", "primary"),
                    "subject_key": subject["key"],
                    "subject_system": subject["system"],
                    "subject_code": subject["code"],
                    "subject_label": subject["label"],
                }
        elif table == "claim_version_terms":
            for field, role in [
                ("holds_on", "holds_on"),
                ("defines_terms", "defines_term"),
            ]:
                for term in sorted(set(card.get(field) or [])):
                    yield {
                        "claim_id": identifier,
                        "claim_version": revision,
                        "term_id": term,
                        "term_version": revision,
                        "term_role": role,
                    }
        elif table in {"inference_steps", "step_premises"}:
            for step in card["inference_steps"]:
                if table == "inference_steps":
                    yield {
                        "step_id": step["step_id"],
                        "conclusion_claim_id": identifier,
                        "conclusion_version": revision,
                        "method": step["method"],
                        "grouping_origin": step["grouping_origin"],
                        "applicable_terms": step["applicable_terms"],
                        "verification_type": step["verification_type"],
                        "evidence_receipt_path": step["evidence_receipt"],
                        "notes": step.get("notes"),
                    }
                else:
                    for premise in step["jointly_required_premises"]:
                        if premise["premise_id"] not in projection.nodes:
                            raise ValueError("Dangling inference premise")
                        yield {
                            "step_id": step["step_id"],
                            "conclusion_version": revision,
                            "premise_claim_id": premise["premise_id"],
                            "premise_version": revision,
                            "edge_kind": premise["edge_kind"],
                            "is_jointly_required": premise["is_jointly_required"],
                            "premise_note": premise["note"],
                        }
        elif table == "motivation_links":
            for link in card["motivation_links"]:
                yield {
                    "from_claim_id": link["from_id"],
                    "from_version": revision,
                    "to_claim_id": identifier,
                    "to_version": revision,
                    "link_kind": link["kind"],
                    "note": link["note"],
                }
        elif table == "evidence_links":
            for ordinal, pointer in enumerate(card["source_spans"]):
                first, last = pointer["line_span"]
                yield {
                    "evidence_id": f"{identifier}:source:{ordinal}",
                    "claim_id": identifier,
                    "claim_version": revision,
                    "source_path": pointer["source_path"],
                    "source_blob_sha256": pointer["source_blob_sha256"],
                    "symbol_or_section": None,
                    "line_start": first,
                    "line_end": last,
                    "evidence_role": pointer["kind"],
                    "verification_type": "reported_by_source",
                }
        elif table == "verification_runs":
            for ordinal, artifact in enumerate(projection.v2[identifier]["artifacts"]):
                path = artifact.get("receipt_path")
                path = projection.current_path(path) if path else None
                if not path or path not in projection.entries:
                    continue
                rec = projection.optional_json(path) or {}
                current = artifact[
                    "kind"
                ] == "rust_check" and projection.rust_receipt_matches(
                    identifier, artifact
                )
                yield {
                    "run_id": f"{identifier}:receipt:{ordinal}",
                    "claim_id": identifier,
                    "claim_version": revision,
                    "verification_type": "source_bound_rust_receipt"
                    if current
                    else "stored_receipt",
                    "verification_mode": "byte_binding_check",
                    "toolchain": str(rec.get("lean_version", rec.get("toolchain", ""))),
                    "receipt_path": path,
                    "receipt_sha256": projection.digest(path),
                    "receipt_binding_scope": card["receipt_binding_scope"],
                    "status": "PASS" if current else "RETAINED",
                    "recorded_commit": rec.get("commit"),
                }


def _section_rows(projection: Any) -> Iterable[dict]:
    for sec in projection.sections():
        yield {
            "snapshot_revision": projection.revision,
            "section_id": sec["section_id"],
            "source_path": sec["source_path"],
            "section_json": sec,
        }


def _chunk_rows(projection: Any) -> Iterable[dict]:
    for sec in projection.sections():
        chunks = split_section_into_bounded_chunks(
            sec["body"], sec["line_span"][0], 320
        )
        for ordinal, chunk in enumerate(chunks, 1):
            value = chunk.to_dict() if hasattr(chunk, "to_dict") else chunk
            body = value.get("body", value.get("raw_body", ""))
            span = (
                sec["line_span"]
                if sec["kind"] == "dag_statement"
                else value.get("line_span", sec["line_span"])
            )
            identifier = f"{sec['section_id']}:chunk:{ordinal}"
            yield {
                "chunk_id": identifier,
                "snapshot_revision": projection.revision,
                "parent_section_id": sec["section_id"],
                "doc_id": f"doc:{sec['source_path']}",
                "chunk_ordinal": ordinal,
                "total_chunks_in_section": len(chunks),
                "is_continuation": ordinal > 1,
                "continuation_of_chunk": f"{sec['section_id']}:chunk:{ordinal - 1}"
                if ordinal > 1
                else None,
                "source_path": sec["source_path"],
                "source_blob_sha256": sec["source_blob_sha256"],
                "source_category": "dag",
                "role": "dag_statement"
                if sec["kind"] == "dag_statement"
                else "derivation_text",
                "edition": "active_codex",
                "section_status": "asserted",
                "line_start": span[0],
                "line_end": span[1],
                "asserted_claims": sec["asserted_claims"],
                "mentioned_claims": [],
                "holds_on": projection.nodes[sec["asserted_claims"][0]].get(
                    "holds_on", []
                ),
                "word_count": len(body.split()),
                "embedding_text_sha256": sha256(body.encode()),
                "record_sha256": sha256(canonical_bytes([identifier, body, span])),
                "raw_body": body,
                "text": body,
            }


def _edge_rows(projection: Any) -> Iterable[dict]:
    seen = set()
    expected_edges = Counter(
        (e["from"], e["kind"], e["to"]) for e in projection.dag["edges"]
    )
    seen_edges = Counter()
    actual_in, actual_out = {}, {}
    for edge in projection.records("dag/v2/edges/"):
        parsed = EdgeTransitionV2.from_dict(edge)
        if parsed.is_err:
            raise ValueError(parsed.unwrap_err().message)
        key = edge["edge_id"]
        triple = (edge["from_id"], edge["kind"], edge["to_id"])
        if key != f"EDGE::{triple[0]}::{triple[1]}::{triple[2]}":
            raise ValueError("Edge ID does not bind its endpoint/kind tuple")
        seen_edges[triple] += 1
        if (
            key in seen
            or edge["from_id"] not in projection.nodes
            or edge["to_id"] not in projection.nodes
        ):
            raise ValueError("Duplicate or dangling v2 edge")
        seen.add(key)
        actual_in.setdefault(edge["to_id"], set()).add(key)
        actual_out.setdefault(edge["from_id"], set()).add(key)
        yield {
            "edge_id": key,
            "snapshot_revision": projection.revision,
            "from_id": edge["from_id"],
            "to_id": edge["to_id"],
            "kind": edge["kind"],
            "is_deductive": edge["is_deductive"],
            "premise_group_ids": edge.get("premise_group_ids", []),
            "terms_applied": edge.get("terms_applied", []),
            "gate_status": edge["gate_status"],
            "gate_receipt_sha256": edge.get("gate_receipt_sha256"),
            "note": edge.get("note", ""),
            "note_sha256": edge.get("note_sha256"),
        }
    if seen_edges != expected_edges:
        raise ValueError("v1/v2 edge tuples differ")
    for identifier, node in projection.v2.items():
        if set(node["incoming_edge_ids"]) != actual_in.get(identifier, set()) or set(
            node["outgoing_edge_ids"]
        ) != actual_out.get(identifier, set()):
            raise ValueError(f"Broken bidirectional edge index: {identifier}")


def _locator_rows(projection: Any) -> Iterable[dict]:
    for identifier, node in sorted(projection.v2.items()):
        for ordinal, artifact in enumerate(node["artifacts"]):
            path = (
                artifact.get("path")
                if artifact["kind"] == "local_disk"
                else artifact.get("file")
            )
            expected = artifact.get("content_sha256") or artifact.get("source_sha256")
            bound_path = (
                artifact.get("receipt_path")
                if artifact["kind"] == "rust_check"
                else path
            )
            if artifact["kind"] == "rust_check":
                expected = artifact.get("bound_sha256")
            health = "UNVERIFIED_EXTERNAL"
            if bound_path:
                actual = projection.current_path(bound_path)
                health = "MISSING" if actual not in projection.entries else "PRESENT"
                if (
                    expected
                    and health == "PRESENT"
                    and projection.digest(actual) != expected
                ):
                    raise ValueError(f"Locator bytes differ: {identifier} {bound_path}")
            yield {
                "snapshot_revision": projection.revision,
                "target_kind": "node",
                "target_id": identifier,
                "locator_ordinal": ordinal,
                "kind": artifact["kind"],
                "role": artifact["role"],
                "locator_payload": artifact,
                "health_status": health,
                "content_sha256": expected,
                "is_truncated": False,
                "body_omitted": False,
                "head_excerpt": None,
                "byte_size": None,
                "storage_key": None,
            }


def _studio_snapshot(projection: Any) -> Any:
    descriptors = []
    for path in sorted(projection.entries):
        if path.startswith("atlas/") and path.count("/") == 1:
            raw = projection.read(path)
            descriptors.append(
                AtlasFileDescriptor(
                    path,
                    _EXT_TO_MEDIA.get(Path(path).suffix.lower(), "binary"),
                    len(raw),
                    Sha256Digest(sha256(raw)),
                )
            )
    outcome = build_corpus_snapshot(
        projection.dag,
        descriptors,
        projection.digest("lean-toolchain"),
    )
    if outcome.is_err:
        raise ValueError(outcome.unwrap_err().message)
    return outcome.unwrap()


def _edge_documents(projection: Any) -> Iterable[dict]:
    from apps.codex_search.atlas.domain.models import EdgeTermsDoc

    docs = {d["doc_id"]: d for d in projection.records("dag/v2/terms_docs/")}
    attached = set()
    for edge in projection.records("dag/v2/edges/"):
        for reference in edge.get("edge_terms_docs", []):
            doc = docs.get(reference) if isinstance(reference, str) else reference
            if not doc:
                raise ValueError("Missing edge terms document")
            parsed = EdgeTermsDoc.from_dict(doc)
            if parsed.is_err:
                raise ValueError(parsed.unwrap_err().message)
            attached.add(doc["doc_id"])
            yield {**doc, "edge_id": edge["edge_id"]}
    if set(docs) - attached:
        raise ValueError("Unattached edge terms documents would be omitted")


def _document_rows(projection: Any) -> Iterable[dict]:
    for doc in _edge_documents(projection):
        yield {
            "doc_id": doc["doc_id"],
            "edge_id": doc["edge_id"],
            "snapshot_revision": projection.revision,
            "title": doc["title"],
            "rule_ids": doc.get("rule_ids", []),
            "terms_applied": doc.get("terms_applied", []),
            "rationale": doc["rationale"],
            "countermodels_and_excluded_scope": doc.get(
                "countermodels_and_excluded_scope", []
            ),
            "witness_locators": doc.get("witness_locators", []),
            "approval_status": doc.get("approval_status", "PENDING"),
            "doc_sha256": doc["doc_sha256"],
            "reviewer_ref": doc.get("reviewer_ref"),
        }


def _witness_locator_rows(projection: Any) -> Iterable[dict]:
    seen = set()
    for doc in _edge_documents(projection):
        if doc["doc_id"] in seen:
            continue
        seen.add(doc["doc_id"])
        for ordinal, witness in enumerate(doc.get("witness_locators", [])):
            yield {
                "snapshot_revision": projection.revision,
                "target_kind": "edge_terms_doc",
                "target_id": doc["doc_id"],
                "locator_ordinal": ordinal,
                "kind": witness["kind"],
                "role": witness["role"],
                "locator_payload": witness,
                "health_status": "UNVERIFIED_EXTERNAL",
                "content_sha256": witness.get("content_sha256")
                or witness.get("source_sha256"),
                "is_truncated": False,
                "body_omitted": False,
                "head_excerpt": None,
                "byte_size": None,
                "storage_key": None,
            }


def _gate_rows(projection: Any) -> Iterable[dict]:
    for path in sorted(projection.entries):
        if path.startswith("dag/v2/receipts/gates/") and path.endswith(".json"):
            raw = projection.read(path)
            rec = json.loads(raw)
            yield {
                "snapshot_revision": projection.revision,
                "target_kind": rec["target_kind"],
                "target_id": rec["target_id"],
                "schema_version": rec["schema_version"],
                "status": rec["status"],
                "mode": rec.get("mode"),
                "checks": rec.get("checks", []),
                "receipt_sha256": sha256(raw),
                "evaluated_at_utc": rec["evaluated_at_utc"],
            }


def _subject_systems(conn: Any, projection: Any) -> None:
    columns = (
        "system",
        "domain",
        "label",
        "url",
        "code_pattern",
        "cross_domain_default_edge",
    )
    for row in (
        projection.json("dag/taxonomy/subject_systems.json")
        if "dag/taxonomy/subject_systems.json" in projection.entries
        else []
    ):
        values = tuple(row.get(c) for c in columns[:-1]) + (
            row.get(columns[-1], "motivates_bridge"),
        )
        conn.execute(
            "INSERT INTO omega_memory.subject_systems(system,domain,label,url,code_pattern,cross_domain_default_edge) "
            "VALUES(%s,%s,%s,%s,%s,%s) ON CONFLICT(system) DO NOTHING",
            values,
        )
        current = conn.execute(
            "SELECT system,domain,label,url,code_pattern,cross_domain_default_edge "
            "FROM omega_memory.subject_systems WHERE system=%s",
            (row["system"],),
        ).fetchone()
        if tuple(current) != values:
            raise ValueError(
                "Existing subject-system metadata differs; version its catalog explicitly"
            )


class PostgresGitDagSync:
    """Publish a new edition atomically across Studio's 6NF and query schemas."""

    def __init__(self, dsn: str) -> None:
        self.dsn = dsn

    def _existing(self, conn: Any, projection: Any) -> dict | None:
        row = conn.execute(
            "SELECT m.input_sha256,m.database_sha256,m.counts,m.studio_rev_seq,"
            "s.is_published,s.total_cards,s.total_sections,s.total_chunks,m.studio_sha256 "
            "FROM omega_memory.git_dag_sync_manifests m "
            "JOIN omega_memory.snapshots s USING(snapshot_revision) WHERE m.snapshot_revision=%s",
            (projection.revision,),
        ).fetchone()
        if not row:
            return None
        if row[0] != projection.input_sha256:
            raise ValueError(
                "Published Git edition has a different input/projection seal"
            )
        if row[4] is not True or (row[5], row[6], row[7]) != (
            row[2]["claim_versions"],
            row[2]["claim_sections"],
            row[2]["retrieval_chunks"],
        ):
            raise ValueError(
                "Published DAG edition has inconsistent publication metadata"
            )
        anchor = conn.execute(
            "SELECT rev_sha256 FROM codex_studio.snapshot_rev WHERE rev_seq=%s",
            (row[3],),
        ).fetchone()
        if not anchor or anchor[0] != row[8]:
            raise ValueError("Published DAG edition has lost its Studio history anchor")
        seal, counts = database_seal(conn, projection.revision)
        if seal != row[1] or counts != row[2]:
            raise ValueError("Published DAG edition has changed in PostgreSQL")
        return {
            "snapshot_revision": projection.revision,
            "reused_existing": True,
            "counts": counts,
            "studio_rev_seq": row[3],
            "paper_ingestion_started": False,
        }

    def sync(
        self,
        repo_root: Path,
        revision: str = "HEAD",
        batch_size: int = 128,
        dry_run: bool = False,
        before_publish: Any = None,
    ) -> dict:
        if type(batch_size) is not int or not 1 <= batch_size <= 1024:
            raise ValueError("batch_size must be between 1 and 1024")
        with committed_dag(repo_root, revision) as projection:
            if dry_run:
                sum(1 for _ in _edge_rows(projection))
                sum(1 for _ in _locator_rows(projection))
                sum(1 for _ in _document_rows(projection))
                sum(1 for _ in _witness_locator_rows(projection))
                sum(1 for _ in _gate_rows(projection))
                return {
                    "snapshot_revision": projection.revision,
                    "input_sha256": projection.input_sha256,
                    "claims": len(projection.nodes),
                    "edges": len(projection.dag["edges"]),
                    "scope": INPUT_SCOPE,
                    "writes": 0,
                }
            # Additive schema only. Existing corpus and receipt rows are never rebuilt here.
            with psycopg.connect(self.dsn) as conn:
                conn.execute("SELECT pg_advisory_xact_lock(712438201,0)")
                conn.execute(SCHEMA.read_text(encoding="utf-8"))
            with psycopg.connect(self.dsn) as conn:
                existing = self._existing(conn, projection)
                if existing:
                    return existing
            corpus = _studio_snapshot(projection)
            engine = create_engine(
                "postgresql+psycopg://",
                creator=lambda: psycopg.connect(self.dsn),
                poolclass=NullPool,
            )
            try:
                with engine.begin() as sa_conn:
                    repository = PostgresCorpusIngestRepository(
                        engine, sessionmaker(engine)
                    )
                    result = repository.ingest_snapshot_on_connection(
                        sa_conn,
                        corpus,
                        datetime.now(UTC).isoformat(),
                    )
                    if result.is_err:
                        raise ValueError(result.unwrap_err().message)
                    studio = result.unwrap()
                    conn = sa_conn.connection.dbapi_connection
                    conn.execute("SELECT pg_advisory_xact_lock(712438201,2)")
                    existing = self._existing(conn, projection)
                    if existing:
                        # A delayed precheck must not commit a temporary historical
                        # Studio restoration after another writer published a later tip.
                        sa_conn.rollback()
                        return existing
                    if conn.execute(
                        "SELECT 1 FROM omega_memory.snapshots WHERE snapshot_revision=%s",
                        (projection.revision,),
                    ).fetchone():
                        raise ValueError(
                            "Refusing to replace an existing unsealed historical edition"
                        )
                    conn.execute(
                        "INSERT INTO omega_memory.snapshots(snapshot_revision,declared_input_scope,total_cards,is_published) "
                        "VALUES(%s,%s,%s,false)",
                        (projection.revision, INPUT_SCOPE, len(projection.nodes)),
                    )
                    _subject_systems(conn, projection)
                    copier = CopyBatches(conn, batch_size)
                    copier.insert("term_versions", _term_rows(projection))
                    copier.insert(
                        "claim_versions", (_claim_row(c) for c in projection.cards())
                    )
                    for table in [
                        "claim_subjects",
                        "claim_version_terms",
                        "inference_steps",
                        "step_premises",
                        "motivation_links",
                        "evidence_links",
                        "verification_runs",
                    ]:
                        copier.insert(table, _related_rows(projection, table))
                    copier.insert("claim_sections", _section_rows(projection))
                    copier.insert("retrieval_chunks", _chunk_rows(projection))
                    copier.insert("edge_transitions", _edge_rows(projection))
                    copier.insert("edge_terms_docs", _document_rows(projection))
                    copier.insert(
                        "artifact_locators",
                        chain(
                            _locator_rows(projection), _witness_locator_rows(projection)
                        ),
                    )
                    copier.insert("gate_receipts", _gate_rows(projection))
                    for path, raw in projection.receipt_files():
                        digest = sha256(raw)
                        conn.execute(
                            "INSERT INTO omega_memory.dag_receipt_blobs(content_sha256,body) VALUES(%s,%s) "
                            "ON CONFLICT(content_sha256) DO NOTHING",
                            (digest, raw),
                        )
                        copier.insert(
                            "dag_receipt_refs",
                            [
                                {
                                    "snapshot_revision": projection.revision,
                                    "source_path": path,
                                    "content_sha256": digest,
                                }
                            ],
                        )
                    # Reuse matching existing DAG vectors; never start an embedding worker.
                    conn.execute(
                        """UPDATE omega_memory.claim_versions c SET embedding=x.embedding,embedding_model=x.embedding_model
                        FROM (SELECT DISTINCT ON(content_sha256) content_sha256,embedding,embedding_model
                              FROM omega_memory.claim_versions WHERE embedding IS NOT NULL ORDER BY content_sha256,claim_version DESC) x
                        WHERE c.claim_version=%s AND c.content_sha256=x.content_sha256""",
                        (projection.revision,),
                    )
                    seal, counts = database_seal(conn, projection.revision)
                    if counts["claim_versions"] != len(projection.nodes) or counts[
                        "edge_transitions"
                    ] != len(projection.dag["edges"]):
                        raise ValueError("Incomplete PostgreSQL claim/edge projection")
                    conn.execute(
                        "INSERT INTO omega_memory.git_dag_sync_manifests "
                        "(snapshot_revision,projection_version,input_sha256,projection_sha256,database_sha256,"
                        "studio_rev_seq,studio_sha256,counts) VALUES(%s,%s,%s,%s,%s,%s,%s,%s)",
                        (
                            projection.revision,
                            PROJECTION_VERSION,
                            projection.input_sha256,
                            copier.digest.hexdigest(),
                            seal,
                            studio.rev_seq,
                            corpus.snapshot_sha256.value,
                            Jsonb(counts),
                        ),
                    )
                    conn.execute(
                        "UPDATE omega_memory.snapshots SET total_sections=%s,total_chunks=%s WHERE snapshot_revision=%s",
                        (
                            counts["claim_sections"],
                            counts["retrieval_chunks"],
                            projection.revision,
                        ),
                    )
                    if before_publish:
                        before_publish(conn, projection.revision)
                    # Last write: neither reader can observe partial relational projections.
                    conn.execute(
                        "UPDATE omega_memory.snapshots SET is_published=true,created_at=clock_timestamp() WHERE snapshot_revision=%s",
                        (projection.revision,),
                    )
                    return {
                        "snapshot_revision": projection.revision,
                        "reused_existing": False,
                        "counts": counts,
                        "studio_rev_seq": studio.rev_seq,
                        "studio_sha256": corpus.snapshot_sha256.value,
                        "max_batch_rows": copier.max_rows,
                        "max_batch_bytes": copier.max_bytes,
                        "max_source_blob_bytes": projection.max_read_bytes,
                        "scope": INPUT_SCOPE,
                        "paper_ingestion_started": False,
                        "embeddings_generated": 0,
                    }
            finally:
                engine.dispose()
