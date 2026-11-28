"""Integration test ingesting the full live DAG + 25-file Atlas into PG 19 with SCD Type 2 diffs."""

from __future__ import annotations

from collections import Counter
import copy
import hashlib
from pathlib import Path

from sqlalchemy import Engine, text

from apps.codex_studio.backend.application import (
    IngestCorpusSnapshotUseCase,
    VerifySchemaInvariantsUseCase,
)
from apps.codex_studio.backend.domain.services import build_corpus_snapshot
from apps.codex_studio.backend.infrastructure.filesystem import LocalRepoCorpusSource
from apps.codex_studio.backend.infrastructure.persistence import (
    PostgresCorpusIngestRepository,
    PostgresStudioRepository,
)

REPO_ROOT = Path(__file__).resolve().parents[5]
TOOLCHAIN_SHA = hashlib.sha256(b"slice2-integration-toolchain").hexdigest()


def test_full_corpus_ingest_idempotency_single_node_diff_and_as_of(
    pg_corpus_engine: Engine,
    corpus_audit_repo: PostgresStudioRepository,
    corpus_ingest_repo: PostgresCorpusIngestRepository,
) -> None:
    report = VerifySchemaInvariantsUseCase(corpus_audit_repo).run().unwrap()
    assert report.nullable_base_column_count == 0
    assert report.array_column_count == 0
    assert report.trigger_count == 0
    assert report.view_count == 6
    assert report.partition_count == 5

    t1 = "2026-11-28T00:00:00+00:00"
    t1_repeat = "2026-11-28T00:05:00+00:00"
    t_as_of = "2026-11-28T00:30:00+00:00"
    t2 = "2026-11-28T01:00:00+00:00"

    source = LocalRepoCorpusSource(REPO_ROOT)
    raw_expected = source.load_raw_dag().unwrap()
    exp_nodes = raw_expected["nodes"]
    exp_edges = raw_expected["edges"]
    exp_terms = raw_expected["terms_catalog"]
    assert isinstance(exp_nodes, list) and isinstance(exp_edges, list) and isinstance(exp_terms, dict)
    exp_node_count = len(exp_nodes)
    exp_edge_count = len({(e["from"], e["to"], e["kind"]) for e in exp_edges})
    exp_bucket = Counter(str(n["bucket"]) for n in exp_nodes)
    exp_atlas_count = sum(1 for p in (REPO_ROOT / "atlas").iterdir() if p.is_file())

    receipt1 = IngestCorpusSnapshotUseCase(
        source_port=source,
        repository_port=corpus_ingest_repo,
        toolchain_sha256=TOOLCHAIN_SHA,
    ).run(t1).unwrap()

    assert receipt1.reused_existing_rev is False
    assert receipt1.node_count == exp_node_count
    assert receipt1.edge_count == exp_edge_count
    assert receipt1.term_count == len(exp_terms)
    assert receipt1.atlas_file_count == exp_atlas_count

    parity = corpus_ingest_repo.get_parity_summary().unwrap()
    assert parity.node_count == exp_node_count
    assert parity.edge_count == exp_edge_count
    assert parity.term_count == len(exp_terms)
    assert parity.atlas_file_count == exp_atlas_count
    assert parity.derived_count == exp_bucket["DERIVED"]
    assert parity.owed_count == exp_bucket["OWED"]
    assert parity.imagined_count == exp_bucket["IMAGINED"]

    with pg_corpus_engine.connect() as conn:
        ext_doc = conn.execute(
            text(
                """
                SELECT rel_path, media_kind, byte_size
                FROM codex_studio.atlas_document
                WHERE is_current AND rel_path = 'atlas/external_lean_sources.md'
                """
            )
        ).one()
        assert ext_doc.media_kind == "markdown"
        assert int(ext_doc.byte_size) > 0

        kwik_nulls = conn.execute(
            text(
                """
                SELECT COUNT(*)
                FROM codex_studio.v_kwik_node_knowledge
                WHERE dag_id IS NULL OR stage_key IS NULL OR bucket_code IS NULL
                   OR readiness_color IS NULL OR statement IS NULL
                """
            )
        ).scalar_one()
        assert int(kwik_nulls) == 0

        kwik_total = int(
            conn.execute(text("SELECT COUNT(*) FROM codex_studio.v_kwik_node_knowledge")).scalar_one()
        )
        assert kwik_total == exp_node_count

        long_rect_rows = int(
            conn.execute(
                text(
                    """
                    SELECT COUNT(*)
                    FROM codex_studio.v_long_rectangle_live
                    WHERE stage_key IS NULL OR node_count IS NULL OR open_obligation_count IS NULL
                    """
                )
            ).scalar_one()
        )
        assert long_rect_rows == 0

    # 2. Strict idempotency check: same corpus ingested again does zero DB churn
    receipt_repeat = IngestCorpusSnapshotUseCase(
        source_port=source,
        repository_port=corpus_ingest_repo,
        toolchain_sha256=TOOLCHAIN_SHA,
    ).run(t1_repeat).unwrap()
    assert receipt_repeat.reused_existing_rev is True
    assert receipt_repeat.rev_seq == receipt1.rev_seq
    assert receipt_repeat.rows_inserted == 0
    assert receipt_repeat.rows_closed == 0

    # 3. Single-node mutation check: mutate OWE-01 statement -> only 1 node statement interval closes
    raw_mutated = copy.deepcopy(source.load_raw_dag().unwrap())
    atlas_files = source.list_atlas_files().unwrap()
    raw_nodes = raw_mutated["nodes"]
    assert isinstance(raw_nodes, list)
    original_owe01_stmt = ""
    mutated_owe01_stmt = "MUTATED_SLICE2_CHECK: Explicit host-terms requirement updated for SCD diff verification."
    for node in raw_nodes:
        if node.get("id") == "OWE-01":
            original_owe01_stmt = str(node["statement"])
            node["statement"] = mutated_owe01_stmt
            break
    assert original_owe01_stmt != ""

    mutated_snap = build_corpus_snapshot(raw_mutated, atlas_files, TOOLCHAIN_SHA).unwrap()
    receipt2 = corpus_ingest_repo.ingest_snapshot(mutated_snap, t2).unwrap()
    assert receipt2.reused_existing_rev is False
    assert receipt2.rows_closed >= 2  # at least OWE-01 statement + OWE-01/downstream artifact closures

    with pg_corpus_engine.connect() as conn:
        stmt_total = int(
            conn.execute(text("SELECT COUNT(*) FROM codex_studio.node_statement")).scalar_one()
        )
        assert stmt_total == exp_node_count + 1

        art_closed = int(
            conn.execute(
                text("SELECT COUNT(*) FROM codex_studio.artifact WHERE NOT is_current")
            ).scalar_one()
        )
        # OWE-01 supplies_terms to downstream nodes, so transitive closure updates >1 artifact
        assert art_closed > 1

        live_owe01 = conn.execute(
            text(
                """
                SELECT statement
                FROM codex_studio.v_kwik_node_knowledge
                WHERE dag_id = 'OWE-01'
                """
            )
        ).scalar_one()
        assert live_owe01 == mutated_owe01_stmt

        as_of_owe01 = conn.execute(
            text(
                """
                SELECT statement
                FROM codex_studio.kwik_kwio_as_of(CAST(:ts AS TIMESTAMPTZ))
                WHERE dag_id = 'OWE-01'
                """
            ),
            {"ts": t_as_of},
        ).scalar_one()
        assert as_of_owe01 == original_owe01_stmt
