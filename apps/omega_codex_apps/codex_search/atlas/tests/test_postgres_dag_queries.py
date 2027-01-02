"""Contract and answer-changing controls for snapshot-pinned PostgreSQL DAG reads."""

from __future__ import annotations

import json
from copy import deepcopy
from typing import Any, Self

from omega_engine_applications.omega_codex_apps.codex_search.atlas.domain.rop import AtlasErrorCode, Err, Ok, Refusal
from omega_engine_applications.omega_codex_apps.codex_search.atlas.infrastructure.postgres_dag_queries import (
    PostgresDagQueries,
)
from omega_engine_applications.omega_codex_apps.codex_search.atlas.use_cases.build_packet import BuildPacketUseCase

OLD, CURRENT, DRAFT = "a" * 40, "b" * 40, "c" * 40


def card(rid: str, *, snapshot: str = CURRENT, **changes: Any) -> dict[str, Any]:
    value = {
        "result_id": rid, "claim_version": snapshot, "snapshot_revision": snapshot,
        "code": f"CODE-{rid}", "title": rid, "layer": "test", "bucket": "DERIVED",
        "status_detail": "DERIVED_CONDITIONALLY", "effective_status": "DERIVED_CONDITIONALLY",
        "statement": "A finite result on supplied terms; no real host is constructed.",
        "holds_on": [], "defines_terms": [], "holds_on_definitions": {}, "discharged_by": [],
        "lean_module": None, "lean_file": None, "lean_receipt": None, "lean_theorems": [],
        "rust_checks": [], "rust_modules": [], "doc_refs": [], "verification_mode": "NONE",
        "verification_types": [], "receipt_binding_scope": "LEAN_OR_PROSE_ONLY", "evidence_state": {},
        "tripartite_classification": "UNCLASSIFIED", "human_reviewed": False,
        "incoming_dependencies": [], "outgoing_dependencies": [], "inference_steps": [], "motivation_links": [],
        "negative_witnesses": [{"kind": "countermodel", "text": "A jump has no derivative."}],
        "counterexamples_and_excluded_scope": ["No real host is constructed."],
        "source_spans": [{"kind": "dag_statement", "source_path": "dag/derivation_dag.json",
                          "source_blob_sha256": "d" * 64, "line_span": [10, 10]}],
        "descriptive_slug": rid.lower(), "primary_subject_code": "26A24",
    }
    value.update(changes)
    return value


def stored(value: dict[str, Any], *, canonical: bool = True) -> dict[str, Any]:
    row = {**deepcopy(value), "claim_id": value["result_id"], "counterexamples": value["counterexamples_and_excluded_scope"]}
    if canonical:
        row["card_json"] = deepcopy(value)
    return row


class Rows:
    def __init__(self, rows: list[tuple[Any, ...]]) -> None:
        self.rows = rows

    def fetchall(self) -> list[tuple[Any, ...]]:
        return self.rows

    def fetchone(self) -> tuple[Any, ...] | None:
        return self.rows[0] if self.rows else None


class ReadDatabase:
    """Small relational fixture; every request must be a parameterized SELECT."""

    def __init__(self) -> None:
        self.published = {OLD, CURRENT}
        self.cards: list[dict[str, Any]] = []
        self.sections: list[dict[str, Any]] = []
        self.chunks: list[dict[str, Any]] = []
        self.steps: list[dict[str, Any]] = []
        self.premises: list[dict[str, Any]] = []
        self.evidence: list[dict[str, Any]] = []
        self.links: list[dict[str, Any]] = []
        self.has_sections = True
        self.queries: list[tuple[str, tuple[Any, ...]]] = []

    def __enter__(self) -> Self:
        return self

    def __exit__(self, *_: object) -> None:
        return None

    def execute(self, sql: str, params: tuple[Any, ...] = ()) -> Rows:
        assert sql.startswith("SELECT "), sql
        self.queries.append((sql, params))
        if "to_regclass" in sql:
            return Rows([("omega_memory.claim_sections" if self.has_sections else None,)])
        if "FROM omega_memory.snapshots" in sql:
            return Rows([(params[0],)] if params[0] in self.published else [])
        if "SELECT to_jsonb(cv)" in sql:
            values = [c for c in self.cards if c["claim_version"] == params[0] and (len(params) == 1 or c["claim_id"] in params[1])]
            return Rows([(deepcopy(c),) for c in sorted(values, key=lambda c: c["claim_id"])])
        if "AS priority" in sql:
            value, _, _, snapshot, *_ = params
            selected = []
            for c in self.cards:
                if c["claim_version"] != snapshot:
                    continue
                priority = (0 if c["claim_id"].upper() == value.upper() else
                            1 if c["code"].upper() == value.upper() else
                            2 if value in c["lean_theorems"] else
                            3 if c["descriptive_slug"].lower() == value.lower() else None)
                if priority is not None:
                    selected.append((c["claim_id"], priority, c["bucket"]))
            selected.sort(key=lambda r: (r[1], r[2] != "DERIVED", r[0]))
            return Rows([(rid, priority) for rid, priority, _ in selected])
        if "SELECT to_jsonb(s)" in sql:
            return Rows([(s,) for s in self.steps if s["conclusion_version"] == params[0] and s["conclusion_claim_id"] in params[1]])
        if "SELECT to_jsonb(p)" in sql:
            return Rows([(p,) for p in self.premises if p["conclusion_version"] == params[0] and p["step_id"] in params[1]])
        if "SELECT to_jsonb(e)" in sql:
            return Rows([(e,) for e in self.evidence if e["claim_version"] == params[0] and e["claim_id"] in params[1]])
        if "SELECT to_jsonb(m)" in sql:
            return Rows([(m,) for m in self.links if m["to_version"] == params[0] and m["to_claim_id"] in params[1]])
        if "SELECT p.premise_claim_id" in sql:
            by_id = {s["step_id"]: s for s in self.steps}
            return Rows([(p["premise_claim_id"], by_id[p["step_id"]]["conclusion_claim_id"], p["edge_kind"], p.get("premise_note"))
                         for p in self.premises if p["premise_version"] == params[0] and p["premise_claim_id"] in params[1]])
        if "SELECT m.from_claim_id" in sql:
            return Rows([(m["from_claim_id"], m["to_claim_id"], m["link_kind"], m.get("note"))
                         for m in self.links if m["from_version"] == params[0] and m["from_claim_id"] in params[1]])
        if "unnest(cv.defines_terms)" in sql:
            return Rows([(term, c["claim_id"], c["title"], c["status_detail"], c["statement"])
                         for c in self.cards if c["claim_version"] == params[0] for term in c["defines_terms"] if term in params[1]])
        if "FROM omega_memory.claim_sections" in sql and "section_id = %s" in sql:
            size, snap, sid = params
            return Rows([(s if len(json.dumps(s).encode()) <= size else None,)
                         for s in self.sections if s["snapshot_revision"] == snap and s["section_id"] == sid])
        if "FROM omega_memory.claim_sections" in sql and "source_path = %s" in sql:
            return Rows([(s,) for s in self.sections if s["snapshot_revision"] == params[0] and s["source_path"] == params[1]
                         and s["edition"] == "active_codex" and s["role"] == "derivation_text"])
        if "parent_section_id = %s" in sql:
            size, snap, sid, limit = params
            values = [c for c in self.chunks if c["snapshot_revision"] == snap and c["parent_section_id"] == sid]
            values.sort(key=lambda c: c["chunk_ordinal"])
            return Rows([(c if len(c["text"].encode()) + len(c["raw_body"].encode()) <= size else None,) for c in values[:limit]])
        if "SELECT 1 FROM omega_memory.retrieval_chunks" in sql:
            return Rows([(1,)] if any(c["snapshot_revision"] == params[0] and c["source_path"] == params[1]
                                     and c["edition"] == "active_codex" and c["role"] == "derivation_text" for c in self.chunks) else [])
        if "SELECT digest, min(record_id)" in sql:
            values = [(c["embedding_text_sha256"], c["chunk_id"]) for c in self.chunks
                      if c["snapshot_revision"] == params[0] and c["edition"] == "active_codex" and c["role"] != "generated_index"]
            if len(params) == 2:
                values += [(s.get("embedding_text_sha256"), s["section_id"]) for s in self.sections
                           if s["snapshot_revision"] == params[1] and s["edition"] == "active_codex" and s["role"] != "generated_index"]
            digests = {digest: min(rid for d, rid in values if d == digest) for digest, _ in values if digest}
            return Rows(sorted(digests.items()))
        raise AssertionError(f"Unexpected query: {sql}")


class Store(PostgresDagQueries):
    def __init__(self, database: ReadDatabase) -> None:
        self.db = database

    def _connect(self) -> ReadDatabase:
        return self.db

    def resolve_snapshot(self, requested: str | None = None) -> Any:
        if requested is None:
            return Ok(CURRENT)
        matches = [s for s in (OLD, CURRENT, DRAFT) if s.startswith(requested)]
        return Ok(matches[0]) if len(matches) == 1 else Err(Refusal(AtlasErrorCode.UNKNOWN_SNAPSHOT, "unknown fixture snapshot"))

    def _search_rows(self, query: str, **_: Any) -> Any:
        result = self.get_result(query)
        if result.is_err:
            return result
        match = result.unwrap()
        return Ok({"snapshot_revision": CURRENT, "exact_matches": [match] if match["found"] else [],
                   "result_card_hits": [], "chunk_hits": []})


def test_canonical_card_is_faithful_and_packets_keep_terms_groups_and_citations() -> None:
    db = ReadDatabase()
    value = card("DER-49", holds_on=["field"], holds_on_definitions={"field": [
        {"supplier_id": "OWE-01", "title": "Supplied field", "statement": "The field interface is supplied.", "status_detail": "SUPPLIED_HOST_TERMS"}
    ]}, inference_steps=[{"step_id": "joint", "conclusion_id": "DER-49", "grouping_origin": "declared_derivation",
                          "jointly_required_premises": [{"premise_id": "OWE-01", "is_jointly_required": True}]}])
    db.cards = [stored(value)]
    store = Store(db)
    assert store.get_card_by_id(CURRENT, "der_49").unwrap() == value
    packet = BuildPacketUseCase(store).execute("DER-49", token_budget=3000).unwrap().to_dict()
    assert packet["included_term_definitions"] == value["holds_on_definitions"]
    assert packet["included_result_cards"][0]["inference_steps"] == value["inference_steps"]
    assert packet["included_result_cards"][0]["source_spans"] == value["source_spans"]
    assert packet["included_result_cards"][0]["negative_witnesses"] == value["negative_witnesses"]
    read = store.get_card_by_id(CURRENT, "DER-49").unwrap()
    read["statement"] = "mutated caller copy"
    assert store.get_card_by_id(CURRENT, "DER-49").unwrap()["statement"] == value["statement"]


def test_unpublished_and_conflicting_canonical_payloads_are_rejected() -> None:
    db = ReadDatabase()
    db.cards = [stored(card("DER-49")), stored(card("DER-49", snapshot=DRAFT))]
    store = Store(db)
    for result in [store.get_card_by_id(DRAFT, "DER-49"), store.iter_result_cards(DRAFT), store.get_dependencies("DER-49", snapshot=DRAFT)]:
        assert result.is_err and result.unwrap_err().code == AtlasErrorCode.UNKNOWN_SNAPSHOT
    db.cards[0]["card_json"]["statement"] = "A different answer with the same identifier."
    assert store.get_card_by_id(CURRENT, "DER-49").is_err
    db.cards[0]["card_json"]["statement"] = db.cards[0]["statement"]
    db.cards[0]["card_json"]["human_reviewed"] = True
    assert store.get_card_by_id(CURRENT, "DER-49").is_err


def test_identifier_priority_slug_theorem_and_discharge_following() -> None:
    db = ReadDatabase()
    db.cards = [stored(card("OWE-1", code="ROOT", discharged_by=["DER-2"])),
                stored(card("DER-2", descriptive_slug="a-finite-result", lean_theorems=["exact_theorem"])),
                stored(card("DER-3", descriptive_slug="a-finite-result", lean_theorems=["exact_theorem"]))]
    store = Store(db)
    assert store.get_result("owe_1").unwrap()["discharging_results"][0]["result_id"] == "DER-2"
    assert not store.get_result("ROOT", follow_discharge=False).unwrap()["discharging_results"]
    for query in ["a-finite-result", "exact_theorem"]:
        result = store.get_result(query).unwrap()
        assert result["result_card"]["result_id"] == "DER-2"
        assert "DER-2, DER-3" in result["matched_via"]
    assert store.get_result("unknown").unwrap()["found"] is False


def test_search_hydrates_sparse_exact_matches_and_labels_rrf_aliases() -> None:
    class Ranked(Store):
        def _search_rows(self, query: str, **kwargs: Any) -> Any:
            assert kwargs["snapshot"] == CURRENT
            return Ok({"exact_matches": [{"found": True, "matched_via": "code", "result_card": {"result_id": "DER-2"}}],
                       "result_card_hits": [{"result_id": "DER-2", "rrf_score": 0.03}], "chunk_hits": []})

    db = ReadDatabase()
    db.cards = [stored(card("DER-2", discharged_by=["DER-3"], lean_theorems=["exact_theorem"])), stored(card("DER-3"))]
    result = Ranked(db).search("exact_theorem").unwrap()
    assert result["exact_matches"][0]["matched_via"].startswith("lean_theorem")
    assert result["exact_matches"][0]["result_card"]["source_spans"]
    assert result["exact_matches"][0]["discharging_results"][0]["result_id"] == "DER-3"
    hit = result["result_card_hits"][0]
    assert hit["bm25_score"] == hit["rrf_score"] and hit["ranking_method"] == "RRF"
    assert hit["bm25_score_is_compatibility_alias"] is True


def test_search_keeps_subject_filters_and_rejects_bad_arguments_without_database_access() -> None:
    class Filtered(Store):
        def _search_rows(self, query: str, **kwargs: Any) -> Any:
            assert kwargs["subject"] == "unrelated-subject"
            return Ok({"exact_matches": [], "result_card_hits": [], "chunk_hits": []})

    db = ReadDatabase()
    db.cards = [stored(card("DER-2", lean_theorems=["exact_theorem"]))]
    assert Filtered(db).search("exact_theorem", subject="unrelated-subject").unwrap()["exact_matches"] == []
    db.queries.clear()
    store = Store(db)
    assert store.search("x", limit=-1).unwrap_err().code == AtlasErrorCode.INVALID_LIMIT
    for vector in ([1.0], [True] * 384, [float("nan")] * 384, ["x"] * 384, [2 ** 2000] * 384):
        assert store.search("x", query_embedding=vector).unwrap_err().code == AtlasErrorCode.VALIDATION_ERROR
    assert not db.queries


def test_dependency_cone_preserves_alternatives_and_stops_at_requested_depth() -> None:
    db = ReadDatabase()
    alternatives = [{"step_id": step, "grouping_origin": "declared_derivation", "jointly_required_premises": [{"premise_id": rid}]}
                    for step, rid in [("route-a", "DER-2"), ("route-b", "DER-3")]]
    db.cards = [stored(card("DER-1", incoming_dependencies=[{"from": "DER-2", "kind": "derives"}, {"from": "DER-3", "kind": "supplies_terms"}], inference_steps=alternatives)),
                stored(card("DER-2", holds_on=["field"], incoming_dependencies=[{"from": "DER-4", "kind": "derives"}])),
                stored(card("DER-3", discharged_by=["DER-4"])), stored(card("DER-4", incoming_dependencies=[{"from": "DER-1", "kind": "derives"}]))]
    store = Store(db)
    cone = store.get_dependencies("der_1", depth=1).unwrap()
    assert set(cone["nodes"]) == {"DER-1", "DER-2", "DER-3"}
    assert cone["inference_steps"] == alternatives
    assert all(edge["from"] != "DER-4" for edge in cone["edges"])
    assert len(store.get_dependencies("DER-1", depth=20).unwrap()["nodes"]) == 4
    assert set(store.get_dependencies("DER-1", depth=0).unwrap()["nodes"]) == {"DER-1"}
    assert store.get_dependencies("DER-1", depth=True).is_err
    assert store.get_dependencies("DER-1", depth=-1).is_err
    assert all(len(params) == 2 for sql, params in db.queries if "SELECT to_jsonb(cv)" in sql)


def test_legacy_relations_recover_multiple_suppliers_and_separate_step_groups() -> None:
    db = ReadDatabase()
    db.cards = [stored(card("DER-1", holds_on=["field"]), canonical=False),
                stored(card("OWE-1", defines_terms=["field"])), stored(card("OWE-2", defines_terms=["field"]))]
    for step, premise in [("alternative-a", "OWE-1"), ("alternative-b", "OWE-2")]:
        db.steps.append({"step_id": step, "conclusion_claim_id": "DER-1", "conclusion_version": CURRENT,
                         "method": "stated_derivation", "grouping_origin": "declared_derivation", "verification_type": "reported_by_source"})
        db.premises.append({"step_id": step, "conclusion_version": CURRENT, "premise_claim_id": premise,
                            "premise_version": CURRENT, "edge_kind": "supplies_terms", "is_jointly_required": True})
    db.evidence = [{"claim_version": CURRENT, "claim_id": "DER-1", "evidence_role": "dag_statement", "source_path": "dag/derivation_dag.json",
                    "source_blob_sha256": "e" * 64, "line_start": 20, "line_end": 20}]
    value = Store(db).get_card_by_id(CURRENT, "DER-1").unwrap()
    assert [s["supplier_id"] for s in value["holds_on_definitions"]["field"]] == ["OWE-1", "OWE-2"]
    assert [s["step_id"] for s in value["inference_steps"]] == ["alternative-a", "alternative-b"]
    assert all(len(s["jointly_required_premises"]) == 1 for s in value["inference_steps"])
    assert value["source_spans"][0]["line_span"] == [20, 20]


def section(**changes: Any) -> dict[str, Any]:
    value = {"snapshot_revision": CURRENT, "section_id": "sec:claim", "source_path": "claim.md", "source_blob_sha256": "f" * 64,
             "line_span": [1, 4], "edition": "active_codex", "role": "derivation_text", "section_status": "ACTIVE",
             "asserted_claims": ["DER-1"], "holds_on": ["field"], "heading_path": ["DER-1"], "text": "Exact bounded source.",
             "embedding_text_sha256": "digest-a"}
    value.update(changes)
    return value


def chunk(ordinal: int, **changes: Any) -> dict[str, Any]:
    body = f"line {ordinal}"
    value = {**section(), "parent_section_id": "sec:claim", "chunk_id": f"chunk:{ordinal}", "chunk_ordinal": ordinal,
             "total_chunks_in_section": 2, "line_start": ordinal, "line_end": ordinal, "text": "context\n\n" + body, "raw_body": body}
    value.update(changes)
    return value


def test_section_reads_are_exact_bounded_and_do_not_expand_partial_legacy_parents() -> None:
    db = ReadDatabase()
    db.sections = [section()]
    store = Store(db)
    assert store.get_section_by_id(CURRENT, "sec:claim").unwrap() == db.sections[0]
    db.sections[0]["snapshot_revision"] = OLD
    # The table key and JSON payload can disagree independently of body size/hash.
    class WrongEdition(ReadDatabase):
        def execute(self, sql: str, params: tuple[Any, ...] = ()) -> Rows:
            if "section_id = %s" in sql:
                return Rows([(section(snapshot_revision=OLD),)])
            return super().execute(sql, params)
    assert Store(WrongEdition()).get_section_by_id(CURRENT, "sec:claim").is_err
    db.sections[0]["snapshot_revision"] = CURRENT
    db.sections[0]["text"] = "x" * 40000
    assert store.get_section_by_id(CURRENT, "sec:claim").unwrap() is None
    db.sections = []
    db.chunks = [chunk(1), chunk(2)]
    assert store.get_section_by_id(CURRENT, "sec:claim").unwrap()["text"] == "context\n\nline 1\nline 2"
    db.chunks = [chunk(2)]
    assert store.get_section_by_id(CURRENT, "sec:claim").unwrap() is None
    db.chunks = [chunk(i, total_chunks_in_section=17) for i in range(1, 18)]
    assert store.get_section_by_id(CURRENT, "sec:claim").unwrap() is None
    db.chunks = [chunk(1), chunk(2, source_blob_sha256="changed")]
    assert store.get_section_by_id(CURRENT, "sec:claim").unwrap() is None


def test_check_card_sections_require_real_heading_metadata_and_filter_generated_statements() -> None:
    db = ReadDatabase()
    db.sections = [section(), section(section_id="sec:generated", role="dag_statement")]
    store = Store(db)
    snapshot, rows = store.get_active_claim_sections(CURRENT, "claim.md").unwrap()
    assert snapshot == CURRENT and rows == [(json.dumps(["DER-1"]), json.dumps(["DER-1"]), 1, 4, "f" * 64)]
    db.sections = []
    db.chunks = [chunk(1, total_chunks_in_section=1)]
    result = store.get_active_claim_sections(CURRENT, "claim.md")
    assert result.is_err and "headings" in result.unwrap_err().message


def test_embedding_delta_uses_both_bounded_sections_and_chunks_without_vectors() -> None:
    db = ReadDatabase()
    db.sections = [section(snapshot_revision=OLD), section(section_id="sec:new", embedding_text_sha256="digest-b"),
                   section(section_id="sec:generated", role="generated_index", embedding_text_sha256="excluded")]
    db.chunks = [chunk(1, embedding_text_sha256="digest-a")]
    before, after, known, pairs = Store(db).get_active_embedding_hashes(OLD, CURRENT).unwrap()
    assert (before, after, known) == (OLD, CURRENT, {"digest-a"})
    assert pairs == [("digest-a", "chunk:1"), ("digest-b", "sec:new")]
    assert Store(db).get_active_embedding_hashes(OLD, DRAFT).is_err
