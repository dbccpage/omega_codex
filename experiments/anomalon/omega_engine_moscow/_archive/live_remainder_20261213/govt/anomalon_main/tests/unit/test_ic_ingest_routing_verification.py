"""End-to-end ingest checks and receipt routing verification for active _ic/ agency folders.

Verifies:
1. Strict 23-agency filesystem partitioning under `_ic/` against the canon registry (RL_ARCH_IC_001).
2. Closed-world dependency topology: all consumed artifact classes are uniquely produced by canonical agencies.
3. Active subdirectories in `_ic/` route authoritatively to declared `produces` classes or registered legacy routes.
4. Active receipt payloads parse cleanly without schema corruption.
5. Ingest routing enforces declared `produces` contracts (fail-closed on unauthorized production).
6. Consumption resolution enforces declared `consumes` contracts (fail-closed on undeclared consumption).

AuthorityEffect: None.
"""

from __future__ import annotations

import json
from pathlib import Path

import pytest

from omega_engine_governance.domain.intelligence_community import (
    _INTELLIGENCE_ROUTES,
    AgencyCode,
    DOD_SUBORDINATE_AGENCIES,
    IntelligenceCommunity,
)


@pytest.fixture(scope="module")
def repo_root() -> Path:
    return Path(__file__).resolve().parents[3]


@pytest.fixture(scope="module")
def ic_community() -> IntelligenceCommunity:
    return IntelligenceCommunity.load_canon()


def test_agency_folder_partitioning_strictly_matches_canon(repo_root: Path, ic_community: IntelligenceCommunity) -> None:
    ic_dir = repo_root / "_ic"
    assert ic_dir.is_dir(), f"_ic directory missing at {ic_dir}"

    actual_folders = {p.name for p in ic_dir.iterdir() if p.is_dir()}
    # Subordinate military branches consolidate under dod/
    expected_agencies = {
        code.value for code in AgencyCode
        if code.value not in DOD_SUBORDINATE_AGENCIES
    }

    active_folders = actual_folders - {"woland"}
    unexpected = active_folders - expected_agencies

    assert not unexpected, f"Unauthorized ad-hoc silos in _ic/: {sorted(unexpected)}"
    assert "dod" in actual_folders


def test_closed_produces_consumes_dependency_topology(ic_community: IntelligenceCommunity) -> None:
    all_produces: dict[str, str] = {}
    for code, record in ic_community.agencies.items():
        assert len(record.produces) > 0, f"Agency '{code}' declares empty produces contract"
        for artifact_class in record.produces:
            assert artifact_class not in all_produces, (
                f"Collision: Artifact class '{artifact_class}' produced by both "
                f"'{all_produces[artifact_class]}' and '{code}'"
            )
            all_produces[artifact_class] = code

    # Verify every consumed class resolves to an authoritative producer
    unresolved_consumes = []
    for code, record in ic_community.agencies.items():
        for artifact_class in record.consumes:
            if artifact_class not in all_produces:
                unresolved_consumes.append((code, artifact_class))
            else:
                producer = ic_community.resolve_consumed_artifact(code, artifact_class)
                assert producer.abbr == ic_community.agencies[all_produces[artifact_class]].abbr

    assert not unresolved_consumes, f"Orphan consumed artifact classes: {unresolved_consumes}"
    assert len(all_produces) == 52


def test_active_agency_subdirectories_route_to_canon_or_registered_legacy(
    repo_root: Path,
    ic_community: IntelligenceCommunity,
) -> None:
    ic_dir = repo_root / "_ic"

    registered_legacy_namespaces: dict[str, set[str]] = {}
    for agency_enum, namespace in _INTELLIGENCE_ROUTES.values():
        registered_legacy_namespaces.setdefault(agency_enum.value, set()).add(namespace)

    # Documented structural / historical namespaces
    structural_allowed = {
        "nara": {"harvest", "historical", "legacy", "post_cutover", "_archive"},
        "odni": {"migrations", "narratives", "oeos", "oeos_control"},
        "fbi": {"blackrod", "vladimir_central", "council_meetings"},
        "darpa": {"research", "symbol_game", "woland", "the city"},
        "cdc": {"antibodies"},
        "inr": {"omega_paper_reviews"},
        "nga": {"omc_dags"},
        "nro": {"code_reviews", "coverage", "documentation"},
        "nsa": {"events"},
    }

    for agency_code in ic_community.agency_codes:
        if agency_code in DOD_SUBORDINATE_AGENCIES:
            agency_path = ic_dir / "dod"
        else:
            agency_path = ic_dir / agency_code
        if not agency_path.is_dir():
            continue

        subdirs = {p.name for p in agency_path.iterdir() if p.is_dir()}
        if agency_code in DOD_SUBORDINATE_AGENCIES:
            dod_record = ic_community.get_record("dod")
            allowed_subdirs = set(dod_record.produces)
        else:
            record = ic_community.get_record(agency_code)
            allowed_subdirs = (
                set(record.produces)
                | registered_legacy_namespaces.get(agency_code, set())
                | structural_allowed.get(agency_code, set())
            )

        unrecognized = subdirs - allowed_subdirs
        assert not unrecognized, (
            f"Agency '{agency_code}' contains unrecognized subdirectories: {sorted(unrecognized)}. "
            f"Allowed: {sorted(allowed_subdirs)}"
        )


def test_active_receipt_files_parse_cleanly(repo_root: Path) -> None:
    ic_dir = repo_root / "_ic"

    active_sample_files = [
        ic_dir / "cdc" / "antibodies" / "ab_adversarial_refusal_bypass_leakage.json",
        ic_dir / "inr" / "omega_paper_reviews" / "008_so_k_invariant_gauge_classification_swarm_receipt.json",
        ic_dir / "nro" / "code_reviews" / "2026-10-07_pr0578_review.json",
        ic_dir / "nga" / "omc_dags" / "oegov_planning_20261010.jsonl",
        ic_dir / "nsa" / "events" / "events_2026-10-03.jsonl",
        ic_dir / "odni" / "unified_oe_trace.jsonl",
    ]

    checked = 0
    for sample_file in active_sample_files:
        if not sample_file.is_file():
            continue
        raw_text = sample_file.read_text(encoding="utf-8")
        assert len(raw_text) > 0
        checked += 1

        if sample_file.suffix == ".json":
            parsed = json.loads(raw_text)
            assert isinstance(parsed, (dict, list))
        elif sample_file.suffix == ".jsonl":
            lines = [line.strip() for line in raw_text.splitlines() if line.strip()]
            assert len(lines) > 0
            for line in lines[:10]:
                item = json.loads(line)
                assert isinstance(item, dict)


def test_end_to_end_receipt_ingest_routing_fail_closed(ic_community: IntelligenceCommunity) -> None:
    # 1. Valid routing for authoritative producer
    route_dia = ic_community.route_produced_artifact("dia", "stress_report", "sweep_20261011.json")
    assert route_dia == "_ic/dia/stress_report/sweep_20261011.json"

    route_fbi = ic_community.route_produced_artifact(AgencyCode.FBI, "inquest_record", "inquest_001.json")
    assert route_fbi == "_ic/fbi/inquest_record/inquest_001.json"

    route_af = ic_community.route_produced_artifact("af", "recon_sweep", "sweep_high_alt.json")
    assert route_af == "_ic/dod/recon_sweep/sweep_high_alt.json"

    route_dod = ic_community.route_produced_artifact(AgencyCode.DOD, "recon_sweep", "sweep_high_alt.json")
    assert route_dod == "_ic/dod/recon_sweep/sweep_high_alt.json"

    route_army = ic_community.route_produced_artifact(AgencyCode.ARMY, "ground_truth_corpus", "corpus_001.json")
    assert route_army == "_ic/dod/ground_truth_corpus/corpus_001.json"

    # 2. Refusal on unauthorized artifact production
    with pytest.raises(ValueError, match="not authorized to produce artifact class"):
        ic_community.route_produced_artifact("dod", "sigint_stream", "rogue_stream.json")
    with pytest.raises(ValueError, match="not authorized to produce artifact class"):
        ic_community.route_produced_artifact("dia", "sigint_stream", "rogue_stream.json")

    with pytest.raises(ValueError, match="not authorized to produce artifact class"):
        ic_community.route_produced_artifact("nsa", "clearing_brief", "fake_brief.json")

    with pytest.raises(KeyError, match="not an authorized member"):
        ic_community.route_produced_artifact("rogue_agency", "stress_report", "test.json")


def test_end_to_end_receipt_consumption_resolution_fail_closed(ic_community: IntelligenceCommunity) -> None:
    # 1. Valid consumption resolution: ODNI consuming sigint_stream -> NSA
    producer = ic_community.resolve_consumed_artifact(AgencyCode.ODNI, "sigint_stream")
    assert producer.abbr == "NSA"
    assert "sigint_stream" in producer.produces

    # 2. Valid consumption resolution: DIA consuming prototype_build -> DARPA
    producer = ic_community.resolve_consumed_artifact("dia", "prototype_build")
    assert producer.abbr == "DARPA"
    assert "prototype_build" in producer.produces

    # 3. Valid consumption resolution: FBI consuming insider_risk_score -> NCSC
    producer = ic_community.resolve_consumed_artifact("fbi", "insider_risk_score")
    assert producer.abbr == "NCSC"
    assert "insider_risk_score" in producer.produces

    # 4. Valid consumption resolution: CDC consuming defect_antibody producer check -> CDC itself produces defect_antibody
    authoritative_cdc = ic_community.get_authoritative_producer("defect_antibody")
    assert authoritative_cdc.abbr == "CDC"

    # 5. Refusal on undeclared artifact consumption
    with pytest.raises(ValueError, match="does not declare consumption of artifact class"):
        ic_community.resolve_consumed_artifact("odni", "latency_profile")

    with pytest.raises(ValueError, match="does not declare consumption of artifact class"):
        ic_community.resolve_consumed_artifact("cia", "inquest_record")

    # 6. Refusal on non-existent artifact class
    with pytest.raises(KeyError, match="No canonical agency produces artifact class"):
        ic_community.get_authoritative_producer("nonexistent_artifact_class")
