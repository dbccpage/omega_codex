"""G0 & G1 tests for AND-OR routes, criterion-sensitive closure, Atlas 25-file custody, pilot manifest & thin reader.

AuthorityEffect: None.
"""

from __future__ import annotations

import hashlib
import json
from pathlib import Path

from omega_engine_applications.omega_codex_apps.codex_search.atlas.domain.services import (
    ATLAS_25_MANIFEST,
    CorrespondenceStatus,
    ObligationEvidenceRecord,
    ObligationOutcomeKind,
    ProofRoute,
    SupportStatus,
    TerminalBase,
    build_thin_heatmap_model,
    compute_least_support_closure,
    evaluate_obligation_outcome,
    evaluate_pilot_staleness,
    parse_tfqm_routes_tsv,
    render_thin_heatmap_html,
    validate_pilot_source_manifest,
    verify_atlas_25_inventory,
)
from omega_engine_applications.omega_codex_apps.codex_search.atlas.use_cases.build_dag_v2_reader import (
    BuildDagV2ThinReaderUseCase,
    VerifyAtlas25CustodyUseCase,
    resolve_atlas_25_dir,
)

REPO_ROOT = Path(__file__).resolve().parents[5]


def _sha256_bytes(data: bytes) -> str:
    return hashlib.sha256(data).hexdigest()


def test_t2_least_fixed_point_and_or_routes_retraction_discharge_and_cycles() -> None:
    """T2: Joint AND premises, OR alternatives, unseeded cycle rejection, term discharge, and retraction."""
    bases = [
        TerminalBase(node_id="BASE-1", supplied_terms=("T_host", "T_r1")),
        TerminalBase(node_id="BASE-2", supplied_terms=("T_host",)),
        TerminalBase(node_id="BASE-ALT", supplied_terms=("T_alt",)),
        TerminalBase(node_id="TEMP-HYP", supplied_terms=("T_local_hyp",)),
    ]
    routes = [
        # Route 1: joint AND of BASE-1 + BASE-2 + TEMP-HYP, discharging T_local_hyp
        ProofRoute(
            route_id="R1",
            target_id="CLAIM-X",
            premise_ids=("BASE-1", "BASE-2", "TEMP-HYP"),
            rule_id="rule_joint_discharge",
            discharged_terms=("T_local_hyp",),
        ),
        # Route 2: independent alternative route using BASE-ALT only
        ProofRoute(
            route_id="R2",
            target_id="CLAIM-X",
            premise_ids=("BASE-ALT",),
            rule_id="rule_alt",
        ),
        # Route 3: correspondence mismatch blocks CLAIM-MISMATCH
        ProofRoute(
            route_id="R_BAD_CORR",
            target_id="CLAIM-MISMATCH",
            premise_ids=("BASE-1",),
            correspondence_status=CorrespondenceStatus.MISMATCH,
        ),
        # Unseeded cycle: CYC-A <-> CYC-B (must never support itself)
        ProofRoute(route_id="R_CYC_1", target_id="CYC-A", premise_ids=("CYC-B",)),
        ProofRoute(route_id="R_CYC_2", target_id="CYC-B", premise_ids=("CYC-A",)),
    ]

    full = compute_least_support_closure(snapshot_id="snap-1", terminal_bases=bases, routes=routes)
    assert full.is_supported("CLAIM-X")
    # Discharged local hypothesis must not leak into R1 remaining terms
    assert full.remaining_terms("CLAIM-X", "R1") == ("T_host", "T_r1")
    # Alternative route R2 must NOT be contaminated by R1's terms
    assert full.remaining_terms("CLAIM-X", "R2") == ("T_alt",)
    # Unseeded cycles remain unsupported
    assert full.nodes["CYC-A"].status == SupportStatus.UNSUPPORTED_IN_SNAPSHOT
    assert full.nodes["CYC-B"].status == SupportStatus.UNSUPPORTED_IN_SNAPSHOT
    # Correspondence mismatch blocks route
    assert full.nodes["CLAIM-MISMATCH"].status == SupportStatus.BLOCKED_CORRESPONDENCE

    # Retract 1 of the joint premises of R1 (BASE-2) -> R1 fails, CLAIM-X survives via R2 with ONLY T_alt!
    after_retract_one = compute_least_support_closure(
        snapshot_id="snap-2",
        terminal_bases=bases,
        routes=routes,
        retracted_nodes=frozenset({"BASE-2"}),
    )
    assert after_retract_one.is_supported("CLAIM-X")
    assert set(after_retract_one.nodes["CLAIM-X"].active_terms_by_route.keys()) == {"R2"}
    assert after_retract_one.remaining_terms("CLAIM-X", "R2") == ("T_alt",)

    # Retract the remaining alternative BASE-ALT -> UNSUPPORTED_IN_SNAPSHOT (not claimed false/refuted)
    after_retract_all = compute_least_support_closure(
        snapshot_id="snap-3",
        terminal_bases=bases,
        routes=routes,
        retracted_nodes=frozenset({"BASE-2", "BASE-ALT"}),
    )
    assert not after_retract_all.is_supported("CLAIM-X")
    assert after_retract_all.nodes["CLAIM-X"].status == SupportStatus.UNSUPPORTED_IN_SNAPSHOT


def test_t2_real_tfqm_multi_input_route_from_atlas_tsv() -> None:
    """T2: Parse real multi-input routes from atlas/reconstruction_tfqm.tsv and test joint-input retraction."""
    tsv_path = resolve_atlas_25_dir(REPO_ROOT / "atlas") / "reconstruction_tfqm.tsv"
    bases, routes = parse_tfqm_routes_tsv(tsv_path.read_text(encoding="utf-8"))
    multi_routes = [r for r in routes if len(r.premise_ids) >= 2 and r.reviewed]
    assert len(multi_routes) >= 50, f"Expected substantial real multi-input TFQM routes, found {len(multi_routes)}"

    target_route = next(r for r in multi_routes if r.route_id == "PG-R-SIX-OPS-TO-SUPPLY")
    assert target_route.premise_ids == ("PG-SIX-OPERATIONS", "PG-GEN-REGIME-EVENTS")
    assert target_route.target_id == "PG-GEN-SUPPLY-NO-OP"

    # With both joint premises supplied as bases, PG-GEN-SUPPLY-NO-OP is supported via PG-R-SIX-OPS-TO-SUPPLY
    local_bases = [
        TerminalBase(node_id=pid, supplied_terms=(f"tfqm:{pid}",))
        for pid in target_route.premise_ids
    ]
    ok_closure = compute_least_support_closure(
        snapshot_id="tfqm-test-ok",
        terminal_bases=local_bases,
        routes=[target_route],
    )
    assert ok_closure.is_supported("PG-GEN-SUPPLY-NO-OP")

    # Dropping one of the two joint premises drops support for the route
    retracted = compute_least_support_closure(
        snapshot_id="tfqm-test-retract",
        terminal_bases=local_bases,
        routes=[target_route],
        retracted_nodes=frozenset({target_route.premise_ids[0]}),
    )
    assert not retracted.is_supported("PG-GEN-SUPPLY-NO-OP")
    assert retracted.nodes["PG-GEN-SUPPLY-NO-OP"].status == SupportStatus.UNSUPPORTED_IN_SNAPSHOT


def test_t2_owe3665_criterion_sensitive_obligation_closure() -> None:
    """T2: OWE-3665 counterexample closes refutation criterion without closing positive bridge criterion."""
    evidence = [
        ObligationEvidenceRecord(
            evidence_id="EV-OWE3665-SHIFT",
            criterion_id="check_shift_invariance_of_threshold",
            outcome_kind=ObligationOutcomeKind.DECISIVE_NEGATIVE_REFUTATION,
            summary="Scores (0,1) pass threshold while order-preserving shift (100,101) fails under bound 2.",
            countermodel="(0,1) -> (100,101) under +100 preserves order but flips threshold outcome.",
            obstructed_inference="Equivalence of RelationallyAligned and threshold RelationalAlignment fails.",
            source_edition="7d9d38a0f50d9f27484dd2235b721c8318a70433",
        ),
        ObligationEvidenceRecord(
            evidence_id="EV-OWE3665-BRIDGE-REMAINDER",
            criterion_id="supply_report_grounded_dominance_bridge",
            outcome_kind=ObligationOutcomeKind.PARTIAL_PROGRESS,
            summary="Archived successor is structurally aligned but lacks report-grounded dominance.",
            remaining_terms=("report_grounded_dominance",),
            source_edition="7d9d38a0f50d9f27484dd2235b721c8318a70433",
        ),
    ]

    refutation = evaluate_obligation_outcome(
        obligation_id="OWE-3665",
        criterion_id="check_shift_invariance_of_threshold",
        evidence_records=evidence,
    )
    assert refutation.outcome_kind == ObligationOutcomeKind.DECISIVE_NEGATIVE_REFUTATION
    assert refutation.criterion_satisfied is True
    assert refutation.is_decisive_refutation is True
    assert refutation.is_positive_proof is False

    bridge = evaluate_obligation_outcome(
        obligation_id="OWE-3665",
        criterion_id="supply_report_grounded_dominance_bridge",
        evidence_records=evidence,
    )
    assert bridge.outcome_kind == ObligationOutcomeKind.PARTIAL_PROGRESS
    assert bridge.criterion_satisfied is False
    assert bridge.is_positive_proof is False


def test_g0_atlas_25_file_custody_on_disk_and_negative_controls() -> None:
    """G0/T7: Verify all 25 immediate regular files under atlas/ without altering any bytes."""
    verifier = VerifyAtlas25CustodyUseCase()
    res = verifier.execute(REPO_ROOT / "atlas", edition_revision="7d9d38a0f50d9f27484dd2235b721c8318a70433")
    assert res.is_ok, res
    report = res.unwrap()
    assert report.total_files == 25
    assert report.format_counts == {"html": 2, "json": 1, "md": 6, "pdf": 3, "svg": 4, "tsv": 8, "yaml": 1}

    # Negative control: missing one required file must fail closed
    partial_map = {rec.filename: (rec.byte_size, rec.sha256) for rec in report.files[:-1]}
    bad_missing = verify_atlas_25_inventory(edition_revision="test", observed_files=partial_map)
    assert bad_missing.is_err

    # Negative control: extra unexpected file must fail closed
    extra_map = {rec.filename: (rec.byte_size, rec.sha256) for rec in report.files}
    extra_map["unexpected_extra.md"] = (12, "a" * 64)
    bad_extra = verify_atlas_25_inventory(edition_revision="test", observed_files=extra_map)
    assert bad_extra.is_err


def test_g0_pilot_source_manifest_on_disk_and_t7_cor_staleness_control() -> None:
    """G0/T7-COR: Verify strictly 3-page pilot manifest against on-disk SHA-256 and test controlled staleness."""
    manifest_path = REPO_ROOT / "apps" / "codex_search" / "atlas" / "pilot_manifests" / "pilot_current_manifest.json"
    manifest = json.loads(manifest_path.read_text(encoding="utf-8"))

    val = validate_pilot_source_manifest(manifest)
    assert val.is_ok, val

    # Check every pinned source digest against actual on-disk bytes at current edition
    live_digests: dict[str, str] = {}
    for page in manifest["pages"]:
        for src in page["sources"]:
            p = REPO_ROOT / src["path"]
            assert p.is_file(), f"Missing bound source: {src['path']}"
            digest = _sha256_bytes(p.read_bytes())
            assert digest == src["sha256"], f"Digest drift on {src['path']}: expected {src['sha256']}, got {digest}"
            live_digests[src["path"]] = digest

    # Clean baseline: every page and output is VALID
    clean_res = evaluate_pilot_staleness(manifest, live_digests)
    assert clean_res.is_ok
    clean = clean_res.unwrap()
    assert all(st == "VALID" for st in clean.page_statuses.values())
    assert all(st == "VALID" for st in clean.output_statuses.values())
    assert clean.positive_label_blocked_pages == ()

    # T7-COR controlled semantic mutation on DER-52 prose (retaining prior receipts):
    # Every dependent DER-52 paragraph, figure/caption, and export becomes STALE_NEEDS_RE_REVIEW,
    # positive label is blocked on DER-52, and DER-49 / OWE-3665 stay VALID!
    mutated = dict(live_digests)
    mutated["dag/derivations/06_wdp/der_52_wdp_local_compatibility_and_overlap_frustration.md"] = "f" * 64
    stale_res = evaluate_pilot_staleness(manifest, mutated)
    assert stale_res.is_ok
    stale = stale_res.unwrap()
    assert stale.page_statuses["DER-52"] == "STALE_NEEDS_RE_REVIEW"
    assert stale.page_statuses["DER-49"] == "VALID"
    assert stale.page_statuses["OWE-3665"] == "VALID"
    assert stale.output_statuses["der52_intro_example"] == "STALE_NEEDS_RE_REVIEW"
    assert stale.output_statuses["der52_parity_figure_and_caption"] == "STALE_NEEDS_RE_REVIEW"
    assert stale.output_statuses["der52_export_bundle"] == "STALE_NEEDS_RE_REVIEW"
    assert stale.output_statuses["der52_evidence_panel"] == "VALID"
    assert "DER-52" in stale.positive_label_blocked_pages
    # Prose-only semantic edit does not force Lean/Rust formal proof replay unless formal_witness changed
    assert "DER-52" not in stale.requires_proof_replay_pages

    # Negative control: adding a 4th page must be refused by pilot scope fence
    four_page = json.loads(json.dumps(manifest))
    four_page["pages"].append(json.loads(json.dumps(manifest["pages"][0])))
    four_page["pages"][-1]["claim_id"] = "DER-9999"
    assert validate_pilot_source_manifest(four_page).is_err


def test_g0_thin_heatmap_reader_parameterized_and_separates_rust_impl_vs_checks(tmp_path: Path) -> None:
    """G0/T7: Parameterized horizontal heat map with per-edge status, 25 atlas links, unplaced node, and 6 tabs."""
    atlas_report = VerifyAtlas25CustodyUseCase().execute(
        REPO_ROOT / "atlas", edition_revision="7d9d38a0f50d9f27484dd2235b721c8318a70433"
    ).unwrap()

    # Load real DER-52, DER-49, OWE-3665 nodes plus one unplaced node
    nodes: dict[str, dict[str, object]] = {}
    for rel in (
        "dag/v2/nodes/b2/der-52.json",
        "dag/v2/nodes/b8/der-49.json",
        "dag/v2/nodes/a4/owe-3665.json",
    ):
        obj = json.loads((REPO_ROOT / rel).read_text(encoding="utf-8"))
        nodes[obj["id"]] = obj
    nodes["EXT-UNPLACED-1"] = {
        "id": "EXT-UNPLACED-1",
        "code": "EXT.1",
        "title": "Unplaced external result",
        "statement": "Unplaced external candidate.",
        "statement_sha256": "e" * 64,
        "bucket": "OWED",
        "status_detail": "OPEN_PROOF_OBLIGATION",
        "layer": "",
        "holds_on": [],
        "defines_terms": [],
        "artifacts": [],
        "gate_status": "OWED",
    }
    edges = {
        "EDGE::OWE-01::supplies_terms::DER-52": {
            "edge_id": "EDGE::OWE-01::supplies_terms::DER-52",
            "from_id": "OWE-01",
            "to_id": "DER-52",
            "kind": "supplies_terms",
            "is_deductive": True,
            "gate_status": "APPROVED",
            "note": "approved test edge",
        },
        "EDGE::DER-154::motivates_bridge::OWE-3665": {
            "edge_id": "EDGE::DER-154::motivates_bridge::OWE-3665",
            "from_id": "DER-154",
            "to_id": "OWE-3665",
            "kind": "motivates_bridge",
            "is_deductive": False,
            "gate_status": "LEGACY_UNATTESTED",
            "note": "context bridge",
        },
    }

    # Negative control: hardcoded workstation path must be rejected
    bad_href = build_thin_heatmap_model(
        edition_revision="7d9d38a0f50d9f27484dd2235b721c8318a70433",
        nodes=nodes,
        edges=edges,
        atlas_inventory=atlas_report,
        atlas_base_href="file:///C:/Users/a343o/atlas/",
    )
    assert bad_href.is_err

    model_res = build_thin_heatmap_model(
        edition_revision="7d9d38a0f50d9f27484dd2235b721c8318a70433",
        nodes=nodes,
        edges=edges,
        atlas_inventory=atlas_report,
        atlas_base_href="../../atlas/",
    )
    assert model_res.is_ok, model_res
    model = model_res.unwrap()
    assert model["tabs"] == ["Prose", "Math", "Lean", "Rust", "Connections", "Receipts"]
    assert model["edge_gate_status_counts"] == {"APPROVED": 1, "LEGACY_UNATTESTED": 1}
    assert len(model["atlas_files"]) == 25
    assert any(st["stage"] == "UNPLACED" for st in model["stages"])

    by_id = {n["id"]: n for n in model["nodes"]}
    assert by_id["DER-49"]["display_status"] == "mismatch"
    assert len(by_id["DER-52"]["media"]["rust_implementation"]) >= 1
    assert len(by_id["DER-52"]["media"]["rust_checks"]) >= 1

    html_doc = render_thin_heatmap_html(model)
    assert "file:///" not in html_doc
    assert "C:/Users/" not in html_doc
    assert "7d9d38a0f50d9f27484dd2235b721c8318a70433" in html_doc
    for fname, _, _ in ATLAS_25_MANIFEST:
        assert fname in html_doc

    # Exercise end-to-end BuildDagV2ThinReaderUseCase on a disposable workspace copy
    ws = tmp_path / "mini_ws"
    (ws / "atlas").mkdir(parents=True)
    for rec in atlas_report.files:
        (ws / "atlas" / rec.filename).write_bytes(b"fixture")
    (ws / "dag" / "v2" / "nodes").mkdir(parents=True)
    (ws / "dag" / "v2" / "edges").mkdir(parents=True)
    (ws / "dag" / "v2" / "nodes" / "der-52.json").write_text(json.dumps(nodes["DER-52"]), encoding="utf-8")
    (ws / "dag" / "v2" / "edges" / "e1.json").write_text(
        json.dumps(edges["EDGE::OWE-01::supplies_terms::DER-52"]), encoding="utf-8"
    )
    out_html = tmp_path / "reader.html"
    uc_res = BuildDagV2ThinReaderUseCase().execute(
        workspace_root=ws,
        edition_revision="7d9d38a0f50d9f27484dd2235b721c8318a70433",
        out_html_path=out_html,
    )
    assert uc_res.is_ok, uc_res
    assert out_html.is_file()
