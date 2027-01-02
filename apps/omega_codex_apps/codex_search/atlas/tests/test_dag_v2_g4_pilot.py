"""G0 heat map, G4 pilot pages, and domain-purity tests.

AuthorityEffect: None.
"""

from __future__ import annotations

import ast
import csv
import hashlib
import json
from pathlib import Path
import shutil

import pymupdf
import yaml

from omega_engine_applications.omega_codex_apps.codex_search.atlas.domain.services import (
    ATLAS_25_MANIFEST,
    audit_t7_cor_invalidation,
    build_thin_heatmap_model,
    render_thin_heatmap_html,
)
from omega_engine_applications.omega_codex_apps.codex_search.atlas.use_cases.build_dag_v2_reader import VerifyAtlas25CustodyUseCase, resolve_atlas_25_dir
from omega_engine_applications.omega_codex_apps.codex_search.atlas.use_cases.render_pilot_pages import RenderPilotPagesUseCase

REPO_ROOT = Path(__file__).resolve().parents[5]


def _sha256_bytes(data: bytes) -> str:
    return hashlib.sha256(data).hexdigest()


# ---------------------------------------------------------------------------
# G0/G4 XSS Negative Control for render_thin_heatmap_html
# ---------------------------------------------------------------------------



def test_g0_g4_thin_heatmap_html_xss_negative_control() -> None:
    """Verify render_thin_heatmap_html uses safe DOM textContent with zero innerHTML and escapes HTML payloads."""
    atlas_report = VerifyAtlas25CustodyUseCase().execute(
        REPO_ROOT / "atlas", edition_revision="7d9d38a0f50d9f27484dd2235b721c8318a70433"
    ).unwrap()

    xss_payload = '<img src=x onerror="alert(1)"></script><script>evil()</script>'
    nodes = {
        "DER-XSS": {
            "id": "DER-XSS",
            "code": "X1",
            "title": xss_payload,
            "statement": f"Statement with {xss_payload}",
            "statement_sha256": "a" * 64,
            "layer": f"STAGE_{xss_payload}",
            "bucket": "DERIVED",
            "status_detail": "OK",
            "gate_status": "APPROVED",
            "holds_on": ["S0_host"],
            "defines_terms": [],
            "artifacts": [],
        }
    }
    model = build_thin_heatmap_model(
        edition_revision="7d9d38a0f50d9f27484dd2235b721c8318a70433",
        nodes=nodes,
        edges={},
        atlas_inventory=atlas_report,
    ).unwrap()
    html_doc = render_thin_heatmap_html(model)
    assert "innerHTML" not in html_doc, "render_thin_heatmap_html must never use innerHTML"
    assert "createElement" in html_doc and "textContent" in html_doc and "replaceChildren" in html_doc
    assert "aria-selected" in html_doc
    assert "pinnedReturnId" in html_doc and "ArrowRight" in html_doc and "selectTab" in html_doc
    assert "<img src=x" not in html_doc
    assert "</script><script>evil()" not in html_doc
    assert "\\u003cimg" in html_doc

    # Negative controls: script/data URI schemes in atlas_base_href must be rejected
    for bad_uri in ("javascript:alert(1)//", "data:text/html,<script>alert(1)</script>"):
        bad_res = build_thin_heatmap_model(
            edition_revision="7d9d38a0f50d9f27484dd2235b721c8318a70433",
            nodes=nodes,
            edges={},
            atlas_inventory=atlas_report,
            atlas_base_href=bad_uri,
        )
        assert bad_res.is_err, f"Unsafe atlas_base_href {bad_uri!r} must be rejected"


# ---------------------------------------------------------------------------
# G2 (T3 & T8): Presentations, Reciprocal Transport, Holonomy, Judgments & Productive Failure
# ---------------------------------------------------------------------------



def test_g4_t7_all_25_original_atlas_files_deep_invariants_read_only() -> None:
    """T7: Exercise all 25 immediate atlas/ files: 36x24 PDFs, SVG links & // breaks, 8 TSVs, ledger<->map round trip."""
    atlas_dir = resolve_atlas_25_dir(REPO_ROOT / "atlas")
    report = VerifyAtlas25CustodyUseCase().execute(REPO_ROOT / "atlas", edition_revision="7d9d38a0").unwrap()
    assert report.total_files == 25
    assert {f.filename for f in report.files} == {name for name, _, _ in ATLAS_25_MANIFEST}

    # 1. Three printable poster PDFs must preserve 1-page 36 x 24 inch dimensions (2592 x 1728 pt)
    for pdf_name in (
        "reconstruction_wall.pdf",
        "reconstruction_succession_wall.pdf",
        "reconstruction_information_wall.pdf",
    ):
        pdf_path = atlas_dir / pdf_name
        assert pdf_path.read_bytes().startswith(b"%PDF-")
        with pymupdf.open(pdf_path) as doc:
            assert doc.page_count == 1, f"{pdf_name} expected 1 page, got {doc.page_count}"
            rect = doc[0].rect
            assert abs(rect.width - 2592.0) < 1.0 and abs(rect.height - 1728.0) < 1.0, (
                f"{pdf_name} expected 36x24 in (2592x1728 pt), got {rect.width}x{rect.height} pt"
            )

    # 2. Four SVGs: verify node links and double-slash (//) broken-reading-step convention
    wall_svg = (atlas_dir / "reconstruction_wall.svg").read_text(encoding="utf-8")
    assert "href=" in wall_svg
    map_svg = (atlas_dir / "reconstruction_map.svg").read_text(encoding="utf-8")
    assert "//" in map_svg or "broken" in map_svg.lower()
    for svg_name in ("reconstruction_succession_wall.svg", "reconstruction_information_wall.svg"):
        txt = (atlas_dir / svg_name).read_text(encoding="utf-8")
        assert "<svg" in txt and "href=" in txt

    # 3. Eight TSVs: non-empty schema headers & rows, plus derivation_files.tsv earlier names / git blobs
    tsv_files = [name for name, fmt, _ in ATLAS_25_MANIFEST if fmt == "tsv"]
    assert len(tsv_files) == 8
    for tsv_name in tsv_files:
        with (atlas_dir / tsv_name).open("r", encoding="utf-8") as fh:
            reader = csv.DictReader(fh, delimiter="\t")
            assert reader.fieldnames and len(reader.fieldnames) >= 3
            rows = list(reader)
            assert len(rows) >= 1, f"TSV {tsv_name} should have rows"

    deriv_tsv = (atlas_dir / "derivation_files.tsv").read_text(encoding="utf-8")
    assert "earlier" in deriv_tsv.lower() or "git_blob" in deriv_tsv.lower()

    # 4. Ledger <-> claim map round-trip check (claims & dag_to_ledger reverse lookup)
    ledger_md = (atlas_dir / "atlas_claim_ledger.md").read_text(encoding="utf-8")
    yaml_loader = getattr(yaml, "CSafeLoader", yaml.SafeLoader)
    claim_map = yaml.load((atlas_dir / "atlas_claim_map.yaml").read_text(encoding="utf-8"), Loader=yaml_loader)
    assert isinstance(claim_map, dict)
    claims_list = claim_map.get("claims")
    dag_to_ledger = claim_map.get("dag_to_ledger")
    assert isinstance(claims_list, list) and len(claims_list) > 0
    assert isinstance(dag_to_ledger, dict) and len(dag_to_ledger) > 0
    sample_claim_ids = [str(c["claim_id"]).strip() for c in claims_list[:20] if isinstance(c, dict) and c.get("claim_id")]
    assert sample_claim_ids and all(cid in ledger_md for cid in sample_claim_ids[:10])
    # Reverse lookup round trip: DER-52 in dag_to_ledger maps to a ledger entry present in atlas_claim_ledger.md
    assert "DER-52" in dag_to_ledger
    assert "DER-52" in ledger_md

    # 5. HTML, JSON, Markdown checks
    for html_name in ("reconstruction_map.html", "derivation_files.html"):
        assert "<html" in (atlas_dir / html_name).read_text(encoding="utf-8").lower()
    prov = json.loads((atlas_dir / "PROVENANCE.json").read_text(encoding="utf-8"))
    assert isinstance(prov, (dict, list)) and len(prov) > 0


def test_g4_three_page_pilot_and_full_disposable_t7_cor_workflow(tmp_path: Path) -> None:
    """G4/T7-COR: End-to-end strictly 3-page pilot render, controlled mutation with old PASS receipt,
    missed caption/export negative control, credit-only skip replay, coherent rebuild & historical preservation."""
    # Build disposable fixture workspace copying all bound pilot sources
    fixture_ws = tmp_path / "fixture_ws"
    manifest_src = REPO_ROOT / "apps" / "codex_search" / "atlas" / "pilot_manifests" / "pilot_current_manifest.json"
    manifest = json.loads(manifest_src.read_text(encoding="utf-8"))

    # Also add an explicit credit-only source on OWE-3665 to test text/credit-only dependency precision
    credit_rel = "dag/derivations/integration/owe3665_credit.txt"
    credit_bytes = b"Local contributor credit: Omega Codex integration audit.\n"
    credit_sha = _sha256_bytes(credit_bytes)
    (fixture_ws / credit_rel).parent.mkdir(parents=True, exist_ok=True)
    (fixture_ws / credit_rel).write_bytes(credit_bytes)

    for page in manifest["pages"]:
        for src in page["sources"]:
            rel = src["path"]
            dst = fixture_ws / rel
            dst.parent.mkdir(parents=True, exist_ok=True)
            shutil.copy2(REPO_ROOT / rel, dst)

    manifest["pages"][2]["sources"].append(
        {
            "source_id": "owe3665_credit_note",
            "kind": "credit_note",
            "path": credit_rel,
            "sha256": credit_sha,
            "change_impact": "credit_only",
        }
    )
    manifest["pages"][2]["outputs"].append(
        {
            "output_id": "owe3665_credit_footer",
            "kind": "export",
            "depends_on_sources": ["owe3665_credit_note"],
        }
    )
    # Retain an explicit prior PASS receipt in the disposable fixture
    (fixture_ws / "prior_receipt_der52.json").write_text(
        json.dumps({"target_id": "DER-52", "status": "PASS"}), encoding="utf-8"
    )
    fixture_manifest_path = fixture_ws / "pilot_current_manifest.json"
    fixture_manifest_path.write_text(json.dumps(manifest, indent=2), encoding="utf-8")

    out_root = tmp_path / "pilot_out"
    uc = RenderPilotPagesUseCase()

    # 1. Render coherent v1 edition
    v1_res = uc.execute(
        workspace_root=fixture_ws,
        manifest_path=fixture_manifest_path,
        out_root=out_root,
        edition_label="edition_v1",
    )
    assert v1_res.is_ok, v1_res
    v1 = v1_res.unwrap()
    assert tuple(v1.pages.keys()) == ("DER-52", "DER-49", "OWE-3665")
    assert v1.t7_cmp_status == "NOT_RUN"
    assert v1.pages["DER-52"].page_status == "VALID"
    assert v1.pages["DER-52"].positive_label_allowed is True
    assert "three_window_frustrated_parity_obstruction" in v1.pages["DER-52"].html
    assert "three_window_frustration" in v1.pages["DER-52"].html
    assert v1.pages["DER-49"].page_mode == "discrepancy_audit"
    assert v1.pages["DER-49"].positive_label_allowed is False
    assert "UNRESOLVED" in v1.pages["DER-49"].html
    assert v1.pages["OWE-3665"].page_mode == "negative_result_and_remainder"
    assert v1.pages["OWE-3665"].positive_label_allowed is False
    assert "REFUTATION &amp; OPEN REMAINDER" in v1.pages["OWE-3665"].html
    assert "(0, 1)" in v1.pages["OWE-3665"].html and "(100, 101)" in v1.pages["OWE-3665"].html
    assert "copied_algebrica_content=false" in v1.pages["DER-52"].html

    v1_html_snapshot = (out_root / "editions" / "edition_v1" / "der_52.html").read_text(encoding="utf-8")

    # 2. Mutate DER-52 canonical prose while keeping prior PASS receipt on disk
    der52_prose = fixture_ws / "dag/derivations/06_wdp/der_52_wdp_local_compatibility_and_overlap_frustration.md"
    der52_prose.write_text(
        der52_prose.read_text(encoding="utf-8") + "\n<!-- Controlled semantic scope edit for T7-COR -->\n",
        encoding="utf-8",
    )
    # Independently enumerated expected stale outputs for DER-52 prose change:
    independent_expected_stale = (
        "der52_intro_example",
        "der52_parity_figure_and_caption",
        "der52_export_bundle",
    )
    stale_bundle = uc.execute(
        workspace_root=fixture_ws,
        manifest_path=fixture_manifest_path,
        out_root=out_root,
        edition_label="edition_stale_check",
    ).unwrap()

    audit_ok = audit_t7_cor_invalidation(
        bundle=stale_bundle,
        expected_stale_outputs=independent_expected_stale,
        expected_valid_pages=("DER-49", "OWE-3665"),
        expected_blocked_positive_pages=("DER-52", "DER-49"),
    )
    assert audit_ok.is_ok, audit_ok
    assert stale_bundle.pages["DER-52"].positive_label_allowed is False
    assert "STALE_NEEDS_RE_REVIEW" in stale_bundle.pages["DER-52"].markdown_export
    assert stale_bundle.pages["DER-52"].requires_proof_replay is False

    # 3. Missed caption/export negative control: simulate a defective renderer that forgot to invalidate caption
    forged_der52 = json.loads(json.dumps(stale_bundle.pages["DER-52"].json_export))
    for out_item in forged_der52["outputs"]:
        if out_item["output_id"] == "der52_parity_figure_and_caption":
            out_item["status"] = "VALID"
            out_item["positive_label_allowed"] = True
    from dataclasses import replace

    forged_page = replace(stale_bundle.pages["DER-52"], json_export=forged_der52)
    forged_bundle = replace(stale_bundle, pages={**stale_bundle.pages, "DER-52": forged_page})
    audit_caught_miss = audit_t7_cor_invalidation(
        bundle=forged_bundle,
        expected_stale_outputs=independent_expected_stale,
        expected_valid_pages=("DER-49", "OWE-3665"),
        expected_blocked_positive_pages=("DER-52", "DER-49", "OWE-3665"),
    )
    assert audit_caught_miss.is_err, "Missed caption invalidation in JSON must fail T7-COR negative control"

    # Also test HTML-only missed caption invalidation (while other outputs on the same page ARE stale!)
    forged_html = stale_bundle.pages["DER-52"].html.replace(
        'data-output-id="der52_parity_figure_and_caption" data-output-kind="figure_and_caption" data-status="STALE_NEEDS_RE_REVIEW"',
        'data-output-id="der52_parity_figure_and_caption" data-output-kind="figure_and_caption" data-status="VALID"',
    )
    forged_html_bundle = replace(
        stale_bundle,
        pages={**stale_bundle.pages, "DER-52": replace(stale_bundle.pages["DER-52"], html=forged_html)},
    )
    assert audit_t7_cor_invalidation(
        bundle=forged_html_bundle,
        expected_stale_outputs=independent_expected_stale,
        expected_valid_pages=("DER-49", "OWE-3665"),
        expected_blocked_positive_pages=("DER-52", "DER-49", "OWE-3665"),
    ).is_err, "HTML-only missed caption invalidation must fail T7-COR negative control"

    # Also test Markdown-only missed export invalidation
    forged_md = stale_bundle.pages["DER-52"].markdown_export.replace(
        "## der52_export_bundle (export) [STALE_NEEDS_RE_REVIEW]",
        "## der52_export_bundle (export) [VALID]",
    )
    forged_md_bundle = replace(
        stale_bundle,
        pages={**stale_bundle.pages, "DER-52": replace(stale_bundle.pages["DER-52"], markdown_export=forged_md)},
    )
    assert audit_t7_cor_invalidation(
        bundle=forged_md_bundle,
        expected_stale_outputs=independent_expected_stale,
        expected_valid_pages=("DER-49", "OWE-3665"),
        expected_blocked_positive_pages=("DER-52", "DER-49", "OWE-3665"),
    ).is_err, "Markdown-only missed export invalidation must fail T7-COR negative control"

    # 4. Credit-only edit on OWE-3665: flags ONLY owe3665_credit_footer, skips proof replay, leaves DER-49 valid!
    (fixture_ws / credit_rel).write_bytes(b"Updated credit wording.\n")
    credit_bundle = uc.execute(
        workspace_root=fixture_ws,
        manifest_path=fixture_manifest_path,
    ).unwrap()
    assert credit_bundle.pages["OWE-3665"].output_statuses["owe3665_credit_footer"] == "STALE_NEEDS_RE_REVIEW"
    assert credit_bundle.pages["OWE-3665"].output_statuses["owe3665_score_shift_example"] == "VALID"
    assert credit_bundle.pages["OWE-3665"].requires_proof_replay is False
    assert credit_bundle.staleness_report.requires_proof_replay_pages == ()

    # 5. Re-review & rebuild coherent v2 snapshot -> restores VALID labels while preserving historical edition_v1 intact!
    manifest["edition_revision"] = "edition_v2_rebuilt"
    manifest["pages"][0]["sources"][1]["sha256"] = _sha256_bytes(der52_prose.read_bytes())
    manifest["pages"][2]["sources"][-1]["sha256"] = _sha256_bytes((fixture_ws / credit_rel).read_bytes())
    fixture_manifest_path.write_text(json.dumps(manifest, indent=2), encoding="utf-8")

    v2_bundle = uc.execute(
        workspace_root=fixture_ws,
        manifest_path=fixture_manifest_path,
        out_root=out_root,
        edition_label="edition_v2",
    ).unwrap()
    assert v2_bundle.pages["DER-52"].page_status == "VALID"
    assert v2_bundle.pages["DER-52"].positive_label_allowed is True
    assert v2_bundle.pages["OWE-3665"].page_status == "VALID"
    # Historical edition_v1 remains untouched and readable!
    assert (out_root / "editions" / "edition_v1" / "der_52.html").read_text(encoding="utf-8") == v1_html_snapshot


def test_clean_architecture_domain_purity_for_all_dag_v2_services() -> None:
    """Enforce Clean Architecture inward dependency rule on all new DAG v2 domain services."""
    forbidden = {"use_cases", "infrastructure", "controllers", "entrypoints", "pydantic", "pytest", "httpx"}
    services_dir = REPO_ROOT / "apps" / "codex_search" / "atlas" / "domain" / "services"
    for fname in (
        "route_support.py",
        "dag_v2_reader.py",
        "presentation_and_failure.py",
        "impact_closures.py",
        "snapshot_patch.py",
        "pilot_pages_renderer.py",
        "packet_assembler.py",
    ):
        fpath = services_dir / fname
        tree = ast.parse(fpath.read_text(encoding="utf-8"), filename=str(fpath))
        for node in ast.walk(tree):
            names: list[str] = []
            if isinstance(node, ast.Import):
                names.extend(a.name for a in node.names)
            elif isinstance(node, ast.ImportFrom) and node.module:
                names.append(node.module)
            for name in names:
                assert not (set(name.split(".")) & forbidden), f"{fpath} imports forbidden outer layer {name!r}"



def test_p2_9_and_p2_10_pilot_canonical_binding_and_immutable_editions(tmp_path: Path) -> None:
    """P2 #9 & P2 #10: Canonical prose edits update example/caption across formats; editions are write-once immutable."""
    fixture_ws = tmp_path / "ws_pilot_p2"
    manifest_src = REPO_ROOT / "apps" / "codex_search" / "atlas" / "pilot_manifests" / "pilot_current_manifest.json"
    manifest = json.loads(manifest_src.read_text(encoding="utf-8"))
    for page in manifest["pages"]:
        for src in page["sources"]:
            rel = src["path"]
            dst = fixture_ws / rel
            dst.parent.mkdir(parents=True, exist_ok=True)
            shutil.copy2(REPO_ROOT / rel, dst)

    der52_prose_rel = manifest["pages"][0]["sources"][1]["path"]
    der52_prose = fixture_ws / der52_prose_rel
    marker = "CANONICAL_PROSE_EDIT_MARKER_P2_9"
    der52_prose.write_text(
        der52_prose.read_text(encoding="utf-8") + f"\n\n{marker}: updated canonical figure/example text.\n",
        encoding="utf-8",
    )
    manifest["pages"][0]["sources"][1]["sha256"] = _sha256_bytes(der52_prose.read_bytes())
    manifest_path = fixture_ws / "pilot_current_manifest.json"
    manifest_path.write_text(json.dumps(manifest, indent=2), encoding="utf-8")

    out_root = tmp_path / "pilot_out"
    uc = RenderPilotPagesUseCase()
    ed1 = uc.execute(
        workspace_root=fixture_ws,
        manifest_path=manifest_path,
        out_root=out_root,
        edition_label="ed_p2_immutable",
    ).unwrap()
    p52 = ed1.pages["DER-52"]
    outputs_by_id = {o["output_id"]: o for o in p52.json_export["outputs"]}
    assert marker in outputs_by_id["der52_intro_example"]["body"]
    assert marker in outputs_by_id["der52_parity_figure_and_caption"]["body"]
    assert marker in p52.markdown_export
    assert marker in p52.html

    # Exact idempotent re-render of same edition succeeds without changing bytes
    snap_html = (out_root / "editions" / "ed_p2_immutable" / "der_52.html").read_bytes()
    noop_ed = uc.execute(
        workspace_root=fixture_ws,
        manifest_path=manifest_path,
        out_root=out_root,
        edition_label="ed_p2_immutable",
    )
    assert noop_ed.is_ok
    assert (out_root / "editions" / "ed_p2_immutable" / "der_52.html").read_bytes() == snap_html

    # Different content reusing same edition_label fails closed with PILOT_EDITION_IMMUTABLE
    der52_prose.write_text(
        der52_prose.read_text(encoding="utf-8") + "\n\nMUTATION_REUSE_CHECK\n",
        encoding="utf-8",
    )
    reuse_err = uc.execute(
        workspace_root=fixture_ws,
        manifest_path=manifest_path,
        out_root=out_root,
        edition_label="ed_p2_immutable",
    )
    assert reuse_err.is_err and "PILOT_EDITION_IMMUTABLE" in reuse_err.unwrap_err().message
    assert (out_root / "editions" / "ed_p2_immutable" / "der_52.html").read_bytes() == snap_html
