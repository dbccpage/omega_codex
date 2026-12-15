"""Opaque-box E2E tests for Feature Area F2: Null-Cone Critique & Proof Bundle.

Derived from ``GR_REVIEW_2026-11-26.md`` §4, §6 P5/P7, ``2_dag.json``, ``8_checks.py``,
``7_paper_rewritten_checks.py``, ``8_proofs.lean``, and ``records/source_manifest.json``.
AuthorityEffect: None.
"""

from __future__ import annotations

import json
import re
from pathlib import Path
from typing import Any

import pytest


def _read_nc(null_cone_dir: Path, rel: str) -> str:
    path = null_cone_dir / rel
    if not path.is_file():
        raise AssertionError(f"Missing null-cone artifact: {path}")
    return path.read_text(encoding="utf-8")


def _extract_reply_posts(text: str) -> list[str]:
    sections = re.findall(r"(?ms)^##\s+(?:Post\s+)?\d+[^\n]*\n+(.*?)(?=^##\s+|\Z)", text)
    posts: list[str] = []
    for sec in sections:
        cleaned = "\n".join(re.sub(r"^>\s?", "", ln) for ln in sec.splitlines()).strip()
        if cleaned:
            posts.append(cleaned)
    return posts


# ---------------------------------------------------------------------------
# Tier 1: Isolated Happy-Path Tests (10)
# ---------------------------------------------------------------------------


@pytest.mark.tier1
@pytest.mark.f2
def test_f2_t1_8_checks_replay_exits_zero(e2e: Any, null_cone_dir: Path) -> None:
    """Single-command deterministic replay ``py -3.12 8_checks.py`` passes."""
    proc = e2e.run_py312(["8_checks.py"], cwd=null_cone_dir)
    assert proc.returncode == 0, f"8_checks.py failed:\n{proc.stdout}\n{proc.stderr}"
    lines = [ln.strip() for ln in proc.stdout.splitlines() if ln.strip()]
    assert lines and lines[-1] == "ALL PASS", f"Expected trailing 'ALL PASS', got: {lines[-5:]}"
    fail_lines = [ln for ln in lines if ln.startswith("FAIL ")]
    assert not fail_lines, f"Unexpected FAIL lines: {fail_lines}"


@pytest.mark.tier1
@pytest.mark.f2
def test_f2_t1_8_checks_selftest_catches_all_traps(e2e: Any, null_cone_dir: Path) -> None:
    """``py -3.12 8_checks.py --selftest`` catches all 5 mutation traps."""
    proc = e2e.run_py312(["8_checks.py", "--selftest"], cwd=null_cone_dir, timeout=420.0)
    assert proc.returncode == 0, f"8_checks.py --selftest failed:\n{proc.stdout}\n{proc.stderr}"
    assert "ALL PASS" in proc.stdout, f"Selftest did not report ALL PASS:\n{proc.stdout}"
    for idx in range(1, 6):
        assert f"selftest {idx}" in proc.stdout.lower() or f"trap {idx}" in proc.stdout.lower() or (
            proc.stdout.count("PASS") >= 5
        ), f"Selftest trap {idx} pass confirmation missing:\n{proc.stdout}"


@pytest.mark.tier1
@pytest.mark.f2
def test_f2_t1_7_paper_rewritten_checks_exits_zero(e2e: Any, null_cone_dir: Path) -> None:
    """``py -3.12 7_paper_rewritten_checks.py`` exits 0 with ALL PASS."""
    proc = e2e.run_py312(["7_paper_rewritten_checks.py"], cwd=null_cone_dir)
    assert proc.returncode == 0, (
        f"7_paper_rewritten_checks.py failed:\n{proc.stdout}\n{proc.stderr}"
    )
    assert "ALL PASS" in proc.stdout, f"Missing ALL PASS:\n{proc.stdout}"
    assert not any(ln.startswith("FAIL ") for ln in proc.stdout.splitlines())


@pytest.mark.tier1
@pytest.mark.f2
def test_f2_t1_8_proofs_lean_compiles_core_standard_axioms(
    e2e: Any, null_cone_dir: Path
) -> None:
    """``8_proofs.lean`` compiles cleanly with Core Lean 4.33.0 and standard axioms only."""
    lean_file = null_cone_dir / "8_proofs.lean"
    proc = e2e.run_lean(lean_file, cwd=null_cone_dir)
    assert proc.returncode == 0, f"lean 8_proofs.lean failed:\n{proc.stdout}\n{proc.stderr}"
    issues = e2e.audit_lean_axioms_output(proc.stdout, proc.stderr)
    assert not issues, "8_proofs.lean compiler audit issues: " + "; ".join(issues)


@pytest.mark.tier1
@pytest.mark.f2
def test_f2_t1_rust_validate_claim_dag_exits_zero_and_matches_receipt(
    e2e: Any, null_cone_dir: Path, repo_root: Path
) -> None:
    """Rust ``validate_claim_dag`` passes on ``records/claim_dag.json`` and matches receipt."""
    dag_path = null_cone_dir / "records" / "claim_dag.json"
    receipt_path = null_cone_dir / "records" / "claim_dag_validation_receipt.json"
    proc = e2e.run_validate_claim_dag(dag_path, repo_root=repo_root)
    assert proc.returncode == 0, f"validate_claim_dag failed:\n{proc.stdout}\n{proc.stderr}"
    live: dict[str, Any] = json.loads(proc.stdout)
    saved: dict[str, Any] = json.loads(receipt_path.read_text(encoding="utf-8"))
    assert live["negative_controls"] == {
        "directed_cycle_refused": True,
        "duplicate_identity_refused": True,
        "missing_endpoint_refused": True,
    }
    assert live["validation"]["schema_version"] == "omega.wdp.architecture-dag.v1"
    live_sha = e2e.sha256_bytes(dag_path)
    assert live["input_sha256"] == live_sha
    assert saved["input_sha256"] == live_sha, (
        "records/claim_dag_validation_receipt.json input_sha256 is stale vs records/claim_dag.json"
    )


@pytest.mark.tier1
@pytest.mark.f2
def test_f2_t1_critique_retractions_taylor_smearing_and_subtraction(
    null_cone_dir: Path,
) -> None:
    """Critique files retire/narrow (4.34) Taylor, universal smearing, and D.2 omission."""
    review = _read_nc(null_cone_dir, "6_review_for_the_authors.md")
    dissection = _read_nc(null_cone_dir, "5_dissection.md")
    dag = json.loads(_read_nc(null_cone_dir, "2_dag.json"))
    assert "D.2" in review or "D.21" in review or "6.14" in review, (
        "6_review_for_the_authors.md must acknowledge Appendix D.2 local vacuum subtraction"
    )
    assert "D.2" in dissection or "D.21" in dissection, (
        "5_dissection.md must acknowledge Appendix D.2 local vacuum subtraction"
    )
    assert "A'''(0)" in review or "4.34" not in review or "retract" in review.lower() or (
        "withdrawn" in json.dumps(dag).lower()
    ), "False (4.34) Taylor G_N=0 objection must be retired or explicitly withdrawn"
    assert "kernel" in review.lower() or "on-shell" in review.lower() or (
        "subspace" in review.lower()
    ), "Smearing critique must test kernel/subspace preservation rather than universal failure"


@pytest.mark.tier1
@pytest.mark.f2
def test_f2_t1_critique_retractions_domain_angular_ks_and_six_questions(
    null_cone_dir: Path,
) -> None:
    """Infinite-mean/rescaling/KS objections are narrowed while 6 real questions remain."""
    review = _read_nc(null_cone_dir, "6_review_for_the_authors.md")
    rewritten = _read_nc(null_cone_dir, "7_paper_rewritten.md")
    combined = f"{review}\n{rewritten}".lower()
    for keyword in ("footnote 18", "gram", "5.71", "d.40", "bosonic", "disjoint"):
        assert keyword in combined, (
            f"Preserved substantive question marker {keyword!r} missing from critique/rewrite"
        )
    assert "markov" in combined or "1 - e/" in combined or "dense" in combined or (
        "1 - 2^{-n}" in combined or "2^n" in combined
    ), "Clock/angular section must retain bounded domain/Markov condition after retractions"


@pytest.mark.tier1
@pytest.mark.f2
def test_f2_t1_8_proofs_lean_names_honest_and_new_lemmas_present(null_cone_dir: Path) -> None:
    """``8_proofs.lean`` fixes overclaiming names and adds Gram/Markov spectral lemmas."""
    src = _read_nc(null_cone_dir, "8_proofs.lean")
    assert "theorem disjoint_cut_net_convergence_iff_summable" not in src, (
        "Overclaiming theorem name 'disjoint_cut_net_convergence_iff_summable' must be "
        "renamed honestly or replaced with an actual iff/net/summability theorem"
    )
    assert "theorem wormhole_defect_vanishes_iff_gram_factorizes" not in src, (
        "Overclaiming theorem name 'wormhole_defect_vanishes_iff_gram_factorizes' must be "
        "renamed honestly or proved over an actual Gram factorization matrix"
    )
    has_new_lemma = any(
        tok in src.lower() for tok in ("markov", "schur", "gram", "rank_bound", "projector")
    )
    assert has_new_lemma, (
        "8_proofs.lean must add Core Lean 4 Gram/Schur or spectral Markov lemmas"
    )


@pytest.mark.tier1
@pytest.mark.f2
def test_f2_t1_pinned_source_custody_and_reference_ledger(
    e2e: Any, null_cone_dir: Path
) -> None:
    """Pinned PDF bytes/SHA-256, 83 pages, and 84 references remain intact."""
    pdf_main = null_cone_dir / "3_paper.pdf"
    manifest = json.loads(_read_nc(null_cone_dir, "records/source_manifest.json"))
    assert not (null_cone_dir / "sources").exists(), (
        "Duplicate sources/ directory must remain removed (PR #596)"
    )
    assert e2e.sha256_bytes(pdf_main) == e2e.PINNED_3_PAPER_SHA256
    assert pdf_main.stat().st_size == 1979526
    assert manifest["source_file"] == "3_paper.pdf"
    assert manifest["original_workspace_file"] == (
        "experiments/general_relativity/algebraic_quantization_of_gravity_from_the_null_cone/3_paper.pdf"
    )
    assert manifest["sha256"] == e2e.PINNED_3_PAPER_SHA256
    assert manifest["pdf_pages"] == 83
    assert (
        e2e.sha256_bytes(null_cone_dir / "3_paper.md")
        == manifest["reading_edition_sha256"]
    )
    assert (
        e2e.sha256_bytes(null_cone_dir / "records" / "source_units.jsonl")
        == manifest["source_units_sha256"]
    )
    assert manifest["references_detected"] == 84
    assert manifest["citation_occurrences_detected"] == 141


@pytest.mark.tier1
@pytest.mark.f2
def test_f2_t1_typed_claim_reviews_zero_stale_and_hashes_valid(null_cone_dir: Path) -> None:
    """``records/typed_claim_reviews.json`` has zero stale/refuted claims."""
    reviews = json.loads(_read_nc(null_cone_dir, "records/typed_claim_reviews.json"))
    summary = reviews["summary"]
    counts = summary["counts"]
    assert counts["stale"] == 0, f"Stale claims present in typed_claim_reviews.json: {counts}"
    assert counts["refuted"] == 0, f"Refuted claims present: {counts}"
    assert counts["supported"] == summary["denominator"], f"Not all claims supported: {counts}"


# ---------------------------------------------------------------------------
# Tier 2: Boundary, Corner & Negative-Control Tests (10)
# ---------------------------------------------------------------------------


@pytest.mark.tier2
@pytest.mark.f2
def test_f2_t2_no_retired_taylor_or_smearing_or_hadamard_objections(
    null_cone_dir: Path,
) -> None:
    """Active critique/rewrite/posts contain zero retired Taylor/smearing/D.2 errors."""
    for name in ("6_review_for_the_authors.md", "7_paper_rewritten.md", "4_replies.md"):
        text = _read_nc(null_cone_dir, name)
        assert "setting g_n = 0 outside the derivative gives 0" not in text.lower(), (
            f"{name} still contains retired (4.34) Taylor objection"
        )
        assert "no local singularity subtraction is supplied" not in text.lower(), (
            f"{name} still claims no local singularity subtraction is supplied"
        )
        assert not re.search(
            r"(?i)fixed\s+smearing\s+(?:necessarily\s+)?breaks\s+the\s+linearized", text
        ), f"{name} still makes universal false smearing claim"


@pytest.mark.tier2
@pytest.mark.f2
def test_f2_t2_no_retired_infinite_mean_or_rescaling_objections(null_cone_dir: Path) -> None:
    """Active critique/rewrite/posts do not equate infinite mean to empty clock sector."""
    for name in ("6_review_for_the_authors.md", "7_paper_rewritten.md", "4_replies.md"):
        text = _read_nc(null_cone_dir, name).lower()
        assert not re.search(
            r"infinite\s+vacuum\s+mean\s+proves\s+the\s+finite-clock\s+sector\s+is\s+empty", text
        ), f"{name} still asserts infinite mean proves empty clock sector"
        assert not re.search(
            r"shrinking\s+classical\s+amplitudes\s+proves\s+infinitely\s+many\s+orthogonal", text
        ), f"{name} still asserts classical rescaling proves orthogonal quantum states"


@pytest.mark.tier2
@pytest.mark.f2
def test_f2_t2_rust_validate_claim_dag_rejects_duplicate_and_missing_endpoint(
    e2e: Any, null_cone_dir: Path, repo_root: Path, tmp_path: Path
) -> None:
    """Negative control: Rust ``validate_claim_dag`` rejects duplicate ID and missing endpoint."""
    base: list[dict[str, Any]] = json.loads(_read_nc(null_cone_dir, "records/claim_dag.json"))
    first_node = next(item for item in base if item.get("type") == "node")
    first_edge_idx = next(idx for idx, item in enumerate(base) if item.get("type") == "edge")

    dup_dag = json.loads(json.dumps(base))
    dup_dag.append(json.loads(json.dumps(first_node)))
    dup_path = tmp_path / "dup_dag.json"
    dup_path.write_text(json.dumps(dup_dag), encoding="utf-8")
    proc_dup = e2e.run_validate_claim_dag(dup_path, repo_root=repo_root)
    assert proc_dup.returncode != 0, "validate_claim_dag must reject duplicate node ID"

    miss_dag = json.loads(json.dumps(base))
    miss_dag[first_edge_idx]["to"] = "nonexistent_node_id"
    miss_path = tmp_path / "missing_endpoint_dag.json"
    miss_path.write_text(json.dumps(miss_dag), encoding="utf-8")
    proc_miss = e2e.run_validate_claim_dag(miss_path, repo_root=repo_root)
    assert proc_miss.returncode != 0, "validate_claim_dag must reject missing edge endpoint"


@pytest.mark.tier2
@pytest.mark.f2
def test_f2_t2_rust_validate_claim_dag_rejects_cycle_and_malformed_json(
    e2e: Any, null_cone_dir: Path, repo_root: Path, tmp_path: Path
) -> None:
    """Negative control: Rust ``validate_claim_dag`` rejects directed cycles and bad JSON."""
    base: list[dict[str, Any]] = json.loads(_read_nc(null_cone_dir, "records/claim_dag.json"))
    first_edge = next(item for item in base if item.get("type") == "edge")
    cyc_dag = json.loads(json.dumps(base))
    back_edge = json.loads(json.dumps(first_edge))
    back_edge["id"] = "back_edge_cycle"
    back_edge["from"] = first_edge["to"]
    back_edge["to"] = first_edge["from"]
    cyc_dag.append(back_edge)
    cyc_path = tmp_path / "cycle_dag.json"
    cyc_path.write_text(json.dumps(cyc_dag), encoding="utf-8")
    proc_cyc = e2e.run_validate_claim_dag(cyc_path, repo_root=repo_root)
    assert proc_cyc.returncode != 0, "validate_claim_dag must reject directed cycle"

    bad_path = tmp_path / "malformed.json"
    bad_path.write_text("{not valid json", encoding="utf-8")
    proc_bad = e2e.run_validate_claim_dag(bad_path, repo_root=repo_root)
    assert proc_bad.returncode != 0, "validate_claim_dag must reject malformed JSON"


@pytest.mark.tier2
@pytest.mark.f2
def test_f2_t2_null_cone_gram_check_handles_singular_and_rejects_indefinite(
    e2e: Any, null_cone_dir: Path, tmp_path: Path
) -> None:
    """Null-cone scripts/gram_audit.py verifies singular Schur and fails closed on bad Grams."""
    gram_script = null_cone_dir / "scripts" / "gram_audit.py"
    assert gram_script.is_file(), f"Missing null-cone Gram script: {gram_script}"

    proc_ok = e2e.run_py312(
        [str(gram_script), str(null_cone_dir / "records" / "gram_example.json")],
        cwd=null_cone_dir,
        temp_dir=tmp_path,
    )
    assert proc_ok.returncode == 0, f"gram_audit.py failed:\n{proc_ok.stdout}\n{proc_ok.stderr}"
    res = json.loads(proc_ok.stdout)
    assert res["rank_product"] == 2 and res["rank_total"] == 3
    assert res["additional_independent_directions"] == 1
    assert res["complete_for_supplied_connected_preparations"] is False
    assert res["residual_gram"] == [["0", "0", "0"], ["0", "1", "2"], ["0", "2", "4"]]

    indef_path = tmp_path / "indef_gram.json"
    indef_path.write_text(
        json.dumps({"gram": [["1", "2"], ["2", "1"]], "product_count": 1}),
        encoding="utf-8",
    )
    proc_indef = e2e.run_py312(
        [str(gram_script), str(indef_path)], cwd=null_cone_dir, temp_dir=tmp_path
    )
    assert proc_indef.returncode != 0, "gram_audit.py must reject indefinite Gram matrix"
    assert "positive semidefinite" in (proc_indef.stdout + proc_indef.stderr).lower()

    bool_path = tmp_path / "bool_gram.json"
    bool_path.write_text(
        json.dumps({"gram": [[True, False], [False, True]], "product_count": 1}),
        encoding="utf-8",
    )
    proc_bool = e2e.run_py312(
        [str(gram_script), str(bool_path)], cwd=null_cone_dir, temp_dir=tmp_path
    )
    assert proc_bool.returncode != 0, "gram_audit.py must reject boolean Gram entries"
    assert "boolean" in (proc_bool.stdout + proc_bool.stderr).lower()


@pytest.mark.tier2
@pytest.mark.f2
def test_f2_t2_8_proofs_lean_no_custom_axioms_sorry_or_native_decide(
    e2e: Any, null_cone_dir: Path
) -> None:
    """``8_proofs.lean`` source contains zero Mathlib, sorry, admit, native_decide, or axiom."""
    issues = e2e.audit_lean_file_source(null_cone_dir / "8_proofs.lean")
    assert not issues, "8_proofs.lean source violations: " + "; ".join(issues)


@pytest.mark.tier2
@pytest.mark.f2
def test_f2_t2_4_replies_character_budget_and_banned_vocabulary(
    e2e: Any, null_cone_dir: Path
) -> None:
    """``4_replies.md`` posts obey <=500 chars, >=100 link margin, and zero banned words."""
    replies = _read_nc(null_cone_dir, "4_replies.md")
    posts = _extract_reply_posts(replies)
    assert posts, "No posts extracted from 4_replies.md"
    banned = re.compile(
        r"\b(WDP|witness(?:ed)?|omega|anomalon|lean4?|chatgpt|deepseek|claude)\b",
        flags=re.IGNORECASE,
    )
    hype = re.compile(
        r"\b(" + "|".join(re.escape(w) for w in e2e.FORBIDDEN_HYPE_WORDS) + r")\b",
        flags=re.IGNORECASE,
    )
    for idx, body in enumerate(posts, start=1):
        assert len(body) <= 500, f"Post {idx} exceeds 500 chars ({len(body)})"
        stripped = re.sub(r'"[^"]*"', " ", body.replace("“", '"').replace("”", '"'))
        assert not banned.search(stripped), f"Post {idx} contains banned vocabulary"
        assert not hype.search(stripped), f"Post {idx} contains forbidden hype vocabulary"
    last_no_link = posts[-1].replace("[link]", "").strip()
    assert len(last_no_link) <= 400, (
        f"Final post leaves fewer than 100 chars for link (len={len(last_no_link)})"
    )


@pytest.mark.tier2
@pytest.mark.f2
def test_f2_t2_5_dissection_pdf_binding_and_no_replacement_glyphs(
    e2e: Any, null_cone_dir: Path
) -> None:
    """``5_dissection.pdf`` carries source-sha256 binding to ``5_dissection.md`` and zero U+FFFD."""
    import fitz

    pdf_path = null_cone_dir / "5_dissection.pdf"
    assert pdf_path.is_file(), f"Missing {pdf_path}"
    expected_prefix = f"source-sha256-{e2e.sha256_lf_text(null_cone_dir / '5_dissection.md')[:16]}"
    doc = fitz.open(str(pdf_path))
    try:
        keywords = (doc.metadata or {}).get("keywords", "")
        assert expected_prefix in keywords, (
            f"5_dissection.pdf keywords {keywords!r} missing {expected_prefix!r} "
            "(needs --pdf rebuild)"
        )
        for page_num, page in enumerate(doc, start=1):
            text = page.get_text("text")
            assert "\ufffd" not in text, f"Replacement glyph U+FFFD on page {page_num}"
    finally:
        doc.close()


@pytest.mark.tier2
@pytest.mark.f2
def test_f2_t2_typed_claim_mutation_triggers_stale_negative_control(
    e2e: Any, null_cone_dir: Path, repo_root: Path
) -> None:
    """Negative control: mutating a ``TypedClaim.statement`` flips ``stale`` from 0 to 1."""
    reviews_path = str(null_cone_dir / "records" / "typed_claim_reviews.json")
    script = (
        "import json\n"
        "from pathlib import Path\n"
        "from omega_engine_applications.omega_codex_apps.codex_papers.domain.models.paper_typing import "
        "ClaimReview, TypedClaim, review_summary\n"
        f"data = json.loads(Path({reviews_path!r}).read_text(encoding='utf-8'))\n"
        "claims = [TypedClaim.model_validate({k: v for k, v in c.items() "
        "if k != 'content_sha256'}) for c in data['claims']]\n"
        "reviews = [ClaimReview.model_validate(r) for r in data['reviews']]\n"
        "claims[0] = claims[0].model_copy(update={'statement': claims[0].statement + ' MUTATED'})\n"
        "summary = review_summary(claims, reviews)\n"
        "assert summary['counts']['stale'] == 1, summary\n"
        "print('STALE_OK')\n"
    )
    proc = e2e.run_py312(
        ["-c", script], cwd=repo_root, env_overrides={"PYTHONPATH": str(repo_root)}
    )
    assert proc.returncode == 0, f"Stale negative control failed:\n{proc.stdout}\n{proc.stderr}"
    assert "STALE_OK" in proc.stdout


@pytest.mark.tier2
@pytest.mark.f2
def test_f2_t2_two_cutoff_and_noncommuting_projector_checks_integrated(
    e2e: Any, null_cone_dir: Path, tmp_path: Path
) -> None:
    """Execute null-cone two-cutoff (L, K), [P_clock, P_Q], and spectral Markov rank checks."""
    script = (
        "import importlib\n"
        "c8 = importlib.import_module('8_checks')\n"
        "c7 = importlib.import_module('7_paper_rewritten_checks')\n"
        "r8 = c8.uv_zero_point_and_angular_blindness()\n"
        "r7 = c7.run_checks()\n"
        "for name, rows in (('8_checks', r8), ('7_paper_rewritten_checks', r7)):\n"
        "    assert rows and all(bool(ok) for ok, _ in rows), f'{name} failed: {rows}'\n"
        "    labels = '\\n'.join(msg.lower() for _, msg in rows)\n"
        "    assert 'two-cutoff (l,k)' in labels, f'{name} missing two-cutoff (L,K)'\n"
        "    assert '[p_clock, p_q] != 0' in labels, f'{name} missing [P_clock, P_Q] != 0'\n"
        "    assert 'spectral markov rank bound' in labels, f'{name} missing Markov rank bound'\n"
        "print('PROJECTOR_MARKOV_OK')\n"
    )
    proc = e2e.run_py312(["-c", script], cwd=null_cone_dir, temp_dir=tmp_path)
    assert proc.returncode == 0, (
        f"Projector/Markov integrated check failed:\n{proc.stdout}\n{proc.stderr}"
    )
    assert "PROJECTOR_MARKOV_OK" in proc.stdout
