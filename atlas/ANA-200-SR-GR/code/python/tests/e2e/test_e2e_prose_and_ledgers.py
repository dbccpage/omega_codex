"""Opaque-box E2E tests for Feature Area F1: GR prose, claim ledgers, and workspace docs.

Derived from ``GR_REVIEW_2026-11-26.md`` §§3.1–3.4, §5.3, §5.6, §10 and ``PROJECT.md``.
AuthorityEffect: None.
"""

from __future__ import annotations

import re
from pathlib import Path
from typing import Any

import pytest


def _read(path: Path) -> str:
    if not path.is_file():
        raise AssertionError(f"Expected manuscript or doc file does not exist: {path}")
    return path.read_text(encoding="utf-8")


def _strip_code_and_quotes(text: str) -> str:
    no_fences = re.sub(r"```[\s\S]*?```", " ", text)
    no_inline = re.sub(r"`[^`]*`", " ", no_fences)
    no_dquotes = re.sub(r'"[^"]*"', " ", no_inline)
    return re.sub(r"[“][^”]*[”]", " ", no_dquotes)


ACTIVE_M1_PROSE_FILES: tuple[str, ...] = (
    "constraint_closure_and_the_l1structure_of_physical_law.md",
    "constraint_closure_and_the_l1structure_of_physical_law_claim_ledger.md",
    "spectral_sequences_growth_filtration.md",
    "regge_wall_alpha_conjecture.md",
    "scaling_limits_on_l1_causal_lattice.md",
    "big_bang_and_the_gtoc_universe.md",
    "big_bang_and_the_gtoc_universe_claim_ledger.md",
    "salvage_assessment_20260802.md",
    "REGGE_WALK.md",
)


def _has_unqualified_match(
    text: str,
    pattern: str,
    pre_tokens: tuple[str, ...],
    post_tokens: tuple[str, ...],
    pre_win: int = 120,
    post_win: int = 120,
    flags: int = 0,
    include_match: bool = False,
) -> bool:
    for match in re.finditer(pattern, text, flags=flags):
        if include_match:
            window = text[max(0, match.start() - pre_win) : match.end() + post_win].lower()
            if any(tok in window for tok in (*pre_tokens, *post_tokens)):
                continue
        else:
            pre = text[max(0, match.start() - pre_win) : match.start()].lower()
            post = text[match.end() : match.end() + post_win].lower()
            if any(tok in pre for tok in pre_tokens) or any(tok in post for tok in post_tokens):
                continue
        return True
    return False


def _find_retired_prose_violations(text: str) -> list[str]:
    unconditional = (
        ("ω = d_0 s contradiction", r"non-exact\s+1-cochain[^.\n]*d_?0\s*s"),
        ("Hamber Kagel 2001", r"Hamber[^.\n]*Kagel[^.\n]*2001"),
        (
            "undirected path denial",
            r"(?i)edges\s+cannot\s+be\s+composed\s+into\s+paths\s+without\s+direction",
        ),
    )
    hits = [label for label, pat in unconditional if re.search(pat, text)]
    contextual = (
        (
            "unqualified strictly convex",
            r"strictly\s+convex",
            ("not ", "not\n", "not** ", "fails", "false"),
            ("only", "when", "if", "fails", "is false"),
            40,
            40,
            re.IGNORECASE,
            False,
        ),
        (
            "unretired 2pi+6piR boundary artifact",
            r"(?:2\s*(?:\\pi|π)\s*\+\s*(?:6\s*(?:\\pi|π)\s*R|4\s*n\s*(?:\\pi|π))|6\s*\+\s*18\s*R)",
            ("artifact", "spurious", "retire", "withdrawn", "false", "incorrect", "naive"),
            ("artifact", "spurious", "retire", "withdrawn", "false", "incorrect", "naive"),
            120,
            120,
            0,
            True,
        ),
        (
            "unqualified sum q_i = 0",
            r"(?:∑|\\sum)\s*q_?i\s*=\s*0",
            (
                "erratum",
                "2\\pi\\mathbb{z}",
                "2πℤ",
                "2\\pi \\mathbb{z}",
                "open ",
                "irrational",
                "refuted",
                "not ",
            ),
            (
                "erratum",
                "2\\pi\\mathbb{z}",
                "2πℤ",
                "2\\pi \\mathbb{z}",
                "open ",
                "irrational",
                "refuted",
                "not ",
            ),
            160,
            260,
            0,
            True,
        ),
        (
            "unwithdrawn scalar linearized Bianchi",
            r"(?:Theorem\s+3\.2\s*\(\s*3\s*\)|"
            r"linearized[^.\n]*d_2\s*(?:\\varepsilon|ε|eps)\s*=\s*0|"
            r"d_2\s*(?:\\varepsilon|ε|eps)\s*=\s*0[^.\n]*global)",
            (
                "retired",
                "falsified",
                "false",
                "withdrawn",
                "fails",
                "failing",
                "refut",
                "not ",
                "bivector",
                "matrix-valued",
            ),
            (
                "retired",
                "falsified",
                "false",
                "withdrawn",
                "fails",
                "failing",
                "refut",
                "not ",
                "bivector",
                "matrix-valued",
            ),
            120,
            160,
            0,
            True,
        ),
    )
    for label, pat, pre_toks, post_toks, pre_w, post_w, flg, inc_match in contextual:
        if _has_unqualified_match(
            text, pat, pre_toks, post_toks, pre_w, post_w, flg, include_match=inc_match
        ):
            hits.append(label)
    return hits


# ---------------------------------------------------------------------------
# Tier 1: Isolated Happy-Path Tests (10)
# ---------------------------------------------------------------------------


@pytest.mark.tier1
@pytest.mark.f1
def test_f1_t1_gr002_bianchi_retired_and_freudenthal_documented(exp_root: Path) -> None:
    """GR-002 and its ledger retire linearized scalar Bianchi and cite Freudenthal."""
    paper = _read(exp_root / "constraint_closure_and_the_l1structure_of_physical_law.md")
    ledger = _read(
        exp_root / "constraint_closure_and_the_l1structure_of_physical_law_claim_ledger.md"
    )
    assert "Freudenthal" in paper, "GR-002 must document the Freudenthal 4-torus counterexample"
    assert re.search(r"1\s*\+\s*(?:\\sqrt\{?3\}?|√3)/2", paper), (
        "GR-002 must record the nonzero d/dt(d_2 eps) = 1 + sqrt(3)/2 derivative"
    )
    assert re.search(r"T_h\s*U_h|T_h.*U_h.*T_h\^\{?-1\}?", paper), (
        "GR-002 §3.2 must express exact non-abelian Bianchi with frame transport T_h U_h T_h^{-1}"
    )
    assert "dual" in paper.lower() and "hinge" in paper.lower(), (
        "GR-002 §3.2 must tie exact 4D Bianchi to dual-cell hinges around an edge"
    )
    thm32_lines = [ln for ln in ledger.splitlines() if "GR-THM-3.2" in ln]
    assert thm32_lines, "Claim ledger must retain GR-THM-3.2 row"
    assert any(
        tok in thm32_lines[0].lower()
        for tok in ("withdrawn", "retired", "retracted", "bivector", "non-abelian", "matrix")
    ), f"GR-THM-3.2 ledger row still endorses scalar linearized Bianchi: {thm32_lines[0]}"


@pytest.mark.tier1
@pytest.mark.f1
def test_f1_t1_gr002_bibliography_repaired(exp_root: Path) -> None:
    """GR-002 §10 bibliography cites Hamber-Kagel (2004), Bahr-Dittrich (2009), Roberts (1999)."""
    paper = _read(exp_root / "constraint_closure_and_the_l1structure_of_physical_law.md")
    assert "2004" in paper and "5915" in paper, (
        "Bibliography must cite Hamber & Kagel (2004), Class. Quantum Grav. 21, 5915-5947"
    )
    assert "0905.1670" in paper and "Broken" in paper and "225011" in paper, (
        "Bibliography must fix Bahr & Dittrich arXiv:0905.1670 title/journal (CQG 26, 225011)"
    )
    assert "Roberts" in paper and "1999" in paper and ("Geometry" in paper or "Geom." in paper), (
        "Bibliography must cite Roberts (1999), Geometry & Topology 3, 21-66"
    )


@pytest.mark.tier1
@pytest.mark.f1
def test_f1_t1_gr002_small_repairs_convexity_higgs_and_6j(exp_root: Path) -> None:
    """GR-002 §8.6 convexity/c=0/Higgs scope and §6.2 Roberts exterior-angle convention."""
    paper = _read(exp_root / "constraint_closure_and_the_l1structure_of_physical_law.md")
    ledger = _read(
        exp_root / "constraint_closure_and_the_l1structure_of_physical_law_claim_ledger.md"
    )
    assert "c = 0" in paper or "c=0" in paper or "Phi(\\omega) = 0" in paper or "c > 0" in paper, (
        "GR-002 §8.6 must distinguish c > 0 (unique min at 0) from c = 0 (flat zero ray)"
    )
    assert "fixed" in paper.lower() and "nonlinear" in paper.lower(), (
        "GR-002 §8.6 must scope Higgs no-double-well to fixed linear ray, "
        "excluding nonlinear families"
    )
    assert "exterior" in paper.lower(), (
        "GR-002 §6.2 must clarify Roberts exterior-angle (pi - theta_e) phase convention"
    )
    assert "GR-THM-8.6" in ledger and ("c > 0" in ledger or "convex" in ledger.lower()), (
        "GR-002 ledger GR-THM-8.6 must reflect convex/c>0 scoping"
    )


@pytest.mark.tier1
@pytest.mark.f1
def test_f1_t1_gr002_wdw_delta4_schlafli_and_lp_gap(exp_root: Path) -> None:
    """GR-002 reconciles ∂Δ⁴ 51.8061411, Schläfli pathwise ∫‖J̇‖₁, and §9 LP gap/py -3.12."""
    paper = _read(exp_root / "constraint_closure_and_the_l1structure_of_physical_law.md")
    has_51 = "51.8061411" in paper or "51.806" in paper
    has_explicit_2x = "103.612282" in paper and bool(
        re.search(r"(?i)(?:2\s*[×\*]|factor\s+of\s+2|twice|doubl)", paper)
    )
    assert has_51 or has_explicit_2x, (
        "GR-002 §4.3/§8.3 must report 51.8061411 (-10.361228/vertex) or declare explicit 2x factor"
    )
    assert re.search(r"\\dot\{?J\}?|\\int.*J|monotone|straight", paper), (
        "GR-002 Theorem 6.1(2) must state path integral vs straight/monotone path hypothesis"
    )
    assert "py -3.12" in paper or "3.12" in paper, (
        "GR-002 §9 must specify Python 3.12 (not stale Python 3.14)"
    )


@pytest.mark.tier1
@pytest.mark.f1
def test_f1_t1_spectral_sequences_contradiction_fixed_and_rebuilt(exp_root: Path) -> None:
    """spectral_sequences_growth_filtration.md removes ω=d₀s and rebuilds around contractivity."""
    text = _read(exp_root / "spectral_sequences_growth_filtration.md")
    assert not re.search(r"non-exact\s+1-cochain[^.\n]*d_?0\s*s", text), (
        "Line 12 self-contradiction 'non-exact 1-cochain ω = d_0 s' must be removed"
    )
    assert "i^*" in text or "i^\\ast" in text or "restriction" in text.lower(), (
        "Spectral note must state restriction contractivity Phi_K(i* omega') <= Phi_{K'}(omega')"
    )
    assert "H^{k+1}(K', K)" in text or "H^{k+1}(K',K)" in text or "relative" in text.lower(), (
        "Spectral note must include pair long exact sequence / relative cohomology H^{k+1}(K', K)"
    )
    assert "Z/4" in text or "\\mathbb{Z}/4" in text or "extension" in text.lower(), (
        "Spectral note must record integral extension ambiguity (Z/4 vs Z/2 + Z/2)"
    )
    assert ("loss" in text.lower() and "L_{G" in text) or "cocycle" in text.lower(), (
        "Spectral note must include compositional loss accounting"
    )


@pytest.mark.tier1
@pytest.mark.f1
def test_f1_t1_alpha_wall_prose_repaired(exp_root: Path) -> None:
    """regge_wall_alpha_conjecture.md applies π-∑θ turning (2π total) and retires 137 claims."""
    text = _read(exp_root / "regge_wall_alpha_conjecture.md")
    assert ("\\pi - \\sum" in text or "π - ∑" in text or "pi - sum" in text.lower()) and (
        "2\\pi" in text or "2π" in text
    ), "Wall conjecture must distinguish boundary turning (pi - sum theta) yielding 2*pi total"
    assert "\\pi/3" in text or "π/3" in text or "pi/3" in text.lower(), (
        "Wall conjecture must note equilateral pi/3 unweighted finiteness constraint"
    )
    assert "right *category* of answer" not in text and "right category of answer" not in text, (
        "Wall conjecture must retire 'right category of answer' numerical-proximity claim"
    )


@pytest.mark.tier1
@pytest.mark.f1
def test_f1_t1_scaling_limits_prose_repaired(exp_root: Path) -> None:
    """``scaling_limits_on_l1_causal_lattice.md`` fixes (-1)^p, anisotropy, Brewin-Gentle."""
    text = _read(exp_root / "scaling_limits_on_l1_causal_lattice.md")
    assert "(-1)^" in text or "(-1)^{\\" in text, (
        "Scaling note §7 must include graded tensor differential sign (-1)^p / (-1)^deg(x)"
    )
    assert "anisotrop" in text.lower() or "phi(\\nabla" in text or "7/5" in text, (
        "Scaling note §9 must declare anisotropy phi(nabla s) (e.g. (3/5,4/5) -> 7/5)"
    )
    assert "Brewin" in text and "Gentle" in text, (
        "Scaling note must cite Brewin-Gentle convergence vs residual distinction"
    )


@pytest.mark.tier1
@pytest.mark.f1
def test_f1_t1_big_bang_salvage_and_regge_walk_repaired(exp_root: Path) -> None:
    """Big Bang, Salvage §Keep 3, and REGGE_WALK incorporate review corrections."""
    big_bang = _read(exp_root / "big_bang_and_the_gtoc_universe.md")
    salvage = _read(exp_root / "salvage_assessment_20260802.md")
    walk = _read(exp_root / "REGGE_WALK.md")
    assert "edges cannot be composed into paths without direction" not in big_bang.lower(), (
        "Big Bang must remove false claim that undirected edges cannot form paths"
    )
    assert "2\\pi\\mathbb{Z}" in salvage or "2πℤ" in salvage or "2\\pi \\mathbb{Z}" in salvage, (
        "Salvage assessment §Keep 3 must qualify phase closure as theta * sum q_i in 2*pi*Z"
    )
    assert "U^{-1}" in walk or "U⁻¹" in walk, (
        "REGGE_WALK.md must document generic non-involutory metric return U != U^{-1}"
    )
    assert "Spin(2)" in walk, (
        "REGGE_WALK.md must document Spin(2) order-4 lift vs SO(2) order-2 return"
    )


@pytest.mark.tier1
@pytest.mark.f1
def test_f1_t1_workspace_docs_and_ps1_valid(exp_root: Path) -> None:
    """code/run_notebook.ps1 and code/README.md match active src/gr_l1 and speculative/ layout."""
    ps1 = _read(exp_root / "code" / "run_notebook.ps1")
    code_readme = _read(exp_root / "code" / "README.md")
    assert "py -3.12" in ps1, "run_notebook.ps1 must invoke 'py -3.12' instead of bare 'python'"
    assert "gr_l1.entrypoints.run_notebook" in ps1 or (
        exp_root / "code" / "python" / "entrypoints" / "run_notebook.py"
    ).is_file(), "run_notebook.ps1 must target existing gr_l1.entrypoints.run_notebook"
    assert "$PSScriptRoot\\run_notebook.py" not in ps1, (
        "run_notebook.ps1 must not point to nonexistent code/run_notebook.py"
    )
    assert "src/gr_l1" in code_readme or "gr_l1" in code_readme, (
        "code/README.md must document the src/gr_l1 Clean Architecture layout"
    )
    assert "latest_dda_trace.json" not in code_readme, (
        "code/README.md must reference latest_ddc_trace.json, not nonexistent latest_dda_trace.json"
    )
    assert (exp_root / "speculative").is_dir(), "Expected speculative/ directory under exp_root"


@pytest.mark.tier1
@pytest.mark.f1
def test_f1_t1_historical_artifacts_preserved(e2e: Any, exp_root: Path) -> None:
    """Pinned review markdown and historical toy ledger remain preserved."""
    review_md = exp_root / "GR_REVIEW_2026-11-26.md"
    toy_ledger = _read(exp_root / "constraint_closure_l1_toy_model_claim_ledger.md")
    assert e2e.sha256_bytes(review_md) == e2e.PINNED_GR_REVIEW_SHA256, (
        "GR_REVIEW_2026-11-26.md was modified (pinned SHA-256 mismatch)"
    )
    assert "FAILED" in toy_ledger and "PROXIMITY" in toy_ledger and "KILL" in toy_ledger, (
        "Historical constraint_closure_l1_toy_model_claim_ledger.md must keep FAILED/PROXIMITY/KILL"
    )
    claim_rows = [ln for ln in toy_ledger.splitlines() if ln.startswith("| HELL-")]
    assert claim_rows, "Expected HELL-* claim rows in historical toy ledger"
    for row in claim_rows:
        cols = [c.strip() for c in row.strip("|").split("|")]
        status_col = cols[3] if len(cols) > 3 else ""
        assert "PROVED" not in status_col, (
            f"Historical toy ledger row received unverified PROVED promotion: {row}"
        )


# ---------------------------------------------------------------------------
# Tier 2: Boundary, Corner & Negative-Control Tests (10)
# ---------------------------------------------------------------------------


@pytest.mark.tier2
@pytest.mark.f1
def test_f1_t2_no_retired_scalar_bianchi_or_strict_convex_unwithdrawn(exp_root: Path) -> None:
    """GR-002 retains zero unwithdrawn scalar linearized Bianchi, strict convexity, or Py 3.14."""
    paper = _read(exp_root / "constraint_closure_and_the_l1structure_of_physical_law.md")
    ledger = _read(
        exp_root / "constraint_closure_and_the_l1structure_of_physical_law_claim_ledger.md"
    )
    assert not re.search(r"Python\s+3\.14\b", paper), "Stale 'Python 3.14' reference remains"
    assert not re.search(r"(?i)falsifies\s+Theorem\s+5\.1", paper), (
        "Floating LP gap must not claim 'falsifies Theorem 5.1'"
    )
    for match in re.finditer(r"strictly\s+convex", paper, flags=re.IGNORECASE):
        ctx = paper[max(0, match.start() - 80) : match.end() + 80].lower()
        assert any(
            neg in ctx for neg in ("not strictly convex", "not\nstrictly convex", "fails", "false")
        ), f"Unqualified 'strictly convex' left standing in context: {ctx!r}"
    paper_hits = _find_retired_prose_violations(paper)
    assert not paper_hits, f"Retired prose violations in GR-002: {paper_hits}"
    ledger_hits = _find_retired_prose_violations(ledger)
    assert not ledger_hits, f"Retired prose violations in GR-002 ledger: {ledger_hits}"


@pytest.mark.tier2
@pytest.mark.f1
def test_f1_t2_no_retired_spectral_wall_bigbang_salvage_claims(exp_root: Path) -> None:
    """Retired false claims are absent from spectral, wall, big_bang, and salvage prose."""
    spectral = _read(exp_root / "spectral_sequences_growth_filtration.md")
    wall = _read(exp_root / "regge_wall_alpha_conjecture.md")
    big_bang = _read(exp_root / "big_bang_and_the_gtoc_universe.md")
    salvage = _read(exp_root / "salvage_assessment_20260802.md")
    assert not re.search(
        r"stop\s+when\s+\\Phi[^\n]*is\s+exactly\s+the\s+computation\s+of\s+E_\\infty",
        spectral,
        flags=re.IGNORECASE,
    ), "Retired Phi-stopping == E_infty claim remains in spectral note"
    assert not re.search(
        r"That\s+is\s+\*\*exactly\*\*\s+the\s+right\s+\*category\*\s+of\s+answer", wall
    ), "Retired 'right category of answer' claim remains in alpha-wall note"
    assert "edges cannot be composed into paths without direction" not in big_bang.lower(), (
        "Retired undirected-path denial remains in big_bang manuscript"
    )
    assert not re.search(r"Exact\s+loop\s+phase\s+balance\s+\\sum\s+q_i\s*=\s*0", salvage), (
        "Unqualified 'Exact loop phase balance sum q_i = 0' remains in salvage_assessment"
    )
    for name, doc in (
        ("spectral", spectral),
        ("wall", wall),
        ("big_bang", big_bang),
        ("salvage", salvage),
    ):
        hits = _find_retired_prose_violations(doc)
        assert not hits, f"Retired prose violations in {name}: {hits}"


@pytest.mark.tier2
@pytest.mark.f1
def test_f1_t2_claim_hygiene_forbidden_hype_words(e2e: Any, exp_root: Path) -> None:
    """Active edited GR manuscripts avoid unqualified AGENTS.md forbidden hype words."""
    violations: list[str] = []
    hype_re = re.compile(
        r"(?<!not\s)(?<!never\s)(?<!neither\s)\b("
        + "|".join(re.escape(w) for w in e2e.FORBIDDEN_HYPE_WORDS)
        + r")\b",
        flags=re.IGNORECASE,
    )
    neg_re = re.compile(
        r"\b(not|no|cannot|neither|never|does not|do not|fail|fails|"
        r"refute|refutes|without|retired|withdrawn|false)\b",
        flags=re.IGNORECASE,
    )
    for rel in ACTIVE_M1_PROSE_FILES:
        cleaned = _strip_code_and_quotes(_read(exp_root / rel))
        for sent in re.split(r"(?<=[.!?])\s+|\n+", cleaned):
            m = hype_re.search(sent)
            if m and not neg_re.search(sent):
                violations.append(f"{rel}: {m.group(0)!r} in {sent.strip()!r}")
    assert not violations, "Claim Hygiene forbidden hype words found:\n" + "\n".join(violations)


@pytest.mark.tier2
@pytest.mark.f1
def test_f1_t2_ledger_to_file_links_resolve(exp_root: Path) -> None:
    """Relative markdown links in updated ledgers and REGGE_WALK resolve to real files."""
    link_re = re.compile(r"\[[^\]]+\]\(([^)#]+)(?:#[^)]+)?\)")
    targets = (
        exp_root / "constraint_closure_and_the_l1structure_of_physical_law_claim_ledger.md",
        exp_root / "big_bang_and_the_gtoc_universe_claim_ledger.md",
        exp_root / "REGGE_WALK.md",
    )
    broken: list[str] = []
    for doc in targets:
        for raw_target in link_re.findall(_read(doc)):
            if raw_target.startswith(("http://", "https://", "mailto:")):
                continue
            resolved = (doc.parent / raw_target).resolve()
            if not resolved.exists():
                broken.append(f"{doc.name} -> {raw_target}")
    assert not broken, "Broken relative markdown links:\n" + "\n".join(broken)


@pytest.mark.tier2
@pytest.mark.f1
def test_f1_t2_synthetic_prose_validator_rejects_regressions(exp_root: Path) -> None:
    """Active M1 manuscripts pass and negative controls reject all 7 retired prose violations."""
    for rel in ACTIVE_M1_PROSE_FILES:
        hits = _find_retired_prose_violations(_read(exp_root / rel))
        assert not hits, f"Live manuscript {rel} failed retired-prose check: {hits}"

    bad_samples = (
        "Consider a non-exact 1-cochain ω = d_0 s on K.",
        "This energy E(t) = c|t| is strictly convex everywhere.",
        "See Hamber and Kagel (2001) for the lattice identity.",
        "Undirected edges cannot be composed into paths without direction.",
        "Therefore the flat wall total deficit is 2π + 6πR.",
        "Phase closure at fixed theta implies ∑ q_i = 0.",
        r"Theorem 3.2(3): Linearized Regge calculus satisfies d_2 \varepsilon = 0 globally.",
    )
    for sample in bad_samples:
        hits = _find_retired_prose_violations(sample)
        assert hits, f"Negative-control prose detector failed to flag: {sample!r}"


@pytest.mark.tier2
@pytest.mark.f1
def test_f1_t2_workspace_doc_relative_paths_resolve(exp_root: Path) -> None:
    """``code/README.md`` references valid local paths on disk."""
    code_readme_path = exp_root / "code" / "README.md"
    code_readme = _read(code_readme_path)
    assert "latest_ddc_trace.json" in code_readme, (
        "code/README.md must reference existing code/latest_ddc_trace.json"
    )
    assert (exp_root / "code" / "latest_ddc_trace.json").is_file(), (
        "Expected code/latest_ddc_trace.json to exist"
    )
    assert "py -3.12 -m pytest" in code_readme, (
        "code/README.md must document py -3.12 -m pytest execution"
    )
    missing: list[str] = []
    for raw_ref in re.findall(r"`(\.\./[^`\s]+)`", code_readme):
        if "{" in raw_ref or "*" in raw_ref:
            continue
        if not (code_readme_path.parent / raw_ref).resolve().exists():
            missing.append(raw_ref)
    assert not missing, "Stale/nonexistent relative paths in code/README.md: " + ", ".join(missing)


@pytest.mark.tier2
@pytest.mark.f1
def test_f1_t2_salvage_historical_self_kill_table_preserved(exp_root: Path) -> None:
    """salvage_assessment_20260802.md preserves March 2026 self-kill evidence table."""
    salvage = _read(exp_root / "salvage_assessment_20260802.md")
    for marker in ("37_fermion", "39_higgs", "40_ewsb", "43_susy"):
        assert marker in salvage, f"Historical self-kill entry {marker!r} missing from salvage doc"


@pytest.mark.tier2
@pytest.mark.f1
def test_f1_t2_gr002_no_raw_103_without_explicit_2x_normalization(exp_root: Path) -> None:
    """GR-002 must not report 103.612282 or 20.722456 without explicit 2x normalization."""
    paper = _read(exp_root / "constraint_closure_and_the_l1structure_of_physical_law.md")
    for raw_val in ("103.612282", "20.722456"):
        if raw_val in paper:
            idx = paper.index(raw_val)
            ctx = paper[max(0, idx - 250) : idx + 250].lower()
            assert any(k in ctx for k in ("2 *", "2×", "twice", "factor of 2", "51.806")), (
                f"Unexplained doubled WDW value {raw_val} without explicit 2x normalization note"
            )
    if "103.612282" not in paper:
        assert "51.806" in paper and "10.361" in paper, (
            "GR-002 must report 51.8061411 total and -10.361228 vertex value"
        )


@pytest.mark.tier2
@pytest.mark.f1
def test_f1_t2_big_bang_claim_ledger_consistent_with_manuscript(exp_root: Path) -> None:
    """big_bang_and_the_gtoc_universe_claim_ledger.md avoids retracted orientation/dim claims."""
    ledger = _read(exp_root / "big_bang_and_the_gtoc_universe_claim_ledger.md")
    assert "edges cannot be composed into paths without direction" not in ledger.lower(), (
        "Big Bang claim ledger must not retain retracted undirected-path claim"
    )
    assert "probe" in ledger.lower() or "obstruction" in ledger.lower(), (
        "Big Bang claim ledger must retain probe/repair/obstruction structure"
    )


@pytest.mark.tier2
@pytest.mark.f1
def test_f1_t2_roberts_6j_radical_example_not_accidentally_deleted(exp_root: Path) -> None:
    """GR-002 §6.1 retains valid {1 1 1; 1 2 2} = -1/sqrt(20) exact radical example."""
    paper = _read(exp_root / "constraint_closure_and_the_l1structure_of_physical_law.md")
    assert "20" in paper and ("-1/\\sqrt{20}" in paper or "-\\frac{1}{\\sqrt{20}}" in paper), (
        "Valid §6.1 radical example {1 1 1; 1 2 2} = -1/sqrt(20) must be preserved"
    )
