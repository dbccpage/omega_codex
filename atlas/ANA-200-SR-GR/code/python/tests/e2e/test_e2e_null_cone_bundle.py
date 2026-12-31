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
