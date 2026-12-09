"""Tests for Mathematical Model and Claim Hygiene gate rules with mutation injection and recovery."""

from anomalon.omega_engine.research_papers.domain.rules.base_rule import PaperContext
from anomalon.omega_engine.research_papers.domain.rules.math_claim_rules import (
    AuditUndeterminedReportingRule,
    CategoricalNoMapFallacyRule,
    ClaimHygieneBannedWordsRule,
    DiagnosticDistinctionRule,
    EvaluatorAuthoritySeparationRule,
    NonlinearEvaluatorZeroOriginRule,
    NormConsistentMarginRule,
    SimulationGlobalMeasurementScopeRule,
    TreeInvertibilityHypothesisRule,
)


def _make_valid_math_context() -> PaperContext:
    md = r"""# Exact Paper Title

## 4. The Topology Dichotomy
On a tree with invertible linear edge translations and unrestricted site assignments,
every cochain is realizable: choose a state at one vertex and solve the edge equations recursively.

## 7. Margin Recovery
The singular value formula requires Euclidean source and report norms. For our edge-sum L1 norm,
we compute the optimal margin via a finite polyhedral LP extreme-point search over the bounded polytope.

## 8. Nonlinear Evaluators
Assume J^\alpha(0) = 0 for every evaluator. Then zero observations imply zero realizable defect
exactly when \operatorname{im} D \cap Z = \{0\}.

## 9. Numerical Experiments
We draw an unrestricted global measurement matrix with standard_normal entries mixing all edge coordinates.

## 10. Audit Instructions
If soundness is not established, report it as undetermined. To establish unsoundness, exhibit a nonzero defect.

## 11. Applications
Outcome failure E_g = 0 is decoupled from handoff defect I(s) > 0.
"""
    return PaperContext.from_dict({
        "paper.md": md,
    })


def test_tree_invertibility_mutations_and_recovery() -> None:
    rule = TreeInvertibilityHypothesisRule()
    ctx = _make_valid_math_context()
    assert rule.evaluate(ctx).passed

    # Mutation: asserting every cochain is realizable on a tree without invertible translations
    bad_md = ctx.read_text("paper.md").replace(
        "On a tree with invertible linear edge translations",
        "On a tree with arbitrary contractive translations",
    )
    mutated = ctx.with_mutation("paper.md", bad_md)
    res = rule.evaluate(mutated)
    assert not res.passed
    assert any("Tree cochain realizability claimed without invertible" in f.message for f in res.findings)

    # Recovery
    assert rule.evaluate(ctx).passed


def test_norm_consistent_margin_mutations_and_recovery() -> None:
    rule = NormConsistentMarginRule()
    ctx = _make_valid_math_context()
    assert rule.evaluate(ctx).passed

    # Mutation: claiming SVD formula directly on edge-sum L1 norm without Euclidean qualification
    bad_md = ctx.read_text("paper.md").replace(
        "The singular value formula requires Euclidean source and report norms. For our edge-sum L1 norm,\nwe compute the optimal margin via a finite polyhedral LP extreme-point search",
        "The singular value formula gives the recovery constant directly for our edge-sum L1 norm",
    )
    mutated = ctx.with_mutation("paper.md", bad_md)
    res = rule.evaluate(mutated)
    assert not res.passed
    assert any("SVD singular value formula asserted for l1/edge-sum norm without Euclidean" in f.message for f in res.findings)

    # Recovery
    assert rule.evaluate(ctx).passed


def test_simulation_global_scope_mutations_and_recovery() -> None:
    rule = SimulationGlobalMeasurementScopeRule()
    ctx = _make_valid_math_context()
    assert rule.evaluate(ctx).passed

    # Mutation: labeling Gaussian simulation as local checks
    bad_md = ctx.read_text("paper.md").replace(
        "We draw an unrestricted global measurement matrix with standard_normal entries mixing all edge coordinates.",
        "We draw standard_normal measurement matrices in our simulation of local checks.",
    )
    mutated = ctx.with_mutation("paper.md", bad_md)
    res = rule.evaluate(mutated)
    assert not res.passed
    assert any("Gaussian matrix simulation not labeled as unrestricted global" in f.message for f in res.findings)

    # Recovery
    assert rule.evaluate(ctx).passed


def test_nonlinear_zero_origin_mutations_and_recovery() -> None:
    rule = NonlinearEvaluatorZeroOriginRule()
    ctx = _make_valid_math_context()
    assert rule.evaluate(ctx).passed

    # Mutation: omitting J(0) = 0 hypothesis
    bad_md = ctx.read_text("paper.md").replace(
        r"Assume J^\alpha(0) = 0 for every evaluator. Then zero observations imply zero realizable defect" + "\n" + r"exactly when \operatorname{im} D \cap Z = \{0\}.",
        r"For arbitrary nonlinear evaluators with zero set Z, soundness is equivalent to \operatorname{im} D \cap Z = \{0\}.",
    )
    mutated = ctx.with_mutation("paper.md", bad_md)
    res = rule.evaluate(mutated)
    assert not res.passed
    assert any("Nonlinear zero-set soundness equivalence stated without J^alpha(0)=0" in f.message for f in res.findings)

    # Recovery
    assert rule.evaluate(ctx).passed


def test_diagnostic_distinction_mutations_and_recovery() -> None:
    rule = DiagnosticDistinctionRule()
    ctx = _make_valid_math_context()
    assert rule.evaluate(ctx).passed

    # Mutation: conflating outcome failure with handoff inconsistency
    bad_md = ctx.read_text("paper.md") + "\nOutcome failure E_g = 0 implies I(s) > 0.\n"
    mutated = ctx.with_mutation("paper.md", bad_md)
    res = rule.evaluate(mutated)
    assert not res.passed
    assert any("Conflation of outcome failure with handoff inconsistency" in f.message for f in res.findings)

    # Recovery
    assert rule.evaluate(ctx).passed


def test_audit_undetermined_reporting_mutations_and_recovery() -> None:
    rule = AuditUndeterminedReportingRule()
    ctx = _make_valid_math_context()
    assert rule.evaluate(ctx).passed

    # Mutation: reporting unproved soundness as unsound
    bad_md = ctx.read_text("paper.md").replace(
        "If soundness is not established, report it as undetermined.",
        "If soundness is not established, declare the system unsound.",
    )
    mutated = ctx.with_mutation("paper.md", bad_md)
    res = rule.evaluate(mutated)
    assert not res.passed
    assert any("Audit instructions fail to report unproven soundness as undetermined" in f.message for f in res.findings)

    # Recovery
    assert rule.evaluate(ctx).passed


def test_claim_hygiene_banned_words_mutations_and_recovery() -> None:
    rule = ClaimHygieneBannedWordsRule()
    ctx = _make_valid_math_context()
    assert rule.evaluate(ctx).passed

    # Mutation 1: injecting unfenced 'proves'
    mut1 = ctx.with_mutation("paper.md", ctx.read_text("paper.md") + "\nThis simulation proves our theorem.\n")
    res1 = rule.evaluate(mut1)
    assert not res1.passed
    assert any("proves" in f.message for f in res1.findings)

    # Mutation 2: injecting unfenced 'flawless'
    mut2 = ctx.with_mutation("paper.md", ctx.read_text("paper.md") + "\nThe evaluator is flawless.\n")
    res2 = rule.evaluate(mut2)
    assert not res2.passed
    assert any("flawless" in f.message for f in res2.findings)

    # Recovery
    assert rule.evaluate(ctx).passed


def test_evaluator_authority_separation_mutations_and_recovery() -> None:
    rule = EvaluatorAuthoritySeparationRule()
    ctx = _make_valid_math_context()
    assert rule.evaluate(ctx).passed

    # Mutation 1: literal '##' inside inline math $X ## Y$
    mut1 = ctx.with_mutation("paper.md", ctx.read_text("paper.md") + "\nFormula: $X ## Y$.\n")
    res1 = rule.evaluate(mut1)
    assert not res1.passed
    assert any("inline math formula" in f.message for f in res1.findings)

    # Mutation 2: literal '##' inside display math
    bad_display = ctx.read_text("paper.md") + "\n$$\nA ## B\n$$\n"
    mut2 = ctx.with_mutation("paper.md", bad_display)
    res2 = rule.evaluate(mut2)
    assert not res2.passed
    assert any("display math formula" in f.message for f in res2.findings)

    # Mutation 3: License mismatch between LICENSE-CODE (Apache 2.0) and pyproject.toml (MIT)
    ctx_lic = PaperContext.from_dict({
        "paper.md": ctx.read_text("paper.md"),
        "LICENSE-CODE": "Apache License\nVersion 2.0, January 2004\n",
        "pyproject.toml": '[project]\nname = "test"\nlicense = "MIT"\n',
    })
    res3 = rule.evaluate(ctx_lic)
    assert not res3.passed
    assert any("pyproject.toml license declaration does not match" in f.message for f in res3.findings)

    # Mutation 4: Unbundled Lean 4 reference without external scoping
    ctx_unscoped = PaperContext.from_dict({
        "paper.md": "# Test\nTheorem 1 is machine-checked in Lean 4 with zero sorry.\n",
    })
    res4 = rule.evaluate(ctx_unscoped)
    assert not res4.passed
    assert any("Manuscript references Lean 4" in f.message for f in res4.findings)

    # Recovery: Scoped Lean reference passes
    ctx_scoped = PaperContext.from_dict({
        "paper.md": "# Test\nTheorem 1 is modeled via an unbundled external design sketch in Lean 4.\n",
    })
    res_scoped = rule.evaluate(ctx_scoped)
    assert res_scoped.passed


def test_categorical_no_map_fallacy_mutations_and_recovery() -> None:
    rule = CategoricalNoMapFallacyRule()
    ctx = _make_valid_math_context()
    assert rule.evaluate(ctx).passed

    # Mutation 1: Asserting constructor disjointness implies no natural transformation
    bad_md1 = ctx.read_text("paper.md") + (
        "\n## 12. Functor Categories\n"
        "Because constructor injections i_A and i_B have disjoint images in the coproduct A + B, "
        "this implies that no natural transformation exists between functors landing in those types.\n"
    )
    res1 = rule.evaluate(ctx.with_mutation("paper.md", bad_md1))
    assert not res1.passed
    assert any("Categorical No-Map Fallacy detected" in f.message for f in res1.findings)

    # Mutation 2: Asserting disjointness guarantees Nat(F, G) = \emptyset
    bad_md2 = ctx.read_text("paper.md") + (
        "\n## 12. Natural Transformations\n"
        r"Coproduct disjointness guarantees that \operatorname{Nat}(F, G) = \emptyset." + "\n"
    )
    res2 = rule.evaluate(ctx.with_mutation("paper.md", bad_md2))
    assert not res2.passed
    assert any("Categorical No-Map Fallacy detected" in f.message for f in res2.findings)

    # Mutation 3: Asserting categorical impossibility from disjoint constructors
    bad_md3 = ctx.read_text("paper.md") + (
        "\n## 12. Impossibility\n"
        "Categorical impossibility of natural transformations follows from disjoint constructors.\n"
    )
    res3 = rule.evaluate(ctx.with_mutation("paper.md", bad_md3))
    assert not res3.passed
    assert any("Categorical No-Map Fallacy detected" in f.message for f in res3.findings)

    # Mutation 4: Labeling natural transformation existence as open question due to disjoint constructors
    bad_md4 = ctx.read_text("paper.md") + (
        "\n## 12. Open Questions\n"
        "Due to disjoint constructors, it remains an open question whether a natural transformation exists.\n"
    )
    res4 = rule.evaluate(ctx.with_mutation("paper.md", bad_md4))
    assert not res4.passed
    assert any("Categorical No-Map Fallacy detected" in f.message for f in res4.findings)

    # Recovery: Properly scoped statement with countermodel passes
    good_md = ctx.read_text("paper.md") + (
        "\n## 12. Functor Categories\n"
        "Constructor injections i_A and i_B have disjoint images in the coproduct A + B. "
        "However, this does not imply that no natural transformation exists between functors landing in those types "
        "(countermodel: constant singleton functors). The restriction is strictly scoped as an interface routing policy.\n"
    )
    res_good = rule.evaluate(ctx.with_mutation("paper.md", good_md))
    assert res_good.passed

