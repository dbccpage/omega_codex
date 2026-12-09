"""Tests for Lean 4 formal proof gate rules with mutation injection and recovery."""

from anomalon.omega_engine.research_papers.domain.rules.base_rule import PaperContext
from anomalon.omega_engine.research_papers.domain.rules.lean_rules import (
    LEAN_RULES,
    LeanAxiomReportPerDeclarationFidelityRule,
    LeanAxiomReportRule,
    LeanFormalStatementScopeMatchRule,
    LeanLakeConfigRule,
    LeanNoEscapeHatchesRule,
    LeanNonvacuousCarrierPremisesRule,
    LeanScaleBoundPremiseBindingRule,
    LeanToolchainPinnedRule,
)


def _make_valid_lean_context() -> PaperContext:
    return PaperContext.from_dict({
        "lean4/lakefile.lean": "import Lake\nopen Lake DSL\npackage test\n",
        "lean4/lake-manifest.json": '{"version": "1.1.0", "packages": []}',
        "lean4/lean-toolchain": "leanprover/lean4:v4.13.0\n",
        "lean4/test.lean": "theorem thm1 : 1 + 1 = 2 := rfl\n",
        "lean4/axiom_report.txt": "'test.thm1' does not depend on any axioms\n",
    })


def test_lean_lake_config_mutations_and_recovery() -> None:
    rule = LeanLakeConfigRule()
    ctx = _make_valid_lean_context()
    assert rule.evaluate(ctx).passed

    # Mutation: missing lakefile.lean
    no_lakefile = ctx.without_file("lean4/lakefile.lean")
    res = rule.evaluate(no_lakefile)
    assert not res.passed
    assert any("Missing 'lean4/lakefile.lean'" in f.message for f in res.findings)

    # Recovery
    assert rule.evaluate(ctx).passed


def test_lean_toolchain_pinned_mutations_and_recovery() -> None:
    rule = LeanToolchainPinnedRule()
    ctx = _make_valid_lean_context()
    assert rule.evaluate(ctx).passed

    # Mutation: missing lean-toolchain
    no_toolchain = ctx.without_file("lean4/lean-toolchain")
    res = rule.evaluate(no_toolchain)
    assert not res.passed
    assert any("Missing 'lean4/lean-toolchain'" in f.message for f in res.findings)

    # Recovery
    assert rule.evaluate(ctx).passed


def test_lean_no_escape_hatches_mutations_and_recovery() -> None:
    rule = LeanNoEscapeHatchesRule()
    ctx = _make_valid_lean_context()
    assert rule.evaluate(ctx).passed

    # Mutation 1: sorry in theorem
    with_sorry = ctx.with_mutation("lean4/test.lean", "theorem thm2 : 2 + 2 = 5 := by sorry\n")
    res1 = rule.evaluate(with_sorry)
    assert not res1.passed
    assert any("sorry" in f.message for f in res1.findings)

    # Mutation 2: admit in theorem
    with_admit = ctx.with_mutation("lean4/test.lean", "theorem thm2 : 2 + 2 = 5 := by admit\n")
    res2 = rule.evaluate(with_admit)
    assert not res2.passed
    assert any("admit" in f.message for f in res2.findings)

    # Recovery
    assert rule.evaluate(ctx).passed


def test_lean_axiom_report_mutations_and_recovery() -> None:
    rule = LeanAxiomReportRule()
    ctx = _make_valid_lean_context()
    assert rule.evaluate(ctx).passed

    # Mutation 1: missing axiom_report.txt
    no_report = ctx.without_file("lean4/axiom_report.txt")
    res1 = rule.evaluate(no_report)
    assert not res1.passed
    assert any("Missing 'lean4/axiom_report.txt'" in f.message for f in res1.findings)

    # Mutation 2: platform target triple present
    with_triple = ctx.with_mutation("lean4/axiom_report.txt", "Toolchain: Lean (version 4.13.0, x86_64-w64-windows-gnu)\n'test' does not depend on any axioms\n")
    res2 = rule.evaluate(with_triple)
    assert not res2.passed
    assert any("platform triple" in f.message for f in res2.findings)

    # Recovery
    assert rule.evaluate(ctx).passed


def test_lean_axiom_report_fidelity_mutations_and_recovery() -> None:
    rule = LeanAxiomReportPerDeclarationFidelityRule()
    ctx = _make_valid_lean_context()
    assert rule.evaluate(ctx).passed

    # Mutation 1: CRLF line endings
    with_crlf = ctx.with_mutation("lean4/axiom_report.txt", "'test.thm1' does not depend on any axioms\r\n")
    res1 = rule.evaluate(with_crlf)
    assert not res1.passed
    assert any("CRLF" in f.message for f in res1.findings)

    # Mutation 2: Blanket axioms on definitional theorem
    with_blanket = ctx.with_mutation(
        "lean4/axiom_report.txt",
        "'AuthorizationBoundary.extra_recovers_negative' depends on axioms: [propext, Classical.choice, Quot.sound]\n",
    )
    res2 = rule.evaluate(with_blanket)
    assert not res2.passed
    assert any("definitional theorem" in f.message for f in res2.findings)

    # Mutation 3: Unqualified short names
    with_short = ctx.with_mutation(
        "lean4/axiom_report.txt",
        "'first_order_k1' depends on axioms: [propext]\n",
    )
    res3 = rule.evaluate(with_short)
    assert not res3.passed
    assert any("unqualified name" in f.message for f in res3.findings)


def test_lean_nonvacuous_carrier_premises_mutations_and_recovery() -> None:
    rule = LeanNonvacuousCarrierPremisesRule()
    ctx = _make_valid_lean_context()
    assert rule.evaluate(ctx).passed

    # Mutation: real bracket with uninhabited non-zero assumption without toy qualification
    with_bracket = ctx.with_mutation(
        "lean4/test.lean",
        "def bracket (A B : ℝ) : ℝ := A * B - B * A\n"
        "def doubleBracket (H A : ℝ) : ℝ := bracket (bracket H A) H\n"
        "theorem rate_pos (h : doubleBracket H A ≠ 0) : True := trivial\n",
    )
    res = rule.evaluate(with_bracket)
    assert not res.passed
    assert any("vanishes identically" in f.message for f in res.findings)

    # Recovery: qualified as toy control
    with_toy_bracket = ctx.with_mutation(
        "lean4/test.lean",
        "-- Explicit zero-commutator toy control model\n"
        "def bracket (A B : ℝ) : ℝ := A * B - B * A\n"
        "def doubleBracket (H A : ℝ) : ℝ := bracket (bracket H A) H\n"
        "theorem rate_pos (h : doubleBracket H A ≠ 0) : True := trivial\n",
    )
    assert rule.evaluate(with_toy_bracket).passed


def test_lean_formal_statement_scope_match_mutations_and_recovery() -> None:
    rule = LeanFormalStatementScopeMatchRule()
    ctx = _make_valid_lean_context()
    assert rule.evaluate(ctx).passed

    # Mutation: DoubleCommutatorBounds claiming operator norm bounds
    with_bounds = ctx.with_mutation(
        "lean4/test.lean",
        "/-- Operator norm estimates packaged as structured hypotheses. -/\n"
        "structure DoubleCommutatorBounds (k : Nat) (g : Real) where\n"
        "  firstOrderFactor : Real\n"
        "  first_bound : firstOrderFactor * A_norm ≥ 0\n",
    )
    res = rule.evaluate(with_bounds)
    assert not res.passed
    assert any("multiplier factors" in f.message for f in res.findings)

    # Recovery: documented as factor arithmetic / non-negativity
    with_arith_bounds = ctx.with_mutation(
        "lean4/test.lean",
        "/-- Structured record for scalar factor non-negativity arithmetic. -/\n"
        "structure DoubleCommutatorBounds (k : Nat) (g : Real) where\n"
        "  firstOrderFactor : Real\n"
        "  first_bound : firstOrderFactor * A_norm ≥ 0\n",
    )
    assert rule.evaluate(with_arith_bounds).passed


def test_lean_scale_bound_premise_binding_mutations_and_recovery() -> None:
    rule = LeanScaleBoundPremiseBindingRule()
    ctx = _make_valid_lean_context()
    assert rule.evaluate(ctx).passed

    # Mutation: contradictory acceleration premise claiming release-critical
    with_acc = ctx.with_mutation(
        "lean4/test.lean",
        "/-- Release-critical advancement beyond Paper 000. -/\n"
        "structure ExtrinsicAcceleration where\n"
        "  a_e : Real\n"
        "  bound : ∀ (g : Real), g > 0 → a_e ≤ 24 * g^2\n",
    )
    res = rule.evaluate(with_acc)
    assert not res.passed
    assert any("contradictory premise" in f.message for f in res.findings)

    # Recovery: documented as parked draft
    with_parked_acc = ctx.with_mutation(
        "lean4/test.lean",
        "/-- Quarantined parked draft exploratory notes. -/\n"
        "structure ExtrinsicAcceleration where\n"
        "  a_e : Real\n"
        "  bound : ∀ (g : Real), g > 0 → a_e ≤ 24 * g^2\n",
    )
    assert rule.evaluate(with_parked_acc).passed

