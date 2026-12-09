"""Tests for Discrete Deformation Calculus (DDC) Domain Models."""

from fractions import Fraction

import pytest

from anomalon.omega_engine.research_papers.domain.ddc.alphabet import DDCRune
from anomalon.omega_engine.research_papers.domain.ddc.runtime_laws import (
    DDCRuntimeLawValidator,
    DDCValidationError,
)
from anomalon.omega_engine.research_papers.domain.ddc.trace import DDCTrace, StepReceipt, TransitionStep


def test_ddc_alphabet_runes() -> None:
    assert len(DDCRune) == 8
    assert DDCRune.from_str("C") == DDCRune.C
    assert DDCRune.from_str("Λ") == DDCRune.LIFT
    assert DDCRune.from_str("T") == DDCRune.T
    assert DDCRune.T.is_terminal()
    assert DDCRune.M.is_refusal()


def test_ddc_valid_trace() -> None:
    # C -> R -> E -> T
    r0 = StepReceipt(0, DDCRune.C, "h0", "h1", "carrier_1", "w0", "None")
    s0 = TransitionStep(0, DDCRune.C, Fraction(1, 1), Fraction(0, 1), Fraction(1, 1), Fraction(0, 1), r0)

    r1 = StepReceipt(1, DDCRune.R, "h1", "h2", "carrier_1", "w1", "None")
    s1 = TransitionStep(1, DDCRune.R, Fraction(1, 1), Fraction(0, 1), Fraction(1, 1), Fraction(0, 1), r1)

    r2 = StepReceipt(2, DDCRune.E, "h2", "h3", "carrier_1", "w2", "None")
    s2 = TransitionStep(2, DDCRune.E, Fraction(1, 1), Fraction(0, 1), Fraction(0, 1), Fraction(0, 1), r2)

    r3 = StepReceipt(3, DDCRune.T, "h3", "h4", "carrier_1", "w3", "None")
    s3 = TransitionStep(3, DDCRune.T, Fraction(0, 1), Fraction(0, 1), Fraction(0, 1), Fraction(0, 1), r3)

    trace = DDCTrace(steps=(s0, s1, s2, s3))
    assert trace.is_closed()
    assert trace.as_rune_str() == "C -> R -> E -> T"
    assert trace.final_phi1() == Fraction(0, 1)

    # Validate against laws
    DDCRuntimeLawValidator.validate_trace(trace)


def test_ddc_law_2_terminal_absorption_violation() -> None:
    # T -> E violates Law 2
    r0 = StepReceipt(0, DDCRune.T, "h0", "h1", "c1", "w0", "None")
    s0 = TransitionStep(0, DDCRune.T, Fraction(0, 1), Fraction(0, 1), Fraction(0, 1), Fraction(0, 1), r0)

    r1 = StepReceipt(1, DDCRune.E, "h1", "h2", "c1", "w1", "None")
    s1 = TransitionStep(1, DDCRune.E, Fraction(0, 1), Fraction(0, 1), Fraction(0, 1), Fraction(0, 1), r1)

    trace = DDCTrace(steps=(s0, s1))
    with pytest.raises(DDCValidationError, match="Terminal Absorption"):
        DDCRuntimeLawValidator.validate_trace(trace)


def test_ddc_law_7_exact_repair_monotonicity_violation() -> None:
    # E increases defect mass
    r0 = StepReceipt(0, DDCRune.E, "h0", "h1", "c1", "w0", "None")
    s0 = TransitionStep(0, DDCRune.E, Fraction(1, 1), Fraction(0, 1), Fraction(2, 1), Fraction(0, 1), r0)

    trace = DDCTrace(steps=(s0,))
    with pytest.raises(DDCValidationError, match="Exact Repair Monotonicity"):
        DDCRuntimeLawValidator.validate_trace(trace)
