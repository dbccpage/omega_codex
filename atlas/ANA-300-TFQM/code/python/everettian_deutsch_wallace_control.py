"""Deutsch–Wallace Galois counterexample, golden obstruction, and coherent reversal.

Witnessed [Python]. AuthorityEffect: None. ``W`` is not an argument of ``Pred``.
"""

from __future__ import annotations

import importlib.util
from fractions import Fraction
from pathlib import Path


def _carriers():
    if __package__:
        from python import exact_carriers

        return exact_carriers
    import sys

    spec = importlib.util.spec_from_file_location(
        "tfqm_exact_carriers", Path(__file__).with_name("exact_carriers.py")
    )
    if spec is None or spec.loader is None:
        raise ImportError("exact_carriers.py is missing beside this control")
    module = importlib.util.module_from_spec(spec)
    sys.modules[spec.name] = module
    spec.loader.exec_module(module)
    return module


_carriers_mod = _carriers()
QSqrt2 = _carriers_mod.QSqrt2
QSqrt5 = _carriers_mod.QSqrt5
TermsRecord = _carriers_mod.TermsRecord
in_unit_interval = _carriers_mod.in_unit_interval
rational_root_candidates_5x2_5x_1 = _carriers_mod.rational_root_candidates_5x2_5x_1
require_non_bool_int = _carriers_mod.require_non_bool_int

DW_DENOMINATOR = 17
RECORD_AMPLITUDES = (3, 0, 4, 0)


def deutsch_wallace_element() -> QSqrt2:
    """``a = (-3 - 8√2) / 17``."""
    return QSqrt2.of(-3, -8) / QSqrt2.of(DW_DENOMINATOR)


def deutsch_wallace_counterexample() -> dict[str, object]:
    """Cleared square of ``a`` and its image under ``σ(√2) = -√2``."""
    numer = QSqrt2.of(-3, -8)
    cleared_square = numer * numer
    denominator = DW_DENOMINATOR * DW_DENOMINATOR
    element = deutsch_wallace_element()
    squared = element * element
    conjugate = squared.galois_conjugate()
    return {
        "a": element,
        "a_squared": squared,
        "conjugate_a_squared": conjugate,
        "cleared_square": cleared_square,
        "denominator": denominator,
        "in_unit_interval": in_unit_interval(squared),
        "conjugate_in_unit_interval": in_unit_interval(conjugate),
    }


def golden_weight() -> QSqrt5:
    """Branch weight ``(5 + √5) / 10 = 1/2 + (1/10)√5``."""
    return QSqrt5.of(Fraction(1, 2), Fraction(1, 10))


def golden_polynomial(value: QSqrt5) -> QSqrt5:
    """Evaluate ``5x² - 5x + 1`` in ``Q(√5)``."""
    return QSqrt5.of(5) * value * value - QSqrt5.of(5) * value + QSqrt5.of(1)


def golden_obstruction() -> dict[str, object]:
    """The golden weight is a root, and no rational-root candidate is a root."""
    weight = golden_weight()
    candidates = rational_root_candidates_5x2_5x_1()
    return {
        "weight": weight,
        "polynomial_at_weight": golden_polynomial(weight),
        "is_rational": weight.is_rational(),
        "candidate_values": candidates,
        "no_rational_root": all(value != 0 for _, value in candidates),
    }


def record_offdiag(amplitudes: tuple[int, int, int, int]) -> int:
    """System off-diagonal ``a00*a10 + a01*a11`` on ``|s, e>`` order ``(00, 01, 10, 11)``."""
    a00, a01, a10, a11 = (require_non_bool_int(entry, "amplitude") for entry in amplitudes)
    return a00 * a10 + a01 * a11


def cnot_record(amplitudes: tuple[int, int, int, int]) -> tuple[int, int, int, int]:
    """CNOT with system control and environment target: ``(a00, a01, a11, a10)``."""
    a00, a01, a10, a11 = (require_non_bool_int(entry, "amplitude") for entry in amplitudes)
    return (a00, a01, a11, a10)


def populations(amplitudes: tuple[int, int, int, int]) -> tuple[int, int, int, int]:
    """Replace amplitudes by their squares. The coherence slot is discarded."""
    a00, a01, a10, a11 = (require_non_bool_int(entry, "amplitude") for entry in amplitudes)
    return (a00 * a00, a01 * a01, a10 * a10, a11 * a11)


def reset_environment(masses: tuple[int, int, int, int]) -> tuple[int, int, int, int]:
    """Move environment mass onto ``e = 0``."""
    a00, a01, a10, a11 = (require_non_bool_int(entry, "mass") for entry in masses)
    return (a00 + a01, 0, a10 + a11, 0)


def coherent_reversal_witness(
    amplitudes: tuple[int, int, int, int] = RECORD_AMPLITUDES,
) -> dict[str, object]:
    """Coherent CNOT is an involution. Record-discard then the same gate is not."""
    recorded = cnot_record(amplitudes)
    restored = cnot_record(recorded)
    discarded = cnot_record(reset_environment(populations(recorded)))
    coherent_populations = populations(amplitudes)
    return {
        "start": amplitudes,
        "start_offdiag": record_offdiag(amplitudes),
        "recorded": recorded,
        "recorded_offdiag": record_offdiag(recorded),
        "restored": restored,
        "restored_offdiag": record_offdiag(restored),
        "coherent_populations": coherent_populations,
        "discard_populations": discarded,
        "discard_matches_coherent": discarded == coherent_populations,
    }


def derivation_chain() -> dict[str, TermsRecord]:
    """S0–S5 terms carried inside this package. Social counters are not included."""
    return {
        "S0": TermsRecord(
            stage_id="S0",
            holds_on=("inert two-byte mark '<>'", "disjoint Real0 = PrimitiveDifference (+) Structure"),
            supplied_inputs=("bare mark",),
            derived_outputs=("declared comparison floor",),
            refused_conflations=("bare mark != physical law, amplitude, or probability",),
        ),
        "S1": TermsRecord(
            stage_id="S1",
            holds_on=("comparison D: X x X -> R", "zero predicate Z: R -> bool", "diagonal N(x, x)"),
            supplied_inputs=("anchored integer comparison",),
            derived_outputs=("signed completion",),
            refused_conflations=("zero-bit verdict Z(D) != signed residual D(x, y)",),
        ),
        "S2": TermsRecord(
            stage_id="S2",
            holds_on=("additive observer L", "supplied quarter-turn J^2 = -I"),
            supplied_inputs=("pairing g_L",),
            derived_outputs=("algebraic commutator",),
            refused_conflations=("algebraic delta = -i[H_0, .] != classical symplectic flow",),
        ),
        "S3": TermsRecord(
            stage_id="S3",
            holds_on=("quadratic readout", "power family on (3, 4, 5)"),
            supplied_inputs=("phase-blind weights",),
            derived_outputs=("p = 2 separates the checked exponents",),
            refused_conflations=("weight simplex alone does not select p = 2",),
        ),
        "S4": TermsRecord(
            stage_id="S4",
            holds_on=("tensor product H_S (x) H_E", "partial trace", "detector overlap"),
            supplied_inputs=("rational dilation",),
            derived_outputs=("coherent reversal versus record discard",),
            refused_conflations=("dephasing != fundamental collapse", "record discard != coherent erasure"),
        ),
        "S5": TermsRecord(
            stage_id="S5",
            holds_on=("trace map Pred(rho, U, {F_k})", "stable orthogonal records"),
            supplied_inputs=("Born branch measure as a supplied term",),
            derived_outputs=("Galois image of a^2", "golden non-rational root"),
            refused_conflations=(
                "expansion terms != established worlds (DS-07, EVE-06)",
                "overlap suppression != consciousness (DS-05)",
                "standard probabilities != simulation signature (DS-06)",
                "equal-weight branch counting != Born weights (EVE-05)",
            ),
        ),
    }


def evaluate_everettian_deutsch_wallace() -> dict[str, object]:
    """Run the package witnesses. ``ok`` is false when a checked relation fails."""
    dw = deutsch_wallace_counterexample()
    golden = golden_obstruction()
    reversal = coherent_reversal_witness()
    polynomial = golden["polynomial_at_weight"]
    failures: list[str] = []
    if dw["cleared_square"] != QSqrt2.of(137, 48):
        failures.append("cleared square")
    if dw["denominator"] != 289:
        failures.append("denominator")
    if dw["conjugate_a_squared"] != QSqrt2.of(Fraction(137, 289), Fraction(-48, 289)):
        failures.append("conjugate")
    if not dw["in_unit_interval"] or not dw["conjugate_in_unit_interval"]:
        failures.append("unit interval")
    if not isinstance(polynomial, QSqrt5) or polynomial != QSqrt5.of(0):
        failures.append("golden polynomial")
    if golden["is_rational"] or not golden["no_rational_root"]:
        failures.append("golden rationality")
    if reversal["start_offdiag"] != 12 or reversal["recorded_offdiag"] != 0:
        failures.append("offdiag")
    if reversal["restored"] != RECORD_AMPLITUDES or reversal["restored_offdiag"] != 12:
        failures.append("reversal")
    if reversal["discard_matches_coherent"] or reversal["discard_populations"] == reversal["coherent_populations"]:
        failures.append("discard")
    return {
        "receipt": "everettian_deutsch_wallace",
        "AuthorityEffect": "None",
        "ok": not failures,
        "failures": failures,
        "deutsch_wallace": dw,
        "golden": golden,
        "reversal": reversal,
        "stages": tuple(derivation_chain()),
    }


def main() -> int:
    report = evaluate_everettian_deutsch_wallace()
    conjugate = report["deutsch_wallace"]["conjugate_a_squared"]  # type: ignore[index]
    print(
        "receipt=everettian_deutsch_wallace"
        f" ok={report['ok']}"
        f" sigma_a2=({conjugate.a})+({conjugate.b})*sqrt(2)"
        " AuthorityEffect=None"
    )
    return 0 if report["ok"] else 1


if __name__ == "__main__":
    raise SystemExit(main())
