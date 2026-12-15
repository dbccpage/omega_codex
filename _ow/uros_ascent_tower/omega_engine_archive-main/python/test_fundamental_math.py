"""Fundamental-math law suite: the properties that must hold for the core to be real.

EPK kernel composition + gluing/action defects (real omega_epk math) and the
Symbol Game {E,I,C,R,M} operator-algebra laws (idempotence, M-poisoning,
canonical compression, classification precedence).
"""

import pytest

from omega_epk.core import ComposedPath, PathSegment, State
from omega_epk.defects import action_gluing_defect, evaluator_gluing_defect
from omega_kernels.evaluated_path import compose_kernels, path_weight

from omega_operator_algebra.operator_algebra import (
    ClassificationInput,
    CompositionError,
    CompositionTable,
    DeclaredAction,
    OperatorClass as OC,
    classify,
)


# ----------------------------- EPK laws -----------------------------
def _seg(sid, s, t, cost, ev):
    return PathSegment(
        id=sid, source=State(id=s), target=State(id=t), cost=cost, eval_pass=ev
    )


def _cpath(global_pass, composed_cost=None, e1=True, e2=True):
    return ComposedPath(
        id="p",
        first=_seg("g1", "a", "b", 1.0, e1),
        second=_seg("g2", "b", "c", 1.0, e2),
        global_eval_pass=global_pass,
        composed_cost=composed_cost,
    )


def test_epk_kernel_composition_law():
    # Z_hat(c|a) = sum_{b in boundary} Z(c|b) * Z(b|a)
    left = {("b", "c"): 2.0}  # Z(c|b)
    right = {("a", "b"): 3.0}  # Z(b|a)
    out = compose_kernels(left, right, {"b"})
    assert out[("a", "c")] == pytest.approx(6.0)
    # nodes outside the boundary slice contribute nothing
    assert compose_kernels(left, right, set()) == {}


def test_epk_kernel_composition_sums_over_boundary():
    left = {("b1", "c"): 2.0, ("b2", "c"): 5.0}
    right = {("a", "b1"): 3.0, ("a", "b2"): 7.0}
    out = compose_kernels(left, right, {"b1", "b2"})
    assert out[("a", "c")] == pytest.approx(2.0 * 3.0 + 5.0 * 7.0)  # 6 + 35 = 41


def test_epk_path_weight_gates_on_eval():
    assert path_weight(False, 1.0, 1.0) == 0.0  # failed evaluator -> zero mass
    assert path_weight(True, 0.0, 1.0) == pytest.approx(1.0)


def test_epk_gluing_defect_trichotomy():
    assert evaluator_gluing_defect(_cpath(True, e1=True, e2=True)) == 0  # consistent
    assert (
        evaluator_gluing_defect(_cpath(False, e1=True, e2=True)) == -1
    )  # local-green/global-red
    assert (
        evaluator_gluing_defect(_cpath(True, e1=False, e2=True)) == 1
    )  # global rescue
    for gp in (True, False):
        for e1 in (True, False):
            for e2 in (True, False):
                assert evaluator_gluing_defect(_cpath(gp, e1=e1, e2=e2)) in (-1, 0, 1)


def test_epk_action_additivity_g2():
    assert action_gluing_defect(_cpath(True, composed_cost=2.0)) == pytest.approx(
        0.0
    )  # 2 = 1+1
    assert action_gluing_defect(_cpath(True, composed_cost=3.5)) == pytest.approx(1.5)
    assert action_gluing_defect(_cpath(True, composed_cost=None)) is None


# ----------------------- Symbol Game operator laws -----------------------
def _da(c, i):
    return DeclaredAction(c, f"{c.name}{i}", i)


def test_operator_idempotence_E_E_is_E():
    cf = [
        c.name
        for c in CompositionTable.canonical_form(
            [_da(OC.E, 1), _da(OC.E, 2), _da(OC.E, 3)]
        )
    ]
    assert cf == ["E"]


def test_operator_canonical_compression_theorem():
    # Any word over {E,I,C,R} reduces to its canonical subset in order E<I<C<R, length <= 4.
    word = [
        _da(OC.R, 1),
        _da(OC.C, 2),
        _da(OC.E, 3),
        _da(OC.I, 4),
        _da(OC.R, 5),
        _da(OC.E, 6),
    ]
    cf = [c.name for c in CompositionTable.canonical_form(word)]
    assert cf == ["E", "I", "C", "R"]
    assert len(cf) <= 4
    assert CompositionTable.is_normal_form(CompositionTable.canonical_form(word))


def test_operator_M_poisons_composition():
    assert CompositionTable.compose([_da(OC.E, 1), _da(OC.M, 2)]) is False
    with pytest.raises(CompositionError):
        CompositionTable.canonical_form([_da(OC.M, 1)])


def test_operator_classification_precedence_M_C_E_R_I():
    assert (
        classify(
            ClassificationInput(violates_integrity=True, has_context_declaration=True)
        ).name
        == "M"
    )
    assert (
        classify(
            ClassificationInput(
                has_context_declaration=True, has_exact_repair_witness=True
            )
        ).name
        == "C"
    )
    assert (
        classify(
            ClassificationInput(
                has_exact_repair_witness=True, has_residual_certificate=True
            )
        ).name
        == "E"
    )
    assert (
        classify(
            ClassificationInput(
                has_residual_certificate=True,
                attempts_residual_projection=True,
                has_quotient_isometry_witness=True,
            )
        ).name
        == "R"
    )
    assert classify(ClassificationInput(has_quotient_isometry_witness=True)).name == "I"
