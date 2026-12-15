"""Verification tests for the 7 ported mathematical engine crates in omega_engine_py."""

import numpy as np

import omega_category_theory as cat
import omega_epk as epk
import omega_functional as func
import omega_higher_category_theory as hcat
import omega_homology as hom
import omega_homotopy_type_theory as hott
import omega_linear_algebra as lin


def test_category_theory_port():
    # Test DeclaredFiniteCategory & Builder & Validation
    builder = cat.FiniteCategoryBuilder("C")
    builder.object("A").object("B")
    builder.morphism("f", "A", "B")
    builder.identity("A", "idA").identity("B", "idB")
    builder.composition("idA", "f", "f")
    builder.composition("f", "idB", "f")

    val_cat = builder.build_validated()
    assert val_cat.compose("idA", "f") == "f"

    op_cat = cat.build_opposite_category(builder.build_declared())
    assert op_cat.has_morphism("f_op")


def test_epk_port():
    comp = epk.CompositionRecord(
        composition_id="c1",
        left_trace_id="t1",
        right_trace_id="t2",
        boundary_state="b1",
        composed_cost=5.0,
        delta_eval=0,
    )
    assert epk.g2_action_additive(comp, left_cost=2.0, right_cost=3.0) is True
    assert epk.g3_evaluator_factorizes(comp) is True


def test_functional_port():
    dv = func.DiagnosticVector(components=np.array([3.0, 4.0]))
    assert abs(dv.norm() - 5.0) < 1e-6
    normalized = dv.normalize()
    assert abs(normalized.norm() - 1.0) < 1e-6

    dw = func.DualWitness(
        primal_vector=np.array([1.0, 2.0]), dual_functional=np.array([3.0, 4.0])
    )
    assert dw.pairing() == 11.0


def test_higher_category_port():
    lvl0 = hcat.TowerLevel(dimension=0, objects=["x", "y"])
    lvl1 = hcat.TowerLevel(dimension=1, morphisms=["f"])
    tower = hcat.HigherCategoryTower(levels=[lvl0, lvl1])
    assert tower.max_dimension() == 1
    assert len(tower.truncate_at(0).levels) == 1


def test_homological_port():
    sec = hom.LocalSection(id="s1", replay=hom.SectionReplay.PRESENT)
    d0 = np.array([[1.0], [1.0]])
    d1 = np.array([[1.0, -1.0]])
    delta = np.array([2.0, 2.0])

    outcome = hom.evaluate_cech_gate([sec], d0, d1, delta)
    assert outcome.outcome == hom.CechGateResult.CONTEXTUALLY_GLUEABLE


def test_hott_port():
    p1 = hott.refl("A", "x")
    p2 = hott.refl("A", "x")
    composed = hott.trans(p1, p2)
    assert composed.source_a == "x"
    assert composed.target_b == "x"


def test_linear_algebra_port():
    P = np.array([[1.0, 0.0], [0.0, 2.0]])
    cob = lin.ChangeOfBasis(P=P)
    v_old = np.array([2.0, 4.0])
    v_new = cob.transform_vector(v_old)
    assert np.allclose(v_new, [2.0, 2.0])

    lm = lin.LinearMap(matrix=P)
    assert lm.rank() == 2
    assert lm.nullity() == 0
