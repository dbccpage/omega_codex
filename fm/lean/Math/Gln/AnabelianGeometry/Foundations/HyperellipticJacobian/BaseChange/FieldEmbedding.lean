import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.Curves.SectionClasses.LiftOfConstantAutomorphism
import Gln.AnabelianGeometry.Foundations.HyperellipticJacobian.BaseChange.Classes

noncomputable section

open Polynomial

namespace PadicSections
namespace J

universe u

variable {Om Om' F F' : Type u} [Field Om] [Field Om'] [Field F] [Algebra Om F] [Field F']
  [Algebra Om' F'] (j : Om →+* Om') {f : Om[X]}

def PolynomialEvalBaseChange (C' : K.KCurve Om' F' (f.map j)) : Om[X] →+* F' :=
  eval₂RingHom ((algebraMap Om' F').comp j) C'.x

theorem polynomialEvalBaseChange_apply (C' : K.KCurve Om' F' (f.map j)) (p : Om[X]) :
    PolynomialEvalBaseChange j C' p = aeval C'.x (p.map j) := by
  simp [PolynomialEvalBaseChange, aeval_def, eval₂_map]

theorem polynomialEvalBaseChange_inj (C' : K.KCurve Om' F' (f.map j)) : Function.Injective (PolynomialEvalBaseChange j C') := by
  intro p q h
  rw [polynomialEvalBaseChange_apply, polynomialEvalBaseChange_apply] at h
  exact Polynomial.map_injective j j.injective ((transcendental_iff_injective.1 C'.tr) h)

def RatFuncEvalBaseChange (C' : K.KCurve Om' F' (f.map j)) : RatFunc Om →+* F' :=
  IsFractionRing.lift (polynomialEvalBaseChange_inj j C')

theorem ratFuncEvalBaseChange_alg (C' : K.KCurve Om' F' (f.map j)) (p : Om[X]) :
    RatFuncEvalBaseChange j C' (algebraMap Om[X] (RatFunc Om) p) = PolynomialEvalBaseChange j C' p :=
  IsFractionRing.lift_algebraMap _ _

section
variable [Fact (Irreducible (K.HyperellipticDefiningPoly f))]

def ModelFieldMapBaseChange (C' : K.KCurve Om' F' (f.map j)) : AdjoinRoot (K.HyperellipticDefiningPoly f) →+* F' :=
  AdjoinRoot.lift (RatFuncEvalBaseChange j C') C'.y (by
    simp only [K.HyperellipticDefiningPoly, eval₂_sub, eval₂_X_pow, eval₂_C, ratFuncEvalBaseChange_alg, polynomialEvalBaseChange_apply, C'.eq,
      sub_self])

end

theorem exists_functionField_embedding (C : K.KCurve Om F f) (C' : K.KCurve Om' F' (f.map j)) (hf : Squarefree f)
    (hd : 0 < f.natDegree) : ∃ φ : F →+* F', (∀ c, φ (algebraMap Om F c) = algebraMap Om' F' (j c)) ∧
      φ C.x = C'.x ∧ φ C.y = C'.y := by
  have : Fact (Irreducible (K.HyperellipticDefiningPoly f)) := ⟨K.irr_of_squarefree hf hd⟩
  let Ψ := K.S4AlgP2_Psi C
  refine ⟨(ModelFieldMapBaseChange j C').comp Ψ.symm.toRingEquiv.toRingHom, fun c => ?_, ?_, ?_⟩
  · simp only [RingHom.comp_apply]
    change ModelFieldMapBaseChange j C' (Ψ.symm (algebraMap Om F c)) = _
    rw [AlgEquiv.commutes, AdjoinRoot.algebraMap_eq', RingHom.comp_apply, ModelFieldMapBaseChange,
      AdjoinRoot.lift_of, IsScalarTower.algebraMap_apply Om Om[X] (RatFunc Om), ratFuncEvalBaseChange_alg,
      polynomialEvalBaseChange_apply]
    simp
  · have hx : Ψ.symm C.x = K.HyperellipticCoordX f := by
      rw [AlgEquiv.symm_apply_eq]; exact (K.S4AlgP2_Phi_x C).symm
    change ModelFieldMapBaseChange j C' (Ψ.symm C.x) = _
    rw [hx, K.HyperellipticCoordX, AdjoinRoot.algebraMap_eq, ModelFieldMapBaseChange, AdjoinRoot.lift_of,
      ← RatFunc.algebraMap_X, ratFuncEvalBaseChange_alg, polynomialEvalBaseChange_apply]
    simp
  · have hy : Ψ.symm C.y = K.HyperellipticCoordY f := by
      rw [AlgEquiv.symm_apply_eq]; exact (K.S4AlgP2_Phi_y C).symm
    change ModelFieldMapBaseChange j C' (Ψ.symm C.y) = _
    rw [hy, K.HyperellipticCoordY, ModelFieldMapBaseChange, AdjoinRoot.lift_root]

theorem exists_funField_embedding_over_constants : FunFieldEmbeddingOverConstants.{u} := by
  intro Om Om' F F' _ _ _ _ _ _ j f C C' hf hd
  exact exists_functionField_embedding j C C' hf hd

end J
end PadicSections

end
