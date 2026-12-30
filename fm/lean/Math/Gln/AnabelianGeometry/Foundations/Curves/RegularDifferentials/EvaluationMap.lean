import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.RegularDifferentials.EvaluationKernel
import Gln.AnabelianGeometry.Foundations.Curves.RegularDifferentials.DualBasisDescent

noncomputable section

open Classical

namespace PadicSections.G.Mv.DifferentialEvaluationMap

open PadicSections.G.ThetaVarieties PadicSections.B PadicSections.G.Mv.SubspaceAvoidance PadicSections.G.Mv.PointDivisorDegreeEll PadicSections.G.Mv.RationalPointChoice PadicSections.G.Mv.DifferentialKernelMembership

section
variable {K Ω : Type} [Field K] [Field Ω] [Algebra K Ω] {C : Cv K Ω}

def ev (hF : IsFunField Ω C.F) (hΩ : IsAlgClosed Ω) (Δ : CoordinateDerivation₂ C) {n : ℕ} (E : Fin n → C.CurvePlace₂)
    (v : C.F) (hvu : ∀ i, IsUnif (E i) v) : Δ.FormsWithBoundedPoles 0 →ₗ[Ω] (Fin n → Ω) where
  toFun x j := C.vl (E j) ((x : C.F) / Δ.dr v)
  map_add' x y := by
    funext j
    have hx := div_mem Δ (hvu j) x.2
    have hy := div_mem Δ (hvu j) y.2
    have h := (C.placeValue_sum_algebraMap_mul hF hΩ (E j) ![1, 1] ![(x : C.F) / Δ.dr v, (y : C.F) / Δ.dr v]
      (fun i => by fin_cases i <;> simpa)).2
    simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, map_one, one_mul] at h
    simp only [Submodule.coe_add, Pi.add_apply, add_div]
    exact h
  map_smul' a x := by
    funext j
    have hx := div_mem Δ (hvu j) x.2
    have h := (C.placeValue_sum_algebraMap_mul hF hΩ (E j) ![a] ![(x : C.F) / Δ.dr v]
      (fun i => by fin_cases i; simpa)).2
    simp only [Fin.sum_univ_one, Matrix.cons_val_zero] at h
    simp only [Submodule.coe_smul, Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Algebra.smul_def,
      mul_div_assoc]
    exact h

theorem ev_apply (hF : IsFunField Ω C.F) (hΩ : IsAlgClosed Ω) (Δ : CoordinateDerivation₂ C) {n : ℕ} (E : Fin n → C.CurvePlace₂)
    (v : C.F) (hvu : ∀ i, IsUnif (E i) v) (x : Δ.FormsWithBoundedPoles 0) (j : Fin n) :
    ev hF hΩ Δ E v hvu x j = C.vl (E j) ((x : C.F) / Δ.dr v) := rfl

end

end PadicSections.G.Mv.DifferentialEvaluationMap
