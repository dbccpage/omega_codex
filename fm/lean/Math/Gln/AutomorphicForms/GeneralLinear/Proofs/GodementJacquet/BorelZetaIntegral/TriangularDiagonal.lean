import Gln.AutomorphicForms.GeneralLinear.Proofs.GodementJacquet.BorelZetaIntegral.InducedGrowth

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.GodementJacquet.BorelZetaIntegralFormula
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ReductionTheory GeneralLinearForms.GodementJacquet

section
variable {K : Type} [Field K] {n : ℕ}

theorem tri_diag (b : Tri n → K) (i : Fin n) : tri b i i = b (dgT i) := by
  simp [tri, dgT]

theorem tri_low (b : Tri n → K) (a c : Fin n) (h : c < a) : tri b a c = 0 := by
  simp [tri, not_le.2 h]

theorem tri_det (b : Tri n → K) : (of (tri b)).det = ∏ i, b (dgT i) := by
  rw [Matrix.det_of_isUpperTriangular]
  · exact Finset.prod_congr rfl fun i _ => tri_diag b i
  · intro a c h; exact tri_low b a c h

theorem tri_unit (b : Tri n → K) (hb : ∀ i, b (dgT i) ≠ 0) : IsUnit (of (tri b)) := by
  rw [Matrix.isUnit_iff_isUnit_det, tri_det]
  exact (Finset.prod_ne_zero_iff.2 fun i _ => hb i).isUnit

def tu (b : Tri n → K) (hb : ∀ i, b (dgT i) ≠ 0) : Fin n → Kˣ := fun i => Units.mk0 _ (hb i)

theorem tri_dec (b : Tri n → K) (hb : ∀ i, b (dgT i) ≠ 0) :
    ∃ y : GL (Fin n) K, Uni y ∧ (y * dg (tu b hb)).val = tri b := by
  refine ⟨(tri_unit b hb).unit * (dg (tu b hb))⁻¹, fun a c hca => ?_, ?_⟩
  · show (of (tri b) * diagonal fun i => ((tu b hb i)⁻¹ : Kˣ).val) a c = _
    rw [Matrix.mul_diagonal]
    rcases hca.lt_or_eq with h | h
    · rw [if_neg (ne_of_gt h)]
      show tri b a c * _ = 0
      rw [tri_low b a c h, zero_mul]
    · subst h
      rw [if_pos rfl]
      show tri b c c * _ = 1
      rw [tri_diag]
      simp [tu, hb c]
  · rw [mul_assoc, inv_mul_cancel, mul_one]; rfl

theorem diag_mul (b : Tri n → K) (y : GL (Fin n) K) (t : Fin n → Kˣ) (hy : Uni y) (i : Fin n) :
    (tri b * (y * dg t).val) i i = b (dgT i) * t i := by
  rw [Matrix.mul_apply, Finset.sum_eq_single i]
  · rw [tri_diag]
    show b (dgT i) * (y.val * diagonal fun j => (t j).val) i i = _
    rw [Matrix.mul_diagonal, hy i i le_rfl, if_pos rfl, one_mul]
  · intro d _ hd
    rcases lt_or_gt_of_ne hd with h | h
    · rw [tri_low b i d h, zero_mul]
    · show tri b i d * (y.val * diagonal fun j => (t j).val) d i = 0
      rw [Matrix.mul_diagonal, hy d i h.le, if_neg (ne_of_gt h), zero_mul, mul_zero]
  · simp

theorem tri_of_diag_zero (b : Tri n → K) (hb : ¬ ∀ i, b (dgT i) ≠ 0) (κ : GL (Fin n) K) :
    ¬ IsUnit (of (of.symm (tri b * κ.val))) := by
  intro h
  apply hb
  intro i
  have h1 : IsUnit (of (tri b)) := by
    have := h.mul (κ⁻¹).isUnit
    simp [mul_assoc] at this
    exact this
  rw [Matrix.isUnit_iff_isUnit_det, tri_det, isUnit_iff_ne_zero, Finset.prod_ne_zero_iff] at h1
  exact h1 i (Finset.mem_univ _)
end

end GeneralLinearForms.GodementJacquet.BorelZetaIntegralFormula
