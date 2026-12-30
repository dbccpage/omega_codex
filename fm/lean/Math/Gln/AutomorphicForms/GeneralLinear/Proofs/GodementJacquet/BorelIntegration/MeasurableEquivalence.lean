import Gln.AutomorphicForms.GeneralLinear.Proofs.GodementJacquet.BorelIntegration.TwoSidedDeterminant

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.GodementJacquet.BorelIntegrationFormula
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ReductionTheory GeneralLinearForms.GodementJacquet

theorem map_wd {α : Type} [MeasurableSpace α] (m : Measure α) (e : α ≃ᵐ α) {f : α → ℝ≥0∞} (hf : Measurable f) :
    (m.withDensity f).map e = (m.map e).withDensity (f ∘ e.symm) := by
  ext s hs
  rw [Measure.map_apply e.measurable hs, withDensity_apply _ (e.measurable hs), withDensity_apply _ hs,
    setLIntegral_map hs (hf.comp e.symm.measurable) e.measurable]
  simp only [Function.comp_apply, MeasurableEquiv.symm_apply_apply]

section
variable {K : Type} [NormedField K] {n : ℕ}

theorem mul_apply_diag_of_UT {u v : Matrix (Fin n) (Fin n) K} (hu : IsUpperTriangularMatrix₂ u) (hv : IsUpperTriangularMatrix₂ v) (i : Fin n) : (u * v) i i = u i i * v i i := by
  rw [mul_apply, Finset.sum_eq_single i]
  · intro e _ he
    rcases lt_or_gt_of_ne he with h | h
    · rw [hu i e h, zero_mul]
    · rw [hv e i h, mul_zero]
  · intro hn; exact absurd (Finset.mem_univ _) hn

theorem continuous_tri : Continuous (fun b : Tri n → K => tri b) := by
  refine continuous_matrix fun a c => ?_
  simp only [tri, of_apply]
  split_ifs
  · exact continuous_apply _
  · exact continuous_const

theorem continuous_trG (u v : Matrix (Fin n) (Fin n) K) : Continuous (trG u v) := by
  refine continuous_pi fun p => ?_
  simp only [triangularTwoSidedMul_apply]
  have : Continuous (fun b : Tri n → K => u * tri b * v) :=
    (continuous_const.matrix_mul continuous_tri).matrix_mul continuous_const
  exact (continuous_apply p.1.2).comp ((continuous_apply p.1.1).comp this)

variable [MeasurableSpace K] [BorelSpace K] [ProperSpace K]

def eG {u v u' v' : Matrix (Fin n) (Fin n) K} (hu : IsUpperTriangularMatrix₂ u) (hv : IsUpperTriangularMatrix₂ v) (hu' : IsUpperTriangularMatrix₂ u') (hv' : IsUpperTriangularMatrix₂ v')
    (h1 : u' * u = 1) (h2 : u * u' = 1) (h3 : v * v' = 1) (h4 : v' * v = 1) : (Tri n → K) ≃ᵐ (Tri n → K) where
  toFun := trG u v
  invFun := trG u' v'
  left_inv b := tri_inj (by
    rw [tri_trG_eq_mul_tri_mul hu' hv', tri_trG_eq_mul_tri_mul hu hv, ← Matrix.mul_assoc, ← Matrix.mul_assoc, h1, Matrix.one_mul,
      Matrix.mul_assoc, h3, Matrix.mul_one])
  right_inv b := tri_inj (by
    rw [tri_trG_eq_mul_tri_mul hu hv, tri_trG_eq_mul_tri_mul hu' hv', ← Matrix.mul_assoc, ← Matrix.mul_assoc, h2, Matrix.one_mul,
      Matrix.mul_assoc, h4, Matrix.mul_one])
  measurable_toFun := (continuous_trG u v).measurable
  measurable_invFun := (continuous_trG u' v').measurable
end

end GeneralLinearForms.GodementJacquet.BorelIntegrationFormula
