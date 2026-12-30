import Gln.AutomorphicForms.GeneralLinear.Proofs.GodementJacquet.BorelIntegration.RightMultiplication

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.GodementJacquet.BorelIntegrationFormula
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ReductionTheory GeneralLinearForms.GodementJacquet

section
variable {K : Type} [Field K] {n : ℕ}

theorem u_apply (y : GL (Fin n) K) (t : Fin n → Kˣ) (d c : Fin n) :
    (y * dg t).val d c = y.val d c * t c := by
  rw [Units.val_mul]
  exact Matrix.mul_diagonal _ _ _ _

theorem u_low (y : GL (Fin n) K) (t : Fin n → Kˣ) (hy : Uni y) {d c : Fin n} (h : c < d) :
    (y * dg t).val d c = 0 := by
  rw [u_apply, hy d c h.le, if_neg (ne_of_gt h), zero_mul]

theorem u_diag (y : GL (Fin n) K) (t : Fin n → Kˣ) (hy : Uni y) (c : Fin n) :
    (y * dg t).val c c = t c := by
  rw [u_apply, hy c c le_rfl, if_pos rfl, one_mul]

theorem triangular_mulVec_triangularRightMul (u : Matrix (Fin n) (Fin n) K) (hu : ∀ d c : Fin n, c < d → u d c = 0) (b : Tri n → K) :
    tri (LinearMap.toMatrix' (trL u) *ᵥ b) = tri b * u := by
  ext a c
  by_cases h : a ≤ c
  · simp only [tri, of_apply, dif_pos h, LinearMap.toMatrix'_mulVec]
    rfl
  · simp only [tri, of_apply, dif_neg h]
    rw [mul_apply]
    refine (Finset.sum_eq_zero fun d _ => ?_).symm
    by_cases had : a ≤ d
    · rw [hu d c (lt_of_lt_of_le (not_le.1 h) had), mul_zero]
    · simp only [tri, of_apply, dif_neg had, zero_mul]

theorem det_triangularRightMul (u : Matrix (Fin n) (Fin n) K) (hu : ∀ d c : Fin n, c < d → u d c = 0) :
    (LinearMap.toMatrix' (trL u)).det = ∏ p : Tri n, u p.1.2 p.1.2 := by
  rw [det_tri_of _ (fun p : Tri n => toLex p.1) (fun p q h => Subtype.ext (toLex.injective h))]
  · refine Finset.prod_congr rfl fun p _ => ?_
    rw [toMatrix_triangularRightMul_apply, if_pos rfl]
  · intro p q h
    rw [toMatrix_triangularRightMul_apply] at h
    split_ifs at h with h1
    · have hle : q.1.2 ≤ p.1.2 := by
        by_contra hc
        exact h (hu _ _ (not_le.1 hc))
      exact Prod.Lex.toLex_le_toLex.2 (Or.inr ⟨h1.symm, hle⟩)
    · exact absurd rfl h
end

end GeneralLinearForms.GodementJacquet.BorelIntegrationFormula
