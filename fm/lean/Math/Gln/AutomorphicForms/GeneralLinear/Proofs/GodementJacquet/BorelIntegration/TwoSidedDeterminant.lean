import Gln.AutomorphicForms.GeneralLinear.Proofs.GodementJacquet.BorelIntegration.MeasurePreserving

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.GodementJacquet.BorelIntegrationFormula
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ReductionTheory GeneralLinearForms.GodementJacquet

section
variable {K : Type} [Field K] {n : ℕ}

def IsUpperTriangularMatrix₂ (u : Matrix (Fin n) (Fin n) K) : Prop := ∀ d c : Fin n, c < d → u d c = 0

def trG (u v : Matrix (Fin n) (Fin n) K) : (Tri n → K) →ₗ[K] (Tri n → K) where
  toFun b p := (u * tri b * v) p.1.1 p.1.2
  map_add' x y := by ext p; simp only [tri_add, Matrix.mul_add, Matrix.add_mul, Matrix.add_apply, Pi.add_apply]
  map_smul' r x := by
    ext p; simp only [tri_smul, Matrix.mul_smul, Matrix.smul_mul, Matrix.smul_apply, Pi.smul_apply, RingHom.id_apply]

theorem triangularTwoSidedMul_apply (u v : Matrix (Fin n) (Fin n) K) (b : Tri n → K) (p : Tri n) :
    trG u v b p = (u * tri b * v) p.1.1 p.1.2 := rfl

theorem isUpperTriangularMatrix_triangular (b : Tri n → K) : IsUpperTriangularMatrix₂ (tri b) := fun d c h => by
  simp only [tri, of_apply, dif_neg (not_le.2 h)]

theorem isUpperTriangularMatrix_mul {u v : Matrix (Fin n) (Fin n) K} (hu : IsUpperTriangularMatrix₂ u) (hv : IsUpperTriangularMatrix₂ v) : IsUpperTriangularMatrix₂ (u * v) := fun d c h => by
  rw [mul_apply]
  refine Finset.sum_eq_zero fun e _ => ?_
  by_cases hde : e < d
  · rw [hu d e hde, zero_mul]
  · rw [hv e c (lt_of_lt_of_le h (not_lt.1 hde)), mul_zero]

theorem tri_trG_eq_mul_tri_mul {u v : Matrix (Fin n) (Fin n) K} (hu : IsUpperTriangularMatrix₂ u) (hv : IsUpperTriangularMatrix₂ v) (b : Tri n → K) :
    tri (trG u v b) = u * tri b * v := by
  ext a c
  by_cases h : a ≤ c
  · simp only [tri, of_apply, dif_pos h, triangularTwoSidedMul_apply]
  · simp only [tri, of_apply, dif_neg h]
    exact (isUpperTriangularMatrix_mul (isUpperTriangularMatrix_mul hu (isUpperTriangularMatrix_triangular b)) hv a c (not_le.1 h)).symm

theorem tri_inj {b b' : Tri n → K} (h : tri b = tri b') : b = b' := by
  funext p
  have := congrFun (congrFun h p.1.1) p.1.2
  simpa [tri, of_apply, dif_pos p.2] using this

theorem trG_apply_dgT {u v : Matrix (Fin n) (Fin n) K} (hu : IsUpperTriangularMatrix₂ u) (hv : IsUpperTriangularMatrix₂ v) (b : Tri n → K) (i : Fin n) :
    trG u v b (dgT i) = u i i * b (dgT i) * v i i := by
  rw [triangularTwoSidedMul_apply]
  show (u * tri b * v) i i = _
  rw [mul_apply, Finset.sum_eq_single i]
  · rw [mul_apply, Finset.sum_eq_single i]
    · simp only [tri, of_apply, dif_pos (le_refl i)]; rfl
    · intro d _ hd
      rcases lt_or_gt_of_ne hd with h | h
      · rw [hu i d h, zero_mul]
      · rw [isUpperTriangularMatrix_triangular b d i h, mul_zero]
    · intro hn; exact absurd (Finset.mem_univ _) hn
  · intro e _ he
    rcases lt_or_gt_of_ne he with h | h
    · rw [isUpperTriangularMatrix_mul hu (isUpperTriangularMatrix_triangular b) i e h, zero_mul]
    · rw [hv e i h, mul_zero]
  · intro hn; exact absurd (Finset.mem_univ _) hn

theorem toMatrix_trG_apply (u v : Matrix (Fin n) (Fin n) K) (p q : Tri n) :
    LinearMap.toMatrix' (trG u v) p q = u p.1.1 q.1.1 * v q.1.2 p.1.2 := by
  rw [LinearMap.toMatrix'_apply]
  show (u * tri (Pi.single q (1 : K)) * v) p.1.1 p.1.2 = _
  simp only [mul_apply, tri_single]
  rw [Finset.sum_eq_single q.1.2]
  · rw [Finset.sum_eq_single q.1.1]
    · simp
    · intro d _ hd; simp [hd]
    · intro hn; exact absurd (Finset.mem_univ _) hn
  · intro e _ he
    exact mul_eq_zero_of_left (Finset.sum_eq_zero fun d _ => by simp [he]) _
  · intro hn; exact absurd (Finset.mem_univ _) hn

theorem det_toMatrix_trG_eq_prod {u v : Matrix (Fin n) (Fin n) K} (hu : IsUpperTriangularMatrix₂ u) (hv : IsUpperTriangularMatrix₂ v) :
    (LinearMap.toMatrix' (trG u v)).det = ∏ p : Tri n, u p.1.1 p.1.1 * v p.1.2 p.1.2 := by
  rw [det_tri_of _ (fun p : Tri n => toLex (p.1.2, OrderDual.toDual p.1.1)) (fun p q h => by
    have := toLex.injective h
    simp only [Prod.mk.injEq, OrderDual.toDual_inj] at this
    exact Subtype.ext (Prod.ext this.2 this.1))]
  · exact Finset.prod_congr rfl fun p _ => toMatrix_trG_apply u v p p
  · intro p q h
    rw [toMatrix_trG_apply] at h
    have h1 : p.1.1 ≤ q.1.1 := by
      by_contra hc; exact h (by rw [hu _ _ (not_le.1 hc), zero_mul])
    have h2 : q.1.2 ≤ p.1.2 := by
      by_contra hc; exact h (by rw [hv _ _ (not_le.1 hc), mul_zero])
    rcases h2.lt_or_eq with h2 | h2
    · exact Prod.Lex.toLex_le_toLex.2 (Or.inl h2)
    · exact Prod.Lex.toLex_le_toLex.2 (Or.inr ⟨h2, h1⟩)
end

end GeneralLinearForms.GodementJacquet.BorelIntegrationFormula
