import Gln.AutomorphicForms.GeneralLinear.Proofs.GodementJacquet.ColumnDeterminant.PermutationSum

open Matrix
open scoped Classical

noncomputable section
namespace GeneralLinearForms.GodementJacquet.ColumnDeterminantExpansion

variable {R : Type} [Ring R] [Algebra ℂ R] {n : ℕ}

theorem adj_pure (X1 X2 X3 X4 : R) (d1 d2 d3 d4 v : ℂ)
    (h1 : X1 * X2 - X2 * X1 = d4 • X3 - d3 • X4) (h2 : X3 * X4 - X4 * X3 = d2 • X1 - d1 • X2) :
    (X1 + algebraMap ℂ R (d1 * (v + 1))) * (X2 + algebraMap ℂ R (d2 * v))
      - (X4 + algebraMap ℂ R (d4 * (v + 1))) * (X3 + algebraMap ℂ R (d3 * v))
      + (X3 + algebraMap ℂ R (d3 * (v + 1))) * (X4 + algebraMap ℂ R (d4 * v))
      - (X2 + algebraMap ℂ R (d2 * (v + 1))) * (X1 + algebraMap ℂ R (d1 * v)) = 0 := by
  have e1 : X1 * X2 = X2 * X1 + (d4 • X3 - d3 • X4) := by rw [← h1]; abel
  have e2 : X3 * X4 = X4 * X3 + (d2 • X1 - d1 • X2) := by rw [← h2]; abel
  simp only [Algebra.algebraMap_eq_smul_one, add_mul, mul_add, smul_mul_assoc, mul_smul_comm, one_mul, mul_one,
    e1, e2]
  module

def ShiftedMatrixEntry (E : Fin n → Fin n → R) (u : ℂ) (k c d : Fin n) : R :=
  E c d + if c = d then algebraMap ℂ R (u + ((n : ℂ) - 1) / 2 - k.val) else 0

def dl (c d : Fin n) : ℂ := if c = d then 1 else 0

theorem Mu_eq (E : Fin n → Fin n → R) (u : ℂ) (k c d : Fin n) :
    ShiftedMatrixEntry E u k c d = E c d + algebraMap ℂ R (dl c d * (u + ((n : ℂ) - 1) / 2 - k.val)) := by
  unfold ShiftedMatrixEntry dl; split_ifs <;> simp

theorem adj_Mu (E : Fin n → Fin n → R) (u : ℂ)
    (hE : ∀ a b c d, E a b * E c d - E c d * E a b = (if b = c then E a d else 0) - if d = a then E c b else 0) :
    Adj (ShiftedMatrixEntry E u) := by
  intro i i' h r s p q
  have hv : u + ((n : ℂ) - 1) / 2 - (i.val : ℂ) = (u + ((n : ℂ) - 1) / 2 - (i'.val : ℂ)) + 1 := by
    rw [h]; push_cast; ring
  simp only [Mu_eq]
  rw [hv]
  refine adj_pure (E r p) (E s q) (E r q) (E s p) _ _ _ _ _ ?_ ?_
  · rw [hE]; unfold dl
    simp only [eq_comm (a := p) (b := s), eq_comm (a := q) (b := r)]
    by_cases a1 : s = p <;> by_cases a2 : r = q <;> simp [a1, a2]
  · rw [hE]; unfold dl
    simp only [eq_comm (a := q) (b := s), eq_comm (a := p) (b := r)]
    by_cases a1 : s = q <;> by_cases a2 : r = p <;> simp [a1, a2]

theorem expand (M : Fin n → Fin n → Fin n → R) (cA cB : Fin n → Fin n → ℂ) :
    ((List.finRange n).map fun k => ∑ c, ∑ d, (cA k c * cB k d) • M k c d).prod
      = ∑ c : Fin n → Fin n, ∑ d : Fin n → Fin n, ((∏ k, cA k (c k)) * ∏ k, cB k (d k)) • P M c d := by
  have key : ∀ f : Fin n → R, ((List.finRange n).map f).prod = MultilinearMap.mkPiAlgebraFin ℂ n R f := by
    intro f; rw [MultilinearMap.mkPiAlgebraFin_apply, List.ofFn_eq_map]
  rw [key, MultilinearMap.map_sum]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [MultilinearMap.map_sum]
  refine Finset.sum_congr rfl fun d _ => ?_
  rw [MultilinearMap.map_smul_univ, Finset.prod_mul_distrib, P, key]

theorem expand' (M : Fin n → Fin n → Fin n → R) (Y Z : Matrix (Fin n) (Fin n) ℂ) (σ : Equiv.Perm (Fin n)) :
    ((List.finRange n).map fun k => ∑ c, ∑ d, (Z c (σ k) * Y k d) • M k c d).prod
      = ∑ a : Fin n → Fin n, ∑ d : Fin n → Fin n, ((∏ j, Z (a j) j) * ∏ k, Y k (d k)) • P M (a ∘ σ) d := by
  rw [expand M (fun k c => Z c (σ k)) (fun k d => Y k d)]
  refine Fintype.sum_equiv (σ.arrowCongr (Equiv.refl _)) _ _ fun c => ?_
  have e1 : ((σ.arrowCongr (Equiv.refl (Fin n))) c) ∘ σ = c := by ext k; simp [Equiv.arrowCongr]
  have e2 : ∏ j, Z ((σ.arrowCongr (Equiv.refl (Fin n))) c j) j = ∏ k, Z (c k) (σ k) := by
    rw [← Equiv.prod_comp σ]
    refine Finset.prod_congr rfl fun k _ => ?_
    simp [Equiv.arrowCongr]
  rw [e1, e2]

theorem calc1 {M : Fin n → Fin n → Fin n → R} (hM : Adj M) (Y Z : Matrix (Fin n) (Fin n) ℂ)
    (hdet : Z.det * Y.det = 1) :
    ∑ σ : Equiv.Perm (Fin n), (σ.sign : ℤ) •
      ((List.finRange n).map fun k => ∑ c, ∑ d, (Z c (σ k) * Y k d) • M k c d).prod = F M id id := by
  have s1 : ∑ σ : Equiv.Perm (Fin n), (σ.sign : ℤ) •
      ((List.finRange n).map fun k => ∑ c, ∑ d, (Z c (σ k) * Y k d) • M k c d).prod
      = ∑ a : Fin n → Fin n, ∑ d : Fin n → Fin n, ((∏ j, Z (a j) j) * ∏ k, Y k (d k)) • F M a d := by
    simp only [expand', Finset.smul_sum, F]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun d _ => Finset.sum_congr rfl fun σ _ => ?_
    rw [smul_comm]
  rw [s1, sum_perm _ fun a ha => Finset.sum_eq_zero fun d _ => by rw [F_left_zero M a d ha, smul_zero]]
  have s2 : ∀ α : Equiv.Perm (Fin n), ∑ d : Fin n → Fin n, ((∏ j, Z (α j) j) * ∏ k, Y k (d k)) • F M α d
      = ∑ δ : Equiv.Perm (Fin n), (((α.sign : ℤ) : ℂ) * (∏ j, Z (α j) j) * ((((δ.sign : ℤ) : ℂ)) * ∏ k, Yᵀ (δ k) k)) • F M id id := by
    intro α
    rw [sum_perm _ fun d hd => by rw [F_right_zero hM _ d hd, smul_zero]]
    refine Finset.sum_congr rfl fun δ _ => ?_
    have := F_left M id δ α
    have t2 := F_right hM id δ id
    simp only [Function.id_comp] at this t2
    rw [this, t2, ← Int.cast_smul_eq_zsmul ℂ, ← Int.cast_smul_eq_zsmul ℂ, smul_smul, smul_smul]
    congr 1
    simp only [Matrix.transpose_apply]; ring
  simp only [s2]
  simp only [← Finset.sum_smul, ← Finset.mul_sum, ← Finset.sum_mul]
  rw [← Matrix.det_apply', ← Matrix.det_apply', Matrix.det_transpose, hdet, one_smul]

end GeneralLinearForms.GodementJacquet.ColumnDeterminantExpansion
