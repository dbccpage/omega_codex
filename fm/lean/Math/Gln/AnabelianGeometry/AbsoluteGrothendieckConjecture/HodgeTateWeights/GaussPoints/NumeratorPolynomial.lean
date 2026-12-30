import Mathlib

namespace AbsoluteGrothendieck.CurveHodgeTateWeights.GaussPoints
open Polynomial
noncomputable section

variable {K : Type} [Field K] {d : ℕ}

def dep_g (α : Fin (d + 1) → K) (j : Fin (d + 1)) : K[X] := ∏ i ∈ Finset.univ.erase j, (X - C (α i))
def dep_f (α θ : Fin (d + 1) → K) : K[X] := ∑ j, C (θ j) * dep_g α j
def dep_r (α θ : Fin (d + 1) → K) : K[X] := ∑ j ∈ Finset.univ.erase 0, C (θ j) * dep_g α j
def dep_W (α θ : Fin (d + 1) → K) : K[X] :=
  derivative (dep_r α θ) * dep_g α 0 - dep_r α θ * derivative (dep_g α 0)

theorem dep_g_map {L : Type} [Field L] (φ : K →+* L) (α : Fin (d + 1) → K) (j : Fin (d + 1)) :
    (dep_g α j).map φ = dep_g (φ ∘ α) j := by
  simp [dep_g, Polynomial.map_prod]

theorem dep_f_map {L : Type} [Field L] (φ : K →+* L) (α θ : Fin (d + 1) → K) :
    (dep_f α θ).map φ = dep_f (φ ∘ α) (φ ∘ θ) := by
  simp [dep_f, Polynomial.map_sum, dep_g_map]

theorem dep_r_map {L : Type} [Field L] (φ : K →+* L) (α θ : Fin (d + 1) → K) :
    (dep_r α θ).map φ = dep_r (φ ∘ α) (φ ∘ θ) := by
  simp [dep_r, Polynomial.map_sum, dep_g_map]

theorem dep_W_map {L : Type} [Field L] (φ : K →+* L) (α θ : Fin (d + 1) → K) :
    (dep_W α θ).map φ = dep_W (φ ∘ α) (φ ∘ θ) := by
  simp only [dep_W, Polynomial.map_sub, Polynomial.map_mul, ← Polynomial.derivative_map, dep_r_map, dep_g_map]

theorem dep_r_congr (α θ θ' : Fin (d + 1) → K) (h : ∀ j, j ≠ 0 → θ j = θ' j) : dep_r α θ = dep_r α θ' :=
  Finset.sum_congr rfl fun j hj => by rw [h j (Finset.ne_of_mem_erase hj)]

theorem dep_W_congr (α θ θ' : Fin (d + 1) → K) (h : ∀ j, j ≠ 0 → θ j = θ' j) : dep_W α θ = dep_W α θ' := by
  simp only [dep_W, dep_r_congr α θ θ' h]

theorem dep_f_split (α θ : Fin (d + 1) → K) : dep_f α θ = C (θ 0) * dep_g α 0 + dep_r α θ := by
  unfold dep_f dep_r
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ 0)]

theorem dep_g_monic (α : Fin (d + 1) → K) (j : Fin (d + 1)) : (dep_g α j).Monic :=
  monic_prod_of_monic _ _ fun i _ => monic_X_sub_C _

theorem dep_g_deg (α : Fin (d + 1) → K) (j : Fin (d + 1)) : (dep_g α j).natDegree = d := by
  rw [dep_g, natDegree_prod_of_monic _ _ (fun i _ => monic_X_sub_C _)]
  simp [Finset.card_erase_of_mem]

theorem dep_g_eval (α : Fin (d + 1) → K) (j : Fin (d + 1)) (y : K) :
    eval y (dep_g α j) * (y - α j) = ∏ i, (y - α i) := by
  rw [dep_g, eval_prod]
  simp only [eval_sub, eval_X, eval_C]
  exact Finset.prod_erase_mul _ _ (Finset.mem_univ j)

theorem dep_g_eval_ne (α : Fin (d + 1) → K) {j k : Fin (d + 1)} (hjk : k ≠ j) : eval (α k) (dep_g α j) = 0 := by
  rw [dep_g, eval_prod]
  exact Finset.prod_eq_zero (i := k) (Finset.mem_erase.mpr ⟨hjk, Finset.mem_univ _⟩) (by simp)

theorem dep_g_eval_self {α : Fin (d + 1) → K} (hα : Function.Injective α) (j : Fin (d + 1)) :
    eval (α j) (dep_g α j) ≠ 0 := by
  rw [dep_g, eval_prod]
  refine Finset.prod_ne_zero_iff.mpr fun i hi => ?_
  simp only [eval_sub, eval_X, eval_C]
  exact sub_ne_zero.mpr (hα.ne (Finset.ne_of_mem_erase hi).symm)

theorem dep_f_eval (α θ : Fin (d + 1) → K) (y : K) : eval y (dep_f α θ) = ∑ j, θ j * eval y (dep_g α j) := by
  simp [dep_f, eval_finsetSum]

theorem dep_f_coeff (α θ : Fin (d + 1) → K) : (dep_f α θ).coeff d = ∑ j, θ j := by
  simp only [dep_f, finsetSum_coeff, coeff_C_mul]
  refine Finset.sum_congr rfl fun j _ => ?_
  have h := (dep_g_monic α j).leadingCoeff
  rw [leadingCoeff, dep_g_deg] at h
  rw [h, mul_one]

theorem dep_f_deg (α θ : Fin (d + 1) → K) (h : ∑ j, θ j ≠ 0) : (dep_f α θ).natDegree = d := by
  refine natDegree_eq_of_le_of_coeff_ne_zero ?_ (by rw [dep_f_coeff]; exact h)
  refine natDegree_sum_le_of_forall_le _ _ fun j _ => ?_
  exact (natDegree_C_mul_le _ _).trans (dep_g_deg α j).le

theorem dep_W_root (α θ : Fin (d + 1) → K) (y : K) (h0 : eval y (dep_f α θ) = 0)
    (h1 : eval y (derivative (dep_f α θ)) = 0) : eval y (dep_W α θ) = 0 := by
  rw [dep_f_split] at h0 h1
  simp only [derivative_add, derivative_mul, derivative_C, zero_mul, zero_add, eval_add, eval_mul, eval_C] at h0 h1
  simp only [dep_W, eval_sub, eval_mul]
  linear_combination eval y (dep_g α 0) * h1 - eval y (derivative (dep_g α 0)) * h0

theorem dep_r_eval_at {α : Fin (d + 1) → K} (θ : Fin (d + 1) → K) {k : Fin (d + 1)} (hk : k ≠ 0) :
    eval (α k) (dep_r α θ) = θ k * eval (α k) (dep_g α k) := by
  rw [dep_r, eval_finsetSum, Finset.sum_eq_single k]
  · simp
  · intro j _ hjk
    rw [eval_mul, dep_g_eval_ne α (Ne.symm hjk), mul_zero]
  · intro h
    exact absurd (Finset.mem_erase.mpr ⟨hk, Finset.mem_univ _⟩) h

theorem dep_g0_der {α : Fin (d + 1) → K} (hα : Function.Injective α) {k : Fin (d + 1)} (hk : k ≠ 0) :
    eval (α k) (derivative (dep_g α 0)) ≠ 0 := by
  have hm : k ∈ Finset.univ.erase (0 : Fin (d + 1)) := Finset.mem_erase.mpr ⟨hk, Finset.mem_univ _⟩
  rw [dep_g, ← Finset.mul_prod_erase _ _ hm, derivative_mul]
  simp only [derivative_sub, derivative_X, derivative_C, sub_zero, one_mul, eval_add, eval_mul, eval_sub,
    eval_X, eval_C, sub_self, zero_mul, add_zero, eval_prod]
  refine Finset.prod_ne_zero_iff.mpr fun i hi => sub_ne_zero.mpr (hα.ne ?_)
  exact (Finset.ne_of_mem_erase hi).symm

theorem dep_W_ne {α : Fin (d + 1) → K} (hα : Function.Injective α) (θ : Fin (d + 1) → K) {k : Fin (d + 1)}
    (hk : k ≠ 0) (hθ : θ k ≠ 0) : dep_W α θ ≠ 0 := by
  intro h
  have h1 := congrArg (eval (α k)) h
  rw [dep_W, eval_sub, eval_mul, eval_mul, dep_g_eval_ne α hk, mul_zero, zero_sub, dep_r_eval_at θ hk,
    eval_zero, neg_eq_zero] at h1
  exact mul_ne_zero (mul_ne_zero hθ (dep_g_eval_self hα k)) (dep_g0_der hα hk) h1

theorem dep_sum_inv (α θ : Fin (d + 1) → K) (y : K) (hy : ∀ j, y ≠ α j) (h0 : eval y (dep_f α θ) = 0) :
    ∑ j, θ j * (y - α j)⁻¹ = 0 := by
  have hP : ∏ i, (y - α i) ≠ 0 := Finset.prod_ne_zero_iff.mpr fun i _ => sub_ne_zero.mpr (hy i)
  have e : ∀ j, (y - α j)⁻¹ = eval y (dep_g α j) * (∏ i, (y - α i))⁻¹ := fun j => by
    rw [← dep_g_eval α j y, mul_inv, ← mul_assoc, mul_inv_cancel₀ (fun h => hP (by rw [← dep_g_eval α j y, h,
      zero_mul])), one_mul]
  simp only [e, ← mul_assoc, ← Finset.sum_mul]
  rw [← dep_f_eval, h0, zero_mul]

end
end AbsoluteGrothendieck.CurveHodgeTateWeights.GaussPoints
