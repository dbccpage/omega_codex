import Mathlib
set_option autoImplicit false
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.AuxiliaryPlaceOperator

section val
variable {L Γ : Type} [Field L] [LinearOrderedCommGroupWithZero Γ] (v : Valuation L Γ)

theorem v_sign (s : ℤˣ) (x : L) : v (s • x) = v x := by
  rcases Int.units_eq_one_or s with rfl | rfl
  · simp
  · simp [Units.neg_smul, Valuation.map_neg]

theorem v_mul_lt {a b : L} (ha : v a < 1) (hb : v b ≤ 1) : v (a * b) < 1 := by
  rw [map_mul]
  calc v a * v b ≤ v a * 1 := mul_le_mul' le_rfl hb
    _ = v a := mul_one _
    _ < 1 := ha

theorem v_mul_lt' {a b : L} (ha : v a ≤ 1) (hb : v b < 1) : v (a * b) < 1 := by
  rw [mul_comm]; exact v_mul_lt v hb ha

theorem v_mul_le1 {a b : L} (ha : v a ≤ 1) (hb : v b ≤ 1) : v (a * b) ≤ 1 := by
  rw [map_mul]
  calc v a * v b ≤ 1 * 1 := mul_le_mul' ha hb
    _ = 1 := one_mul _

theorem prod_int {α : Type} (s : Finset α) (a : α → L) (ha : ∀ i ∈ s, v (a i) ≤ 1) : v (∏ i ∈ s, a i) ≤ 1 := by
  rw [map_prod]
  exact Finset.prod_le_one' fun i hi => ha i hi

theorem prod_cong {α : Type} (s : Finset α) (a b : α → L) (ha : ∀ i ∈ s, v (a i) ≤ 1) (hb : ∀ i ∈ s, v (b i) ≤ 1)
    (hab : ∀ i ∈ s, v (a i - b i) < 1) : v (∏ i ∈ s, a i - ∏ i ∈ s, b i) < 1 := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.prod_insert hi]
    have e : a i * ∏ j ∈ s, a j - b i * ∏ j ∈ s, b j =
        a i * (∏ j ∈ s, a j - ∏ j ∈ s, b j) + (a i - b i) * ∏ j ∈ s, b j := by ring
    rw [e]
    refine lt_of_le_of_lt (Valuation.map_add _ _ _) (max_lt ?_ ?_)
    · exact v_mul_lt' v (ha i (Finset.mem_insert_self _ _))
        (ih (fun j hj => ha j (Finset.mem_insert_of_mem hj)) (fun j hj => hb j (Finset.mem_insert_of_mem hj))
          (fun j hj => hab j (Finset.mem_insert_of_mem hj)))
    · exact v_mul_lt v (hab i (Finset.mem_insert_self _ _))
        (prod_int v s b fun j hj => hb j (Finset.mem_insert_of_mem hj))

set_option linter.unusedSectionVars false
variable {ι : Type} [Fintype ι] [DecidableEq ι]

theorem det_int (A : Matrix ι ι L) (hA : ∀ i j, v (A i j) ≤ 1) : v A.det ≤ 1 := by
  rw [Matrix.det_apply]
  refine Valuation.map_sum_le _ fun σ _ => ?_
  rw [v_sign]
  exact prod_int v _ _ fun i _ => hA _ _

theorem det_cong (A A' : Matrix ι ι L) (hA : ∀ i j, v (A i j) ≤ 1) (hA' : ∀ i j, v (A' i j) ≤ 1)
    (h : ∀ i j, v (A i j - A' i j) < 1) : v (A.det - A'.det) < 1 := by
  rw [Matrix.det_apply, Matrix.det_apply, ← Finset.sum_sub_distrib]
  refine Valuation.map_sum_lt _ one_ne_zero fun σ _ => ?_
  rw [← smul_sub, v_sign]
  exact prod_cong v _ _ _ (fun i _ => hA _ _) (fun i _ => hA' _ _) fun i _ => h _ _

theorem mul_int (A A' : Matrix ι ι L) (hA : ∀ i j, v (A i j) ≤ 1) (hA' : ∀ i j, v (A' i j) ≤ 1) (i j : ι) :
    v ((A * A') i j) ≤ 1 := by
  rw [Matrix.mul_apply]
  exact Valuation.map_sum_le _ fun l _ => v_mul_le1 v (hA _ _) (hA' _ _)

theorem valuation_mul_apply_lt_one (A A' : Matrix ι ι L) (hA : ∀ i j, v (A i j) < 1) (hA' : ∀ i j, v (A' i j) ≤ 1) (i j : ι) :
    v ((A * A') i j) < 1 := by
  rw [Matrix.mul_apply]
  exact Valuation.map_sum_lt _ one_ne_zero fun l _ => v_mul_lt v (hA _ _) (hA' _ _)

theorem adj_int (A : Matrix ι ι L) (hA : ∀ i j, v (A i j) ≤ 1) (i j : ι) : v (A.adjugate i j) ≤ 1 := by
  rw [Matrix.adjugate_apply]
  refine det_int v _ fun a b => ?_
  rw [Matrix.updateRow_apply]
  split_ifs
  · rw [Pi.single_apply]; split_ifs <;> simp
  · exact hA _ _

theorem inv_int (A : Matrix ι ι L) (hA : ∀ i j, v (A i j) ≤ 1) (hd : v A.det = 1) (i j : ι) : v (A⁻¹ i j) ≤ 1 := by
  rw [Matrix.inv_def, Matrix.smul_apply, Ring.inverse_eq_inv', smul_eq_mul, map_mul, map_inv₀, hd, inv_one, one_mul]
  exact adj_int v A hA i j

theorem unit_of_cong {a b : L} (ha : v a ≤ 1) (hb : v b ≤ 1) (h : v (a * b - 1) < 1) : v a = 1 := by
  have h1 : v (a * b) = 1 := by
    have := Valuation.map_add_eq_of_lt_left v (x := 1) (y := a * b - 1) (by simpa using h)
    simpa using this
  rw [map_mul] at h1
  refine le_antisymm ha ?_
  by_contra hlt0
  have hlt := lt_of_not_ge hlt0
  have : v a * v b < 1 := by
    calc v a * v b ≤ v a * 1 := mul_le_mul' le_rfl hb
      _ = v a := mul_one _
      _ < 1 := hlt
  exact absurd h1 (ne_of_lt this)

end val
end ArtinGaloisProofs.AuxiliaryPlaceOperator
