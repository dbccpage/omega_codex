import Gln.AutomorphicForms.GeneralLinear.NumberFields.LFunctions.GodementJacquetRankinSelberg.Lemmas

open Matrix MeasureTheory Filter
open scoped Classical Topology

noncomputable section
namespace WeightedShifting.HoweGaussDecomposition
variable {F : Type} [NormedField F] {n : ℕ} {δ e : Fˣ}

theorem radius_pos (d : ℤ) : 0 < radius δ e d := by
  have := norm_pos_iff.2 δ.ne_zero; have := norm_pos_iff.2 e.ne_zero
  unfold radius; positivity
theorem radius_mul (d d' : ℤ) : radius δ e d * radius δ e d' = ‖e.val‖ * radius δ e (d + d') := by
  have := norm_pos_iff.2 δ.ne_zero; have := norm_pos_iff.2 e.ne_zero
  unfold radius; rw [zpow_add₀ (by positivity)]; ring
theorem radius_one : ‖e.val‖ * radius δ e 1 = ‖δ.val‖ := by
  have := norm_pos_iff.2 e.ne_zero
  unfold radius; rw [zpow_one]; field_simp
theorem radius_zero : radius δ e 0 = ‖e.val‖ := by simp [radius]
theorem radius_eq (d : ℤ) : radius δ e d = ‖(e * (δ / e ^ 2) ^ d).val‖ := by simp [radius]
theorem sum_le [IsUltrametricDist F] {ι : Type} [Fintype ι] {f : ι → F} {r : ℝ} (hr : 0 ≤ r) (h : ∀ i, ‖f i‖ ≤ r) : ‖∑ i, f i‖ ≤ r :=
  IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg hr fun i _ => h i
theorem add_le [IsUltrametricDist F] {x y : F} {r : ℝ} (hx : ‖x‖ ≤ r) (hy : ‖y‖ ≤ r) : ‖x + y‖ ≤ r :=
  (IsUltrametricDist.norm_add_le_max x y).trans (max_le hx hy)
theorem sum_mul_le [IsUltrametricDist F] {f g : Fin n → F} {a b : ℤ} (hf : ∀ l, ‖f l‖ ≤ radius δ e (l.val - a)) (hg : ∀ l, ‖g l‖ ≤ radius δ e (b - l.val)) :
    ‖∑ l, f l * g l‖ ≤ ‖e.val‖ * radius δ e (b - a) := by
  refine sum_le (mul_nonneg (norm_nonneg _) (radius_pos _).le) fun l => ?_
  rw [norm_mul, show b - a = (l.val - a) + (b - l.val) by ring, ← radius_mul]
  exact mul_le_mul (hf l) (hg l) (norm_nonneg _) (radius_pos _).le

def col (c : Fin (n + 1) → F) : Mx (n + 1) F := fun i k => if k = 0 then c i else one i k
theorem mul_col (x : Mx (n + 1) F) (c : Fin (n + 1) → F) : mul x (col c) = fun i k => if k = 0 then (of x *ᵥ c) i else x i k := by
  funext i k
  rw [mul_apply]
  by_cases h : k = 0
  · simp [col, h, mulVec, dotProduct]
  · simp [col, h, WeightedShifting.one_apply]
theorem col_mul_col (c d : Fin (n + 1) → F) (h : d 0 = 0) : mul (col c) (col (Pi.single 0 1 + d)) = col (c + d) := by
  rw [mul_col]
  funext i k
  by_cases hk : k = 0
  · simp only [col, hk, if_true, mulVec, dotProduct, of_apply, Fin.sum_univ_succ, WeightedShifting.one_apply]
    rcases Fin.eq_zero_or_eq_succ i with rfl | ⟨i, rfl⟩
    · simp [h, (Fin.succ_ne_zero _).symm]
    · simp [h]
  · simp [col, hk]
theorem col_single : col (Pi.single 0 1 : Fin (n + 1) → F) = one := by
  funext i k
  by_cases hk : k = 0
  · simp [col, hk, WeightedShifting.one_apply, Pi.single_apply]
  · simp [col, hk]
theorem norm_col_sub (d : Fin (n + 1) → F) : ‖col (Pi.single 0 1 + d) - one‖ ≤ ‖d‖ := (norm_le_iff (norm_nonneg _)).2 fun i k => by
  by_cases hk : k = 0
  · simpa [col, hk, WeightedShifting.one_apply, Pi.single_apply] using norm_le_pi_norm d i
  · simp [col, hk]
def pad (n : ℕ) {j : ℕ} (c : Fin (j + 1) → F) (i : Fin n) : F := if h : i.val < j + 1 then c ⟨i, h⟩ else 0
theorem firstCol_eq {j : ℕ} (c : Fin (j + 1) → F) : firstCol (n + 1) c = col (pad (n + 1) c) := by
  funext i k
  simp [firstCol, col, pad, WeightedShifting.one_apply]
theorem elem_zero (i k : ℕ) : elem n i k (0 : F) = one := by
  funext a b; simp [elem]

end WeightedShifting.HoweGaussDecomposition
