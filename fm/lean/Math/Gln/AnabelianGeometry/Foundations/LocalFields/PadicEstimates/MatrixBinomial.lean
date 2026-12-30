import Mathlib
import Gln.AnabelianGeometry.Foundations.PadicHodgeTheory.Decompletion.TateUnitPowerBound
noncomputable section
open Classical Matrix
namespace PadicSections.G.SectionDatumSenTheory

variable {l : ℕ} [Fact l.Prime] {n : Type} [Fintype n] [DecidableEq n]

theorem T6_A_normNat (a : ℕ) : ‖(a : ℂ_[l])‖ ≤ 1 := by
  have e : (a : ℂ_[l]) = zc (a : ℤ_[l]) := by simp [zc]
  rw [e, tate_norm_zc₃]; exact PadicInt.norm_le_one _

theorem T6_A_normL : ‖(l : ℂ_[l])‖ = (l : ℝ)⁻¹ := by
  have e : (l : ℂ_[l]) = zc (l : ℤ_[l]) := by simp [zc]
  rw [e, tate_norm_zc₃, PadicInt.norm_p]

theorem T6_A_mono {M : Matrix n n ℂ_[l]} {r s : ℝ} (h : EntriesNormLe₁₆ M r) (hrs : r ≤ s) : EntriesNormLe₁₆ M s :=
  fun i j => (h i j).trans hrs

theorem T6_A_add {X Y : Matrix n n ℂ_[l]} {r : ℝ} (hX : EntriesNormLe₁₆ X r) (hY : EntriesNormLe₁₆ Y r) : EntriesNormLe₁₆ (X + Y) r :=
  fun i j => by
    rw [Matrix.add_apply]
    exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le (hX i j) (hY i j))

theorem T6_A_smul {X : Matrix n n ℂ_[l]} {r : ℝ} (c : ℂ_[l]) (hX : EntriesNormLe₁₆ X r) : EntriesNormLe₁₆ (c • X) (‖c‖ * r) :=
  fun i j => by
    rw [Matrix.smul_apply, smul_eq_mul, norm_mul]
    exact mul_le_mul_of_nonneg_left (hX i j) (norm_nonneg _)

theorem T6_A_mul {X Y : Matrix n n ℂ_[l]} {r s : ℝ} (hX : EntriesNormLe₁₆ X r) (hY : EntriesNormLe₁₆ Y s) (hr : 0 ≤ r) (hs : 0 ≤ s) :
    EntriesNormLe₁₆ (X * Y) (r * s) := fun i j => by
  rw [Matrix.mul_apply]
  refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (mul_nonneg hr hs) (fun k _ => ?_)
  rw [norm_mul]
  exact mul_le_mul (hX i k) (hY k j) (norm_nonneg _) hr

theorem T6_A_binom {Y : Matrix n n ℂ_[l]} {ε : ℝ} (hY : EntriesNormLe₁₆ Y ε) (h0 : 0 ≤ ε) (h1 : ε ≤ 1) (a : ℕ) :
    EntriesNormLe₁₆ ((1 + Y) ^ a - 1 - (a : ℂ_[l]) • Y) (ε ^ 2) := by
  induction a with
  | zero => intro i j; simp; positivity
  | succ a ih =>
    have e : (1 + Y) ^ (a + 1) - 1 - ((a + 1 : ℕ) : ℂ_[l]) • Y =
        ((1 + Y) ^ a - 1 - (a : ℂ_[l]) • Y) + (Y * ((1 + Y) ^ a - 1 - (a : ℂ_[l]) • Y) + (a : ℂ_[l]) • (Y * Y)) := by
      rw [pow_succ', Matrix.mul_sub, Matrix.mul_sub, Matrix.mul_smul]
      push_cast
      simp only [add_mul, one_mul, mul_one, add_smul, one_smul, smul_add, mul_add]
      abel
    rw [e]
    refine T6_A_add ih (T6_A_add ?_ ?_)
    · refine T6_A_mono (T6_A_mul hY ih h0 (by positivity)) ?_
      calc ε * ε ^ 2 ≤ 1 * ε ^ 2 := by gcongr
        _ = ε ^ 2 := one_mul _
    · refine T6_A_mono (T6_A_smul _ (T6_A_mul hY hY h0 h0)) ?_
      calc ‖(a : ℂ_[l])‖ * (ε * ε) ≤ 1 * (ε * ε) := by gcongr; exact T6_A_normNat a
        _ = ε ^ 2 := by ring

end PadicSections.G.SectionDatumSenTheory
