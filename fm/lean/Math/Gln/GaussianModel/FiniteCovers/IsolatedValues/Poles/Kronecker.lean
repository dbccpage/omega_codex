import Gln.GaussianModel.FiniteCovers.IsolatedValues.Poles.Words.FejerKernels
import Mathlib.Data.Set.Card

namespace FiniteCoverTheory.Isolation
open Filter Finset Fejer

def NearInt (ε x : ℝ) : Prop := ∃ m : ℤ, |x - m| ≤ ε

def Spread {ι : Type} [Fintype ι] (t : ℕ) (γ : ℝ) (β : ι → ℝ) : Prop := ∀ c : ι → ℤ, c ≠ 0 → (∀ l, |c l| ≤ 2 ^ (10 * t)) → γ ≤ |∑ l, c l * β l|

namespace Spread
variable {ι : Type} [Fintype ι] {t M : ℕ} {γ h : ℝ} {β : ι → ℝ} (s : Spread t γ β) (hγ : 0 < γ)
include s hγ

theorem mean (hh : h ≠ 0) (fine : |h| * (2 ^ (10 * t) * ∑ l, |β l|) ≤ 1 / 2) {R : ι → ℕ} (hR : ∀ l, R l ≤ 2 ^ (10 * t))
    (hM : ∏ l, (R l : ℝ) ≤ M * (|h| * γ)) (y : ℝ) (x : ι → ℝ) :
    |∑ j ∈ range M, ∏ l, ‖dir (R l) ((y + h * j) * β l - x l)‖ ^ 2 - M * ∏ l, (R l : ℝ)| ≤ M * (∏ l, (R l : ℝ)) / 2 := by
  simp only [show ∀ (j : ℕ) l, (y + h * j) * β l - x l = j * (h * β l) + (y * β l - x l) from fun _ _ => by ring]
  refine Fejer.mean (by positivity) (fun c n le => ?_) hM _
  have le (l) : |c l| ≤ 2 ^ (10 * t) := (le l).trans (mod_cast hR l)
  simp only [mul_left_comm _ h, ← mul_sum, abs_mul]
  refine ⟨by gcongr; exact s c n le, le_trans ?_ fine⟩
  gcongr
  refine (abs_sum_le_sum_abs ..).trans ?_
  simp only [mul_sum, abs_mul]
  gcongr with l; exact_mod_cast le l

theorem exists_nearInt (N : Fintype.card ι ≤ 2 ^ t) (y : ℝ) (x : ι → ℝ) :
    ∃ u, |u - y| ≤ 2 ^ (11 * t * Fintype.card ι) / γ ∧ ∀ l, NearInt (2 ^ (4 * t))⁻¹ (u * β l - x l) := by
  classical
  set L := 2 ^ (11 * t * Fintype.card ι) / γ
  obtain ⟨M, hM⟩ := exists_nat_gt (2 * L * (2 ^ (10 * t) * ∑ l, |β l|))
  have M0 : (0 : ℝ) < M := lt_of_le_of_lt (by positivity) hM
  have h0 : 0 < L / M := by positivity
  let F (R : ι → ℕ) (j : ℕ) := ∏ l, ‖dir (R l) ((y + L / M * j) * β l - x l)‖ ^ 2
  have mean (R : ι → ℕ) (hR : ∀ l, R l ≤ 2 ^ (10 * t)) : |∑ j ∈ range M, F R j - M * ∏ l, (R l : ℝ)| ≤ M * (∏ l, (R l : ℝ)) / 2 := by
    refine s.mean hγ h0.ne' ?_ hR ?_ y x <;> rw [abs_of_pos h0]
    · rw [div_mul_eq_mul_div, div_le_iff₀ M0]; linarith
    calc _ ≤ ∏ _l : ι, (2 : ℝ) ^ (11 * t) := by gcongr with l; exact_mod_cast (hR l).trans (Nat.pow_le_pow_right two_pos (by omega))
      _ = _ := by simp only [prod_const, card_univ, ← pow_mul, L]; field_simp
  let R (_ : ι) := 2 ^ (10 * t)
  have split (f : ι → ℕ → ℝ) (l) (one : f l 1 = 1) : ∏ i, f i (R i) = f l (R l) * ∏ i, f i (Function.update R l 1 i) := by
    rw [← mul_prod_erase _ _ (mem_univ l), ← mul_prod_erase univ _ (mem_univ l), Function.update_self, one, one_mul]
    exact congrArg _ (prod_congr rfl fun i hi => by rw [Function.update_of_ne (ne_of_mem_erase hi)])
  by_contra! far
  have each : ∀ j ∈ range M, F R j ≤ (2 ^ (4 * t) / 2) ^ 2 * ∑ l, F (Function.update R l 1) j := by
    intro j hj
    obtain ⟨l, hl⟩ := far (y + L / M * j) (by
      rw [add_sub_cancel_left, abs_of_nonneg (by positivity)]
      exact le_trans (by gcongr; exact (mem_range.1 hj).le) (div_mul_cancel₀ L M0.ne').le)
    have := norm_dir_le (R l) (by positivity) ⟨(not_le.1 (not_exists.1 hl _)).le, abs_sub_round _⟩
    rw [dir_sub_int] at this
    refine (split (fun l a => ‖dir a ((y + L / M * j) * β l - x l)‖ ^ 2) l (by simp [dir])).trans_le ?_
    gcongr ?_ ^ 2 * ?_
    · exact this.trans_eq (by field_simp)
    · exact single_le_sum (f := fun l => F (Function.update R l 1) j) (fun _ _ => by positivity) (mem_univ l)
  set P := M * ∏ l, (R l : ℝ)
  have P0 : 0 < P := by simp only [P, R]; positivity
  have less (l) : ∑ j ∈ range M, F (Function.update R l 1) j ≤ 3 / 2 * (P / 2 ^ (10 * t)) := by
    have := (abs_le.1 (mean (Function.update R l 1) fun i => by by_cases i = l <;> simp [*, R, Nat.one_le_two_pow])).2
    have e : P / 2 ^ (10 * t) = M * ∏ i, (Function.update R l 1 i : ℝ) := by
      simp only [P]; rw [split (fun _ a => a) l Nat.cast_one]; simp only [R]; push_cast; field_simp
    linarith
  have := (abs_le.1 (mean R fun _ => le_rfl)).1
  suffices ∑ j ∈ range M, F R j ≤ 3 / 8 * P by linarith
  refine (sum_le_sum each).trans ?_
  rw [← mul_sum, sum_comm]
  calc _ ≤ (2 ^ (4 * t) / 2) ^ 2 * ∑ _l : ι, 3 / 2 * (P / 2 ^ (10 * t)) := by gcongr with l; exact less l
    _ ≤ (2 ^ (4 * t) / 2) ^ 2 * (2 ^ (2 * t) * (3 / 2 * (P / 2 ^ (10 * t)))) := by
      rw [sum_const, nsmul_eq_mul]; gcongr; exact_mod_cast N.trans (Nat.pow_le_pow_right two_pos (by omega))
    _ = _ := by field_simp; ring

theorem ncard_le (fine : |h| * (2 ^ (10 * t) * ∑ l, |β l|) ≤ 1 / 2) (long : (2 ^ t) ^ Fintype.card ι ≤ M * (|h| * γ)) (y : ℝ) (x : ι → ℝ) :
    {j : ℕ | j < M ∧ ∀ l, NearInt (2 * 2 ^ t)⁻¹ ((y + h * j) * β l - x l)}.ncard ≤ M * (8 / 2 ^ t : ℝ) ^ Fintype.card ι := by
  classical
  set A := {j ∈ range M | ∀ l, NearInt (2 * 2 ^ t)⁻¹ ((y + h * (j : ℕ)) * β l - x l)}
  suffices #A ≤ M * (8 / 2 ^ t : ℝ) ^ Fintype.card ι by rw [← Set.ncard_coe_finset] at this; simpa [A] using this
  obtain z | p := eq_or_ne (Fintype.card ι) 0
  · simpa [z] using card_le_card (s := A) (filter_subset ..)
  have up := (abs_le.1 (s.mean hγ (M := M) (R := fun _ => 2 ^ t) (by rintro rfl; exact long.not_gt (by simp)) fine
    (fun _ => Nat.pow_le_pow_right two_pos (by omega)) (by simpa using long) y x)).2
  have low : ∑ _j ∈ A, ∏ _l : ι, ((2 ^ t : ℕ) / 2 : ℝ) ^ 2 ≤ ∑ j ∈ range M, ∏ l, ‖dir (2 ^ t) ((y + h * j) * β l - x l)‖ ^ 2 := by
    refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg (filter_subset .. : A ⊆ _) fun _ _ _ => by positivity)
    gcongr with j hj l
    obtain ⟨m, hm⟩ := (mem_filter.1 hj).2 l
    rw [← dir_sub_int _ _ m]
    exact le_norm_dir ((mul_le_mul_of_nonneg_left hm (by positivity)).trans_eq (by push_cast; field_simp))
  simp only [prod_const, sum_const, card_univ, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat] at up low
  refine le_of_mul_le_mul_right (low.trans ?_) (by positivity)
  rw [mul_assoc, ← mul_pow, show 8 / 2 ^ t * (2 ^ t / 2) ^ 2 = (2 ^ t * 2 : ℝ) by field_simp; ring, mul_pow, ← mul_assoc]
  nlinarith [le_self_pow₀ (one_le_two (α := ℝ)) p, show (0 : ℝ) ≤ M * (2 ^ t) ^ Fintype.card ι by positivity]

end Spread

theorem kronecker : ∀ᶠ t : ℕ in atTop, ∀ (ι : Type) [Fintype ι] (β : ι → ℝ), ∀ γ > 0, Fintype.card ι ≤ 2 ^ t → Spread t γ β →
    ∀ (y : ℝ) (x : ι → ℝ), ∃ u, |u - y| ≤ 2 ^ (11 * t * Fintype.card ι) / γ ∧ ∀ l, NearInt (2 ^ (4 * t))⁻¹ (u * β l - x l) :=
  .of_forall fun _ _ _ _ _ hγ N s => s.exists_nearInt hγ N

end FiniteCoverTheory.Isolation
