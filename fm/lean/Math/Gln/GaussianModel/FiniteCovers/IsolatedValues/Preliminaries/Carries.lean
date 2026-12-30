import Gln.GaussianModel.FiniteCovers.IsolatedValues.MarkVariables
import Gln.GaussianModel.FiniteCovers.Entropy.Shannon

noncomputable section
namespace FiniteCoverTheory.Isolation.Basics
open Entropy Matrix Real Set
open scoped BigOperators

theorem exists_root (n : ℕ) : ∃ q : ℝ, 1 ≤ q ∧ (2 : ℝ) ^ (n / 8 : ℝ) = q ∧ (2 : ℝ) ^ (n / 4 : ℝ) = q ^ 2 ∧ (2 : ℝ) ^ (n / 2 : ℝ) = q ^ 4 ∧
    (2 : ℝ) ^ n = q ^ 8 ∧ (4 : ℝ) ^ n = q ^ 16 := by
  refine ⟨_, one_le_rpow one_le_two (by positivity), rfl, ?_⟩
  rw [show (4 : ℝ) ^ n = (2 ^ 2) ^ n by norm_num]
  simp only [← rpow_natCast, ← rpow_mul zero_le_two]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> congr 1 <;> push_cast <;> ring

variable {N D n : ℕ} [NeZero N] {θ ε : ℝ} {Ω α β κ W : Type*} [Fintype Ω]

theorem exists_ball (a : ℝ) (h : 0 ≤ ε) : ∃ s : Finset ℤ, s.card ≤ 2 * ε + 1 ∧ ∀ j : ℤ, |j - a| ≤ ε → j ∈ s := by
  refine ⟨.Icc ⌈a - ε⌉ ⌊a + ε⌋, ?_, fun j l => ?_⟩
  · rw [Int.card_Icc, ← Int.cast_natCast, Int.toNat_eq_max]; push_cast
    exact max_le (by linarith [Int.floor_le (a + ε), Int.le_ceil (a - ε)]) (by positivity)
  · rw [Finset.mem_Icc, Int.ceil_le, Int.le_floor]; constructor <;> linarith [abs_le.1 l]

theorem pr_zmod_val (P : ℕ → Prop) : pr (fun j : ZMod N => P j.val) = {j | j < N ∧ P j}.ncard / N := by
  rw [prob_eq_card, ZMod.card]; congr 2
  exact Nat.card_congr ⟨fun j => ⟨j.1.val, j.1.val_lt, j.2⟩, fun j => ⟨j.1, by simpa [Nat.mod_eq_of_lt j.2.1] using j.2.2⟩, fun _ => by simp,
    fun j => by simp [Nat.mod_eq_of_lt j.2.1]⟩

theorem prob_abs_mul_sub_le (ne : θ ≠ 0) (h : 0 ≤ ε) (a : ℝ) : pr (fun j : ZMod N => |θ * j.val - a| ≤ ε) ≤ (2 * (ε / |θ|) + 1) / N := by
  obtain ⟨s, l, m⟩ := exists_ball (a / θ) (by positivity : 0 ≤ ε / |θ|)
  grw [pr_zmod_val fun j => |θ * j - a| ≤ ε, ← l]; gcongr ?_ / _; rw [Nat.cast_le, ← ncard_coe_finset]
  refine ncard_le_ncard_of_injOn Nat.cast (fun j e => m _ ?_) Nat.cast_injective.injOn
  grw [← e.2, ← abs_div, sub_div, mul_div_cancel_left₀ _ ne, Int.cast_natCast]

theorem pr_near_int_le (span : 1 ≤ |θ| * N) (h : 0 ≤ ε) (a : ℝ) :
    pr (fun j : ZMod N => ∃ m : ℤ, |a + θ * j.val - m| ≤ ε) ≤ 6 * ε + 3 * |θ| := by
  obtain big | small := le_total (1 / 2) ε
  · exact (prob_le_one₃ _).trans (by linarith [abs_nonneg θ])
  have ne : θ ≠ 0 := by rintro rfl; norm_num at span
  have := NeZero.pos N
  obtain ⟨s, l, mem⟩ := exists_ball (a + θ * (N / 2)) (by positivity : 0 ≤ |θ| * N)
  refine le_trans (prob_mono₇ ?_) ((prob_exists_le₃ fun (m : s) (j : ZMod N) => |θ * j.val - (m.1 - a)| ≤ ε).trans ?_)
  · rintro j ⟨m, e⟩
    refine ⟨⟨m, mem m ?_⟩, by convert e using 2; ring⟩
    have : |(j.val : ℝ) - N / 2| ≤ N / 2 := abs_le.2 ⟨by linarith [j.val.cast_nonneg (α := ℝ)], by linarith [(Nat.cast_le (α := ℝ)).2 j.val_le]⟩
    grw [abs_sub_le _ (a + θ * j.val), abs_sub_comm, e, add_sub_add_left_eq_sub, ← mul_sub, abs_mul, this]; linarith
  · grw [Finset.sum_le_card_nsmul _ _ _ fun m _ => prob_abs_mul_sub_le ne h _, Finset.card_univ, Fintype.card_coe, nsmul_eq_mul, l]
    grw [show 2 * (|θ| * N) + 1 ≤ 3 * (|θ| * N) by linarith]
    apply le_of_eq; field_simp; ring

theorem prob_dotProduct_le_of_progression {c : Fin D → ℝ} (s : Sized n c) (P : ℝ → Prop)
    (h : ∀ x c : ℝ, |c| ∈ Icc (2 ^ (-(n / 8 : ℝ))) (2 ^ (n / 8 : ℝ)) → pr (fun j : ZMod (4 ^ n) => P (x + c * j.val / 2 ^ n)) ≤ ε) :
    pr (fun x : Box D n => P (c ⬝ᵥ x.vec)) ≤ ε := by
  obtain ⟨i, l⟩ := s.ge
  rw [(Lens.apply i).prob_eq_expect_lens_set]
  refine Finset.expect_le Finset.univ_nonempty fun x _ => ?_
  convert h (∑ j ∈ {i}ᶜ, c j * Box.vec x j) (c i) ⟨l, s.le i⟩ with a
  rw [dotProduct, Fintype.sum_eq_sum_compl_add i]; congr 1
  · exact Finset.sum_congr rfl (by simp +contextual [Box.vec])
  · simp [Box.vec, mul_div_assoc]

theorem abs_given_sub_le_ent {k : Ω → α} {k' : Ω → β} (c : Ω → κ) (w : Ω → W) (h : ∀ x y, w x = w y → c x = c y → (k x = k y ↔ k' x = k' y)) :
    |given k w - given k' w| ≤ ent c := by
  have a : given k w ≤ given (fun x => (k' x, c x)) w := given_mono (by grind) .rfl
  have b : given k' w ≤ given (fun x => (k x, c x)) w := given_mono (by grind) .rfl
  grw [given_pair_le, given_le_ent c] at a b
  exact abs_le.2 ⟨by linarith, by linarith⟩

theorem prob_le_sqrt (E : Ω → Prop) : pr E ≤ √(pr E) := le_sqrt_of_sq_le (by nlinarith [prob_nonneg₆ E, prob_le_one₃ E])

theorem ent_carry_le {f d : Ω → ℝ} (small : ε ≤ 2) (h : ∀ x, |d x| ≤ ε) :
    ent (fun x => ⌊f x + d x⌋ - ⌊f x⌋) ≤ 6 * √(pr fun x => ∃ j : ℤ, |f x - j| ≤ ε) := by
  have z (x) (e : ¬∃ j : ℤ, |f x - j| ≤ ε) : ⌊f x + d x⌋ = ⌊f x⌋ := eq_of_forall_le_iff fun j => by
    have := not_exists.1 e j
    have := h x
    rw [Int.le_floor, Int.le_floor]; clear e h; grind
  rw [← given_const _ ()]
  refine (given_le_of_rare (N := 2 ^ 3) (fun x => ∃ j : ℤ, |f x - j| ≤ ε) (by norm_num) le_rfl (fun x y a b _ => by simp [z x a, z y b])
    fun _ => ⟨.Icc (-2) 2, by norm_cast, fun x _ => ?_⟩).trans ?_
  · have := abs_le.1 (h x)
    have a : ⌊f x + d x⌋ ≤ ⌊f x + 2⌋ := Int.floor_mono (by linarith)
    have b : ⌊f x - 2⌋ ≤ ⌊f x + d x⌋ := Int.floor_mono (by linarith)
    simp at a b ⊢; omega
  · rw [logb_pow, logb_self_eq_one one_lt_two]; push_cast; linarith [prob_le_sqrt fun x => ∃ j : ℤ, |f x - j| ≤ ε]

theorem val_add_eq {j : ZMod N} {r : ℤ} (l : |(r : ℝ)| / N ≤ ε) (h : ¬∃ m : ℤ, |(N : ℝ)⁻¹ * j.val - m| ≤ ε) : ((j + r).val : ℝ) = j.val + r := by
  have p := NeZero.pos N
  have far (m : ℤ) : |r| < |j.val - m * N| := lt_of_not_ge fun e => h ⟨m, by
    have : |(j.val : ℝ) - m * N| ≤ |(r : ℝ)| := by exact_mod_cast e
    grw [← l, ← this, show (N : ℝ)⁻¹ * j.val - m = (j.val - m * N) / N by field_simp, abs_div, Nat.abs_cast]⟩
  have a := far 0
  have b := far 1
  have c := j.val_lt
  have := ZMod.val_intCast (n := N) (j.val + r)
  rw [Int.emod_eq_of_lt (by clear * - a; grind) (by clear * - b c; grind), Int.cast_add, Int.cast_natCast, ZMod.natCast_zmod_val] at this
  exact_mod_cast this

theorem abs_dot_le {c v : Fin D → ℝ} {a b : ℝ} (h : ∀ i, |c i| ≤ a) (h' : ∀ i, |v i| ≤ b) : |c ⬝ᵥ v| ≤ D * (a * b) := by
  grw [dotProduct, Finset.abs_sum_le_sum_abs, Finset.sum_le_card_nsmul _ _ (a * b) fun i _ => ?_]
  · simp
  · rw [abs_mul]; exact mul_le_mul (h i) (h' i) (abs_nonneg _) ((abs_nonneg _).trans (h i))

end FiniteCoverTheory.Isolation.Basics
