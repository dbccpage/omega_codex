import Gln.GaussianModel.FiniteCovers.IsolatedValues.CrossingWords
import Gln.GaussianModel.FiniteCovers.IsolatedValues.Poles.Integrality.Lemmas.ReadingWords
import Gln.GaussianModel.FiniteCovers.GenericPrime.Probability.Coupling

noncomputable section
namespace FiniteCoverTheory.Generic.WordFamilyBounds
open Entropy Isolation Isolation.Basics Real Set Matrix
open scoped BigOperators
variable {Ω Ω' W : Type*} [Fintype Ω] [Fintype Ω'] {X Y : Ω → ℝ} {δ ε : ℝ} {D n : ℕ} {c c' : Fin D → ℝ}

def Slight (δ : ℝ) (X : Ω → ℝ) : Prop := 𝔼 x, |X x - round (X x)| ≤ δ

namespace Slight

theorem of_int (m : Ω → ℤ) {f : Ω → ℝ} (h : ∀ x, |X x - m x| ≤ f x) (l : 𝔼 x, f x ≤ δ) : Slight δ X :=
  (Finset.expect_le_expect fun x _ => (round_le _ (m x)).trans (h x)).trans l

theorem nonneg (h : Slight δ X) : 0 ≤ δ := le_trans (Finset.expect_nonneg fun _ _ => abs_nonneg _) h

theorem mono (h : Slight δ X) (l : δ ≤ ε) (e : ∀ x, X x = Y x) : Slight ε Y := funext e ▸ le_trans h l

theorem add (h : Slight δ X) (k : Slight ε Y) : Slight (δ + ε) fun x => X x + Y x :=
  of_int (fun x => round (X x) + round (Y x)) (fun x => by rw [Int.cast_add, add_sub_add_comm]; exact abs_add_le ..)
    ((Finset.expect_add_distrib ..).trans_le (add_le_add h k))

theorem neg (h : Slight δ X) : Slight δ fun x => -X x :=
  of_int (fun x => -round (X x)) (fun x => by rw [Int.cast_neg, neg_sub_neg, abs_sub_comm]) h

theorem mul (h : Slight δ X) (m : ℕ) : Slight (m * δ) fun x => m * X x :=
  of_int (fun x => m * round (X x)) (f := fun x => m * |X x - round (X x)|) (fun x => by simp [← mul_sub])
    (by rw [← Finset.mul_expect]; exact mul_le_mul_of_nonneg_left h m.cast_nonneg)

theorem comp (h : Slight δ X) {f : Ω' → Ω} (u : Uniform f) : Slight δ fun x => X (f x) := (u _).trans_le h

variable [Nonempty Ω]

theorem of_near (h : ∀ x, NearInt δ (X x)) : Slight δ X := by
  choose m h using h
  exact of_int m h (by simp)

theorem of_rare {E : Ω → Prop} (rare : pr E ≤ ε) (p : 0 ≤ δ) (h : ∀ x, ¬E x → NearInt δ (X x)) : Slight (δ + ε) X := by
  classical
  refine of_int (fun x => round (X x)) (f := fun x => δ + if E x then 1 else 0) (fun x => ?_) ?_
  · split_ifs with e
    · linarith [abs_sub_round (X x)]
    · obtain ⟨m, l⟩ := h x e; linarith [round_le (X x) m]
  · grw [Finset.expect_add_distrib, ← prob_eq_expect₂, rare, Fintype.expect_const]

end Slight

def digit (B : ℕ) (x : ℝ) : ZMod B := ⌊B * x⌋

theorem near_digit (B : ℕ) [NeZero B] (x : ℝ) : NearInt (B : ℝ)⁻¹ (x - (digit B x).val / B) := by
  have b : (0 : ℝ) < B := mod_cast NeZero.pos B
  have e : ((digit B x).val : ℝ) + B * (⌊B * x⌋ / B : ℤ) = ⌊B * x⌋ := by
    exact_mod_cast (by rw [digit, ZMod.val_intCast, Int.emod_add_mul_ediv] : ((digit B x).val : ℤ) + B * (⌊B * x⌋ / B) = ⌊B * x⌋)
  refine ⟨⌊B * x⌋ / B, ?_⟩
  rw [show x - (digit B x).val / B - (⌊B * x⌋ / B : ℤ) = Int.fract (B * x) / B by rw [Int.fract, ← e]; field_simp; ring]
  grw [abs_of_nonneg (by positivity), (Int.fract_lt_one _).le, one_div]

theorem Slight.given_le {w : Ω → W} (e : W → ℝ) (h : Slight δ fun x => X x - e (w x)) (B : ℕ) :
    given (fun x => digit B (X x)) w ≤ 8 * (B * δ + 1) := by
  let c (x) : ℤ := ⌊B * X x⌋ - B * round (X x - e (w x)) - ⌊B * e (w x)⌋
  have p := h.nonneg
  have l (x) : |(c x : ℝ)| ≤ B * |X x - e (w x) - round (X x - e (w x))| + 1 := by
    rw [← Nat.abs_cast B, ← abs_mul, ← sub_le_iff_le_add']
    refine (abs_sub_abs_le_abs_sub ..).trans (abs_le.2 ?_)
    simp only [c]; push_cast
    constructor <;> linarith [Int.floor_le (B * X x), Int.floor_le (B * e (w x)), Int.lt_floor_add_one (B * X x), Int.lt_floor_add_one (B * e (w x))]
  have m : 𝔼 x, |(c x : ℝ)| ≤ B * δ + 1 := by
    grw [Finset.expect_le_expect fun x _ => l x, Finset.expect_add_distrib, ← Finset.mul_expect, show 𝔼 x, _ ≤ δ from h]
    cases isEmpty_or_nonempty Ω <;> simp
  grw [given_le_of_carry c fun x y a b => ?_, ent_le_rpow, m, rpow_le_self_of_one_le (le_add_of_nonneg_left (by positivity)) (by norm_num)]
  simpa [c, a, digit] using congrArg (Int.cast : ℤ → ZMod B) b

theorem Slight.given_digit [Nonempty Ω] {d : ℕ} (h : Slight δ fun x => X x - d * Y x) (B B' : ℕ) [NeZero B'] :
    given (fun x => digit B (X x)) (fun x => digit B' (Y x)) ≤ 8 * (B * (δ + d / B') + 1) :=
  Slight.given_le (fun y : ZMod B' => d * (y.val / B')) ((h.add ((of_near fun x => near_digit B' (Y x)).mul d)).mono le_rfl fun _ => by ring) B

theorem given_digit_mul (B : ℕ) {m : ℕ} (p : 0 < m) (X : Ω → ℝ) : given (fun x => digit B (m * X x)) (fun x => digit B (X x)) ≤ logb 2 m := by
  have : NeZero m := ⟨p.ne'⟩
  refine (given_le_of_carry (fun x => digit m (B * X x)) fun x y a b => ?_).trans (by simpa using ent_le_card fun x => digit m (B * X x))
  have e (x : ℝ) : digit B (m * x) = ((⌊m * (B * x)⌋ % m : ℤ) : ZMod B) + m * digit B x := by
    rw [digit, digit, mul_left_comm, ← Int.natCast_mul_floor_div_cancel p.ne' (B * x)]
    exact_mod_cast congrArg (Int.cast : ℤ → ZMod B) (Int.emod_add_mul_ediv ⌊m * (B * x)⌋ m).symm
  rw [e, e, a, (ZMod.intCast_eq_intCast_iff' ..).1 b]

theorem sized_of_norm (h : ‖c‖ ∈ Icc (2 ^ (-(n / 8 : ℝ))) (2 ^ (n / 8 : ℝ))) : Sized n c :=
  ⟨fun i => (norm_le_pi_norm c i).trans h.2, by by_contra! k; exact h.1.not_gt ((pi_norm_lt_iff (by positivity)).2 k)⟩

theorem prob_digit_le (s : Sized n c) {B m : ℕ} [NeZero B] (p : 0 < m) (l : B * m ≤ (2 : ℝ) ^ (n / 4 : ℝ)) (y : ZMod B) :
    pr (fun x : Box D n => digit B (m * (c ⬝ᵥ x.vec)) = y) ≤ exp (4 * 2 ^ (-(n / 2 : ℝ))) / B := by
  have b : (0 : ℝ) < B := mod_cast NeZero.pos B
  refine prob_dotProduct_le_of_progression s (fun x => digit B (m * x) = y) fun x c h => ?_
  have := ReadingData.full_word (B := B) ⟨le_mul_of_one_le_right b.le (Nat.one_le_cast.2 p), l⟩ le_rfl x c h fun _ => y
  rw [ReadingData.cap_word, exp_sub, exp_log b] at this
  rw [pr_zmod_val fun j => digit B (m * (x + c * j / 2 ^ n)) = y, div_le_iff₀' (by positivity)]
  push_cast
  convert this with j
  rw [digit, ← mul_assoc]
  exact ⟨fun h => funext fun _ => h, fun h => congrFun h ()⟩

theorem ent_digit (s : Sized n c) (big : 6 ≤ n) {B m : ℕ} [NeZero B] (p : 0 < m) (l : B * m ≤ (2 : ℝ) ^ (n / 4 : ℝ)) :
    ent (fun x : Box D n => digit B (m * (c ⬝ᵥ x.vec))) ∈ Icc (logb 2 B - 1) (logb 2 B) := by
  have b : (0 : ℝ) < B := mod_cast NeZero.pos B
  refine ⟨le_trans (by simp [logb_div, b.ne']) (logb_le_ent (half_pos b) fun y => ?_), (ent_le_card _).trans (by simp)⟩
  have : (2 : ℝ) ^ (-(n / 2 : ℝ)) ≤ 2 ^ (-3 : ℝ) := rpow_le_rpow_of_exponent_le one_le_two (by linarith [show (6 : ℝ) ≤ n from mod_cast big])
  grw [prob_digit_le s p l, inv_div, this, (le_log_iff_exp_le two_pos).1]
  grw [← log_two_gt_d9]; norm_num

theorem exists_gate_linearForm_slight (s : Sized n c) (s' : Sized n c') (big : 8 ≤ n) :
    ∃ γ : Equiv.Perm (Box D n), Slight (10 * 2 ^ (-(n / 8 : ℝ))) fun x => c ⬝ᵥ (γ x).vec - c' ⬝ᵥ x.vec := by
  obtain ⟨q, one, pow⟩ := exists_root n
  have two : 2 ≤ q := pow.1 ▸ self_le_rpow_of_one_le one_le_two (by linarith [show (8 : ℝ) ≤ n from mod_cast big])
  obtain ⟨B, lo, hi⟩ : ∃ B : ℕ, q ≤ B ∧ B ≤ q ^ 2 := ⟨⌈q⌉₊, Nat.le_ceil _, by nlinarith [Nat.ceil_lt_add_one (zero_le_one.trans one)]⟩
  have b : (0 : ℝ) < B := by linarith
  have : NeZero B := ⟨mod_cast b.ne'⟩
  have P {c : Fin D → ℝ} (s : Sized n c) := prob_digit_le s (B := B) one_pos (by simpa [pow])
  simp only [Nat.cast_one, one_mul, rpow_neg zero_le_two, pow] at P ⊢
  obtain ⟨γ, h⟩ := exists_coupling (fun x : Box D n => digit B (c ⬝ᵥ x.vec)) fun x => digit B (c' ⬝ᵥ x.vec)
  have S := sum_prob (E := fun _ => True) (k := fun x : Box D n => digit B (c ⬝ᵥ x.vec)) (s := .univ) (by simp)
  simp only [and_true, prob_true₂] at S
  replace h := h.trans (Finset.sum_le_sum fun y _ => max_le (sub_le_sub_right (P s' y) _) (sub_nonneg.2 (P s y)))
  rw [Finset.sum_sub_distrib, S, Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul, mul_div_cancel₀ _ b.ne'] at h
  refine ⟨γ, (Slight.of_rare (δ := 2 * q⁻¹) h (by positivity) fun x e => ?_).mono ?_ fun _ => rfl⟩
  · refine Chars.near_mono (Chars.near_add (near_digit B (c ⬝ᵥ (γ x).vec)) (Chars.near_mul (near_digit B (c' ⬝ᵥ x.vec)) (-1))) ?_ ?_
    · norm_num; linarith [inv_anti₀ (by positivity) lo]
    · rw [not_not.1 e]; push_cast; ring
  · have a : |4 * (q ^ 4)⁻¹| ≤ 1 := by grw [abs_of_pos (by positivity), ← two]; norm_num
    grw [le_abs_self (_ - 1), abs_exp_sub_one_le a, abs_of_pos (by positivity), ← le_self_pow₀ one (n := 4) (by simp)]; linarith

end FiniteCoverTheory.Generic.WordFamilyBounds
