import Gln.GaussianModel.FiniteCovers.IsolatedValues.DitheredDigits.Digits
import Gln.GaussianModel.FiniteCovers.IsolatedValues.DitheredDigits.AdaptedCharts

noncomputable section
namespace FiniteCoverTheory.Isolation.Dither
open Entropy Set Blocks

variable {n D r : ℕ} {B : Blocks n} {x y : B.State D}

namespace Blocks
variable (B D)

abbrev Index := Fin B.R × Fin D ⊕ Fin B.R × Fin D

def size : B.Index D → ℕ := Sum.elim (fun _ => 4 ^ n) fun a => 2 ^ B.len a.1

def stage : B.Index D → ℕ := Sum.elim (fun a => 2 * a.1 + 1) fun a => 2 * a.1

def member (l : B.Index D) (x : B.State D) : ℤ := l.elim (fun a => off a.1 x a.2) fun a => dig a.1 x a.2

theorem isChart : IsChart (B.size D) (B.member D) where
  mem
    | .inl a, x => by simpa [size, member] using off_mem a.1 x a.2
    | .inr a, x => by simpa [size, member, dig] using B.digit_mem a.1 (coord x a.2 + off a.1 x a.2)
  inj {x y} h := Prod.ext (funext fun j => coord_eq.1 <| eq_of_modEq (N := B.N B.R) 0
      (B.decode fun r l => ⟨off r x j, (h (.inr (⟨r, l⟩, j))).trans (congrArg (fun o => B.digit r (coord y j + o)) (h (.inl (⟨r, l⟩, j))).symm)⟩)
      (by simpa using coord_mem x j) (by simpa using coord_mem y j)) (funext fun a => off_eq.1 (h (.inl a)))
  card := by
    have : ∏ r : Fin B.R, 2 ^ B.len r = 4 ^ n := by
      rw [Finset.prod_pow_eq_pow_sum, ← Finset.sum_range, Finset.range_eq_Ico, B.sum_len (Nat.zero_le _), B.top, B.zero, Nat.sub_zero, pow_mul]; rfl
    simp [size, Fintype.prod_prod_type, Finset.prod_pow, this, mul_comm]

variable {D} in
def hidden (r₁ r₂ : ℕ) (i : Fin D) : Finset (B.Index D) :=
  (Finset.univ.filter fun r : Fin B.R => r.1 ∈ Finset.Ico r₁ r₂).image fun r => .inr (r, i)

variable {B D}

@[simp] theorem inl_notMem {r₁ r₂ : ℕ} {i : Fin D} (a) : .inl a ∉ B.hidden r₁ r₂ i := by simp [hidden]

@[simp] theorem inr_mem {r₁ r₂ : ℕ} {i : Fin D} (a) : .inr a ∈ B.hidden r₁ r₂ i ↔ (r₁ ≤ a.1 ∧ a.1 < r₂) ∧ i = a.2 := by simp [hidden, Prod.ext_iff]

theorem sum_hidden {r₁ r₂ : ℕ} (h : r₁ ≤ r₂) (l : r₂ ≤ B.R) (i : Fin D) : ∑ l ∈ B.hidden r₁ r₂ i, Real.logb 2 (B.size D l) = (B.e r₂ - B.e r₁ : ℕ) := by
  rw [← B.sum_len h, hidden, Finset.sum_image (by intro _ _ _ _; simp), Nat.cast_sum]
  exact Finset.sum_bij (fun r _ => r.1) (by simp) (fun _ _ _ _ => Fin.ext)
    (fun r m => ⟨⟨r, (Finset.mem_Ico.1 m).2.trans_le l⟩, by simpa using m, rfl⟩) (by simp [size, Real.logb_pow])

def guess (r : ℕ) (x : B.State D) : B.State D := Classical.epsilon (Agree r x)

theorem agree_guess (r) (x : B.State D) : Agree r x (guess r x) := Classical.epsilon_spec ⟨x, fun _ _ _ => ⟨rfl, rfl⟩⟩

theorem Agree.guess (h : Agree r x y) : guess r x = guess r y :=
  congrArg Classical.epsilon <| funext fun _ => propext <| forall₃_congr fun s m j => by rw [(h s m j).1, (h s m j).2]

end Blocks

variable (D) in
structure Slide (B : Blocks n) where
  (r₁ r₂ : ℕ)
  i : Fin D
  d : ℤ → Fin D → ℤ

namespace Slide
variable (σ : Slide D B)

def ζ (r : ℕ) (x : B.State D) : ℤ := rem σ.r₂ (guess r x) σ.i - rem r (guess r x) σ.i

def push (x : B.State D) : Fin D → ℤ := σ.d (σ.ζ σ.r₁ x)

def turn (r : ℕ) (x : B.State D) : Fin D → ℤ := if r < σ.r₂ then σ.d (σ.ζ (max (r + 1) σ.r₁) x) else 0

def member (l : B.Index D) (x : B.State D) : ℤ := l.elim (fun a => (off a.1 x a.2 + σ.turn a.1 x a.2) % 4 ^ n) fun a => dig a.1 x a.2

def var := part σ.member (B.hidden σ.r₁ σ.r₂ σ.i : Set _)ᶜ

theorem adapted : Adapted (B.size D) (B.stage D) (B.member D) σ.member where
  mem
    | .inl a, x => by simpa [size, member] using ⟨Int.emod_nonneg _ (by positivity), Int.emod_lt_of_pos _ (by positivity)⟩
    | .inr a, x => (B.isChart D).mem (.inr a) x
  iff {l x y} h := by
    obtain a | a := l
    · have : Agree (max (a.1 + 1) σ.r₁) x y := fun s m j =>
        ⟨h (.inl (⟨s, m.2⟩, j)) (by have := m.1; simp only [stage, Sum.elim_inl]; omega),
          h (.inr (⟨s, m.2⟩, j)) (by have := m.1; simp only [stage, Sum.elim_inl, Sum.elim_inr]; omega)⟩
      simp only [member, Blocks.member, Sum.elim_inl, turn, ζ, this.guess, Int.emod_add_cancel_right,
        Int.emod_eq_of_lt (off_mem _ _ _).1 (off_mem _ _ _).2]
    · rfl

theorem eq_of_member (e : x.1 = y.1) (h : ∀ a, σ.member (.inl a) x = σ.member (.inl a) y) : x = y := by
  refine (B.isChart D).inj ?_
  by_contra! ne
  obtain ⟨l, ne, top⟩ := exists_max_image {l | B.member D l x ≠ B.member D l y} (B.stage D) (toFinite _) ne
  have above (l') (s : B.stage D l < B.stage D l') : B.member D l' x = B.member D l' y := by_contra fun e => (top l' e).not_gt s
  obtain a | a := l
  · exact ne ((σ.adapted.iff above).1 (h a))
  · have : off a.1 x a.2 = off a.1 y a.2 := above (.inl a) (by simp [stage])
    exact ne (by simp only [Blocks.member, Sum.elim_inr, dig, coord, e, this])

structure Accurate (ε : ℝ) : Prop where
  lt : σ.r₁ < σ.r₂
  top : σ.r₂ ≤ B.R
  long : ∀ r ∈ Ico σ.r₁ σ.r₂, (2 ^ B.len r)⁻¹ ≤ ε
  along : ∀ a ∈ Icc 0 (B.N σ.r₂), |((a - σ.d a σ.i : ℤ) : ℝ)| ≤ ε * B.N σ.r₁
  small : ∀ j ≠ σ.i, ∀ a ∈ Icc 0 (B.N σ.r₂), |(σ.d a j : ℝ)| ≤ ε * B.N σ.r₂
  slow : ∀ j ≠ σ.i, ∀ r ∈ Ico σ.r₁ σ.r₂, ∀ a ∈ Icc 0 (B.N σ.r₂), ∀ b ∈ Icc 0 (B.N σ.r₂), |a - b| ≤ B.N (r + 1) →
    |((σ.d a j - σ.d b j : ℤ) : ℝ)| ≤ ε * B.N r

def new (r : ℕ) (x : B.State D) (j : Fin D) : ℤ := B.digit r (coord x j - σ.push x j + (off r x j + σ.turn r x j))

namespace Accurate
variable {σ} {ε : ℝ} (h : σ.Accurate ε)
include h

theorem nonneg : 0 ≤ ε := le_trans (by positivity) (h.long _ ⟨le_rfl, h.lt⟩)

theorem ζ_eq (l : r ≤ σ.r₂) (u : ¬(r < σ.r₂ ∧ Cut r x)) : σ.ζ r x = rem σ.r₂ x σ.i - rem r x σ.i ∧ σ.ζ r x ∈ Icc 0 (B.N σ.r₂) := by
  obtain rfl | l := l.eq_or_lt
  · simp [ζ, (B.N_pos _).le]
  have u := not_and.1 u l
  have a := (agree_guess r x).corner u ⟨le_rfl, l.le.trans h.top⟩ σ.i
  have b := (agree_guess r x).corner u ⟨l.le, h.top⟩ σ.i
  have c := mem_of_not_close (fun c => u ⟨_, Finset.mem_Ioc.2 ⟨l, h.top⟩, c⟩) σ.i (d := -rem r x σ.i)
    (by norm_cast; rw [abs_neg, abs_of_nonneg (rem_mem ..).1]; exact (rem_mem ..).2.le)
  simp only [ζ, mem_Ico, mem_Icc] at c ⊢; omega

theorem pr_cut_le₂ (l : σ.r₁ ≤ r) : pr (fun x : B.State D => r < σ.r₂ ∧ Cut r x) ≤ 4 * D * ε := by
  by_cases m : r < σ.r₂
  · exact (prob_mono₇ fun _ => And.right).trans ((prob_cut_le r).trans (by rw [div_eq_mul_inv]; gcongr; exact h.long r ⟨l, m⟩))
  · have := h.nonneg; simp only [m, pr, false_and, ite_false, Finset.expect_const_zero]; positivity

theorem prob_close_mul_le (l : r ≤ σ.r₂) : pr (Close r (ε * B.N r) : B.State D → Prop) ≤ 2 * D * ε :=
  (prob_close_le (l.trans h.top) (mul_nonneg h.nonneg (B.cast_N_pos r).le)).trans (by rw [mul_div_cancel_right₀ _ (B.cast_N_pos r).ne'])

theorem given_new (m : r ∈ Ico σ.r₁ σ.r₂) {j} (ne : j ≠ σ.i) : given (σ.new r · j) σ.var ≤ 3 * √(10 * D * ε) + 10 * D * ε * B.len r := by
  let E (x : B.State D) := ((σ.r₁ < σ.r₂ ∧ Cut σ.r₁ x) ∨ r + 1 < σ.r₂ ∧ Cut (r + 1) x) ∨ Close r (ε * B.N r) x
  have same (x) (g : ¬E x) : σ.new r x j = dig r x j := by
    simp only [E, not_or] at g
    have a := h.ζ_eq h.lt.le g.1.1
    have b := h.ζ_eq m.2 g.1.2
    have := (move (mem_of_not_close g.2 j (h.slow j ne r m _ b.2 _ a.2 (by
      have p := rem_mem σ.r₁ x σ.i; have q := rem_mem (r + 1) x σ.i; have := B.N_le (show σ.r₁ ≤ r + 1 by have := m.1; omega)
      rw [a.1, b.1, abs_le]; simp only [mem_Ico, Nat.succ_eq_add_one] at p q ⊢; omega)))).1
    rw [new, dig, digit, digit, ← this, turn, ite_eq_left m.2, max_eq_left (by have := m.1; omega), push]; congr 2; ring
  refine (given_le_of_rare E (ε := 10 * D * ε) (N := 2 ^ B.len r) (one_le_pow₀ one_le_two) ?_ (fun x y a b e => ?_)
    fun _ => ⟨.Ico 0 (2 ^ B.len r), ?_, fun y _ => Finset.mem_Ico.2 (B.digit_mem ..)⟩).trans (by simp [Real.logb_pow])
  · refine (prob_or_le₃ _ _).trans ((add_le_add (prob_or_le₃ _ _) (h.prob_close_mul_le m.2.le)).trans ?_)
    linarith [h.pr_cut_le₂ le_rfl, h.pr_cut_le₂ (r := r + 1) (by have := m.1; omega)]
  · exact (same x a).trans ((part_eq.1 e (.inr (⟨r, m.2.trans_le h.top⟩, j)) (by simp [ne.symm])).trans (same y b).symm)
  · rw [Int.card_Ico, sub_zero, ← Int.cast_natCast, Int.toNat_of_nonneg (by positivity)]; simp

theorem exists_decode : ∃ (α : Type) (err : B.State D → α) (Bad : B.State D → Prop),
    given err σ.var ≤ (B.e σ.r₂ - B.e σ.r₁ : ℕ) * (D * (3 * √(10 * D * ε) + 10 * D * ε)) ∧ pr Bad ≤ 8 * D * ε + 4 * D / 2 ^ B.len σ.r₂ ∧
      ∀ x y, ¬Bad x → ¬Bad y → σ.var x = σ.var y → err x = err y → ∀ j, (x.1 j).val + σ.push x j = (y.1 j).val + σ.push y j := by
  have := h.nonneg
  refine ⟨Finset.Ico σ.r₁ σ.r₂ × {j // j ≠ σ.i} → ℤ, fun x a => σ.new a.1 x a.2,
    fun x => ((σ.r₁ < σ.r₂ ∧ Cut σ.r₁ x) ∨ Cut σ.r₂ x) ∨ Close σ.r₁ (ε * B.N σ.r₁) x ∨ Close σ.r₂ (ε * B.N σ.r₂) x, ?_, ?_, fun x y gx gy e e' j => ?_⟩
  · refine (given_pi_le _ _).trans ?_
    rw [Fintype.sum_prod_type, ← B.sum_len h.lt.le, Nat.cast_sum, Finset.sum_mul, ← Finset.sum_coe_sort (Finset.Ico ..)]
    refine Finset.sum_le_sum fun r _ => (Finset.sum_le_card_nsmul _ _ _ fun j _ => h.given_new (Finset.mem_Ico.1 r.2) j.2).trans ?_
    have l : (1 : ℝ) ≤ B.len r := by exact_mod_cast B.len_pos r
    rw [nsmul_eq_mul, mul_left_comm]
    refine mul_le_mul (by norm_cast; simp) ?_ (by positivity) (by positivity)
    nlinarith [Real.sqrt_nonneg (10 * D * ε)]
  · refine (prob_or_le₃ _ _).trans ((add_le_add (prob_or_le₃ _ _) (prob_or_le₃ _ _)).trans ?_)
    linarith [h.pr_cut_le₂ le_rfl, prob_cut_le (B := B) (D := D) σ.r₂, h.prob_close_mul_le le_rfl, h.prob_close_mul_le h.lt.le]
  simp only [not_or] at gx gy
  have offs (r) (l : r < B.R) (j) : off r x j + σ.turn r x j ≡ off r y j + σ.turn r y j [ZMOD 4 ^ n] := part_eq.1 e (.inl (⟨r, l⟩, j)) (by simp)
  have digs (r) (l : r < B.R) (m : ¬(σ.r₁ ≤ r ∧ r < σ.r₂)) (j) : dig r x j = dig r y j := part_eq.1 e (.inr (⟨r, l⟩, j)) fun k => m ((inr_mem _).1 k).1
  have face := Agree.corner (x := x) (y := y) (fun r m j => ⟨eq_of_modEq 0 (by simpa [turn, m.1.not_gt] using offs r m.2 j)
    (by simpa using off_mem r x j) (by simpa using off_mem r y j), digs r m.2 (fun k => m.1.not_gt k.2) j⟩) gx.1.2 ⟨le_rfl, h.top⟩ j
  let s := if j = σ.i then σ.r₁ else σ.r₂
  have inside (x : B.State D) (a : ¬(σ.r₁ < σ.r₂ ∧ Cut σ.r₁ x)) (b : ¬Close σ.r₁ (ε * B.N σ.r₁) x ∧ ¬Close σ.r₂ (ε * B.N σ.r₂) x) :
      coord x j - σ.push x j + -(coord x j - rem σ.r₂ x j) ∈ Ico 0 (B.N s) := by
    have z := h.ζ_eq h.lt.le a
    simp only [s]; split_ifs with k
    · convert mem_of_not_close b.1 σ.i (h.along _ z.2) using 1; rw [k, push]; linarith [z.1]
    · convert mem_of_not_close b.2 j (d := -σ.push x j) (by simpa [push] using h.small j k _ z.2) using 1; ring
  have : coord x j - σ.push x j = coord y j - σ.push y j := by
    refine eq_of_modEq _ (B.decode fun r l => ⟨off r x j + σ.turn r x j, ?_⟩) (inside x gx.1.1 gx.2) (face ▸ inside y gy.1.1 gy.2)
    have l₂ : r < σ.r₂ := by have := h.lt; simp only [s] at l; split_ifs at l <;> omega
    have l₃ := l₂.trans_le h.top
    refine Eq.trans (b := σ.new r y j) ?_ (B.digit_congr (.add_left _ (.of_dvd (B.N_top ▸ B.N_dvd l₃) (offs r l₃ j).symm)))
    obtain k | k := lt_or_ge r σ.r₁
    · simpa [new, turn, l₂, max_eq_right (Nat.add_one_le_of_lt k), push, dig] using digs r l₃ (by omega) j
    · exact congrFun e' (⟨r, Finset.mem_Ico.2 ⟨k, l₂⟩⟩, ⟨j, fun a => by simp only [s, a, ite_true] at l; omega⟩)
  simp only [coord] at this; omega

end Accurate
end Slide
end FiniteCoverTheory.Isolation.Dither
