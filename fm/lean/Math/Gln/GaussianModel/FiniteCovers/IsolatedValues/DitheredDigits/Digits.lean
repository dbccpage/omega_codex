import Gln.GaussianModel.FiniteCovers.IsolatedValues.MarkVariables
import Gln.GaussianModel.FiniteCovers.Entropy.Shannon

noncomputable section
namespace FiniteCoverTheory.Isolation.Dither
open Entropy Set

structure Blocks (n : ℕ) where
  R : ℕ
  e : ℕ → ℕ
  zero : e 0 = 0
  mono : StrictMono e
  top : e R = 2 * n

namespace Blocks
variable {n D : ℕ} (B : Blocks n) {r s : ℕ}

def N (r : ℕ) : ℤ := 2 ^ B.e r

def len (r : ℕ) : ℕ := B.e (r + 1) - B.e r

theorem N_pos (r) : 0 < B.N r := by unfold N; positivity

theorem cast_N_pos (r) : (0 : ℝ) < B.N r := Int.cast_pos.2 (B.N_pos r)

theorem N_dvd (h : r ≤ s) : B.N r ∣ B.N s := pow_dvd_pow _ (B.mono.monotone h)

theorem N_le (h : r ≤ s) : B.N r ≤ B.N s := Int.le_of_dvd (B.N_pos s) (B.N_dvd h)

theorem N_succ (r) : B.N (r + 1) = 2 ^ B.len r * B.N r := by rw [N, N, len, ← pow_add, Nat.sub_add_cancel (B.mono r.lt_succ_self).le]

theorem len_pos (r) : 0 < B.len r := Nat.sub_pos_of_lt (B.mono r.lt_succ_self)

theorem N_top : B.N B.R = 4 ^ n := by rw [N, B.top, pow_mul]; rfl

theorem sum_len (h : r ≤ s) : ∑ t ∈ Finset.Ico r s, B.len t = B.e s - B.e r := by
  induction s, h using Nat.le_induction with
  | base => simp
  | succ s h ih => rw [Finset.sum_Ico_succ_top h, ih, len]; have := B.mono.monotone h; have := B.mono (lt_add_one s); omega

def digit (r : ℕ) (a : ℤ) : ℤ := a / B.N r % 2 ^ B.len r

theorem digit_mem (r a) : B.digit r a ∈ Ico 0 (2 ^ B.len r) := ⟨Int.emod_nonneg _ (by positivity), Int.emod_lt_of_pos _ (by positivity)⟩

theorem digit_congr {a b : ℤ} (h : a ≡ b [ZMOD B.N (r + 1)]) : B.digit r a = B.digit r b := by
  obtain ⟨c, rfl⟩ := Int.modEq_iff_add_fac.1 h
  rw [digit, digit, N_succ, mul_right_comm, Int.add_mul_ediv_right _ _ (B.N_pos r).ne', Int.add_mul_emod_self_left]

theorem decode {a b : ℤ} (h : ∀ r < s, ∃ o, B.digit r (a + o) = B.digit r (b + o)) : a ≡ b [ZMOD B.N s] := by
  induction s with
  | zero => simp [N, B.zero, Int.modEq_one]
  | succ s ih =>
    obtain ⟨c, rfl⟩ := Int.modEq_iff_add_fac.1 (ih fun r l => h r (by omega))
    obtain ⟨o, e⟩ := h s (by omega)
    rw [digit, digit, add_right_comm, Int.add_mul_ediv_left _ _ (B.N_pos s).ne'] at e
    rw [Int.modEq_iff_dvd, add_sub_cancel_left, N_succ, mul_comm]
    exact mul_dvd_mul_left _ (by simpa using Int.ModEq.dvd e)

abbrev State (D : ℕ) := Box D n × (Fin B.R × Fin D → ZMod (4 ^ n))

variable {B} (x y : B.State D) (r) (j : Fin D)

def coord : ℤ := 4 ^ n - 1 - (x.1 j).val

def off : ℤ := if h : r < B.R then (x.2 (⟨r, h⟩, j)).val else 0

def dig : ℤ := B.digit r (coord x j + off r x j)

def rem : ℤ := (coord x j + off r x j) % B.N r

def Agree : Prop := ∀ s ∈ Ico r B.R, ∀ j, off s x j = off s y j ∧ dig s x j = dig s y j

def Close (Δ : ℝ) (x : B.State D) : Prop := ∃ j, ∃ d : ℤ, |(d : ℝ)| ≤ Δ ∧ rem r x j + d ∉ Ico 0 (B.N r)

def Cut : Prop := ∃ s ∈ Finset.Ioc r B.R, Close s (B.N r) x

theorem coord_mem : coord x j ∈ Ico 0 (B.N B.R) := by
  have : ((x.1 j).val : ℤ) < 4 ^ n := by exact_mod_cast (x.1 j).val_lt
  rw [N_top, coord, mem_Ico]; omega

theorem off_mem : off r x j ∈ Ico 0 (4 ^ n) := by
  unfold off; split_ifs
  · exact ⟨by positivity, by exact_mod_cast ZMod.val_lt _⟩
  · simp

theorem rem_mem : rem r x j ∈ Ico 0 (B.N r) := ⟨Int.emod_nonneg _ (B.N_pos r).ne', Int.emod_lt_of_pos _ (B.N_pos r)⟩

theorem rem_top : rem B.R x j = coord x j := by simpa [rem, off] using Int.emod_eq_of_lt (coord_mem x j).1 (coord_mem x j).2

variable {x y r j} {Δ : ℝ}

theorem off_eq {r : Fin B.R} : off r x j = off r y j ↔ x.2 (r, j) = y.2 (r, j) := by
  simp only [off, r.2, dite_true, Nat.cast_inj, (ZMod.val_injective _).eq_iff]

theorem coord_eq : coord x j = coord y j ↔ x.1 j = y.1 j := by simp only [coord, sub_right_inj, Nat.cast_inj, (ZMod.val_injective _).eq_iff]

theorem Agree.mono (h : Agree r x y) (l : r ≤ s) : Agree s x y := fun t m => h t ⟨l.trans m.1, m.2⟩

theorem Agree.off (h : Agree r x y) (l : r ≤ s) (j) : off s x j = off s y j := by
  by_cases m : s < B.R
  · exact (h s ⟨l, m⟩ j).1
  · simp [Blocks.off, m]

theorem mem_of_not_close (h : ¬Close r Δ x) (j) {d : ℤ} (l : |(d : ℝ)| ≤ Δ) : rem r x j + d ∈ Ico 0 (B.N r) := by_contra fun m => h ⟨j, d, l, m⟩

theorem _root_.FiniteCoverTheory.Isolation.Dither.eq_of_modEq {a b N : ℤ} (c : ℤ) (h : a ≡ b [ZMOD N]) (x : a + c ∈ Ico 0 N) (y : b + c ∈ Ico 0 N) : a = b := by
  have := h.add_right c
  rwa [Int.ModEq, Int.emod_eq_of_lt x.1 x.2, Int.emod_eq_of_lt y.1 y.2, add_left_inj] at this

theorem move {d : ℤ} (h : rem r x j + d ∈ Ico 0 (B.N r)) :
    (coord x j + d + off r x j) / B.N r = (coord x j + off r x j) / B.N r ∧ (coord x j + d + off r x j) % B.N r = rem r x j + d :=
  (Int.ediv_emod_unique (B.N_pos r)).2 ⟨by have := Int.emod_add_mul_ediv (coord x j + off r x j) (B.N r); rw [rem]; linarith, h⟩

theorem Agree.corner (h : Agree r x y) (u : ¬Cut r x) (m : s ∈ Icc r B.R) (j) : coord y j - rem s y j = coord x j - rem s x j := by
  set d := rem r y j - rem r x j
  have stay (s) (m : s ∈ Icc r B.R) : rem s x j + d ∈ Ico 0 (B.N s) := by
    obtain rfl | l := m.1.eq_or_lt
    · simpa [d] using rem_mem r y j
    · refine mem_of_not_close (fun c => u ⟨s, Finset.mem_Ioc.2 ⟨l, m.2⟩, c⟩) j ?_
      have a := rem_mem r x j; have b := rem_mem r y j
      norm_cast; rw [abs_le]; rw [mem_Ico] at a b; omega
  have e : coord x j + d = coord y j := by
    refine eq_of_modEq (N := B.N B.R) 0 (B.decode fun t l => ⟨Blocks.off t x j, ?_⟩) ?_ (by simpa using coord_mem y j)
    · obtain a | a := le_or_gt r t
      · rw [digit, (move (stay t ⟨a, l.le⟩)).1]; exact (h t ⟨a, l⟩ j).2.trans (by rw [h.off a]; rfl)
      · refine B.digit_congr (.add_right _ (.of_dvd (B.N_dvd a) (.add_right_cancel' (Blocks.off r x j) ?_)))
        rw [Int.ModEq, (move (stay r ⟨le_rfl, m.1.trans m.2⟩)).2, add_sub_cancel, h.off le_rfl, rem]
    · simpa only [rem_top, add_zero] using stay B.R ⟨m.1.trans m.2, le_rfl⟩
  rw [rem, ← e, ← h.off m.1, (move (stay s m)).2]; ring

theorem _root_.FiniteCoverTheory.Isolation.Dither.pr_exists_mem_le {Ω α : Type*} [Fintype Ω] (s : Finset α) (E : α → Ω → Prop) :
    pr (fun x => ∃ a ∈ s, E a x) ≤ ∑ a ∈ s, pr (E a) := by
  rw [← Finset.sum_coe_sort]; simpa using prob_exists_le₃ fun a : s => E a

theorem prob_rem_eq_le (l : r ≤ B.R) (j : Fin D) (a : ℤ) : pr (fun x : B.State D => rem r x j = a) ≤ (B.N r : ℝ)⁻¹ := by
  classical
  have le (b) (m : b ∈ Finset.Ico 0 (B.N r)) : pr (fun x : B.State D => rem r x j = a) ≤ pr (fun x : B.State D => rem r x j = b) := by
    rw [← (uniform_equiv (Equiv.addRight ((fun _ => ((a - b : ℤ) : ZMod _), 0) : B.State D))).prob_comp_eq (rem r · j = b)]
    refine prob_mono₇ fun x e => ?_
    rw [Finset.mem_Ico] at m
    have : coord (x + (fun _ => ((a - b : ℤ) : ZMod _), 0)) j ≡ coord x j - (a - b) [ZMOD (4 ^ n : ℕ)] := by
      rw [← ZMod.intCast_eq_intCast_iff]; simp [coord]; ring
    refine (((this.of_dvd (by simpa [N_top] using B.N_dvd l)).add_right _).trans ?_).eq.trans (Int.emod_eq_of_lt m.1 m.2)
    rw [show off r (Equiv.addRight ((fun _ => ((a - b : ℤ) : ZMod _), 0) : B.State D) x) j = off r x j by simp [off]]
    exact Int.modEq_iff_dvd.2 ⟨-((coord x j + off r x j) / B.N r), by rw [← e, rem, Int.emod_def]; ring⟩
  have one : ∑ b ∈ Finset.Ico 0 (B.N r), pr (fun x : B.State D => rem r x j = b) = 1 := by
    simp [prob_eq_expect₂, ← Finset.expect_sum_comm, (rem_mem r _ j).1, (rem_mem r _ j).2]
  have := Finset.card_nsmul_le_sum _ _ _ le
  rw [one, Int.card_Ico, sub_zero, nsmul_eq_mul, ← Int.cast_natCast, Int.toNat_of_nonneg (B.N_pos r).le] at this
  rwa [← one_div, le_div_iff₀' (B.cast_N_pos r)]

theorem prob_close_le (l : r ≤ B.R) (p : 0 ≤ Δ) : pr (Close r Δ : B.State D → Prop) ≤ 2 * D * (Δ / B.N r) := by
  have N := B.cast_N_pos r
  set s := Finset.Ico 0 (⌊Δ⌋₊ : ℤ) ∪ Finset.Ico (B.N r - ⌊Δ⌋₊) (B.N r)
  have card : (s.card : ℝ) ≤ 2 * Δ := by
    have : s.card ≤ 2 * ⌊Δ⌋₊ := (Finset.card_union_le ..).trans (by simp; omega)
    rify at this; linarith [Nat.floor_le p]
  calc _ ≤ pr fun x : B.State D => ∃ a ∈ Finset.univ ×ˢ s, rem r x a.1 = a.2 := prob_mono₇ fun x ⟨j, d, a, b⟩ => ⟨(j, rem r x j), by
        have : d.natAbs ≤ ⌊Δ⌋₊ := Nat.le_floor (by simpa using a)
        have c := rem_mem r x j
        simp only [s, Finset.mem_product, Finset.mem_univ, true_and, Finset.mem_union, Finset.mem_Ico, mem_Ico] at b c ⊢; omega, rfl⟩
    _ ≤ ∑ _a ∈ (Finset.univ : Finset (Fin D)) ×ˢ s, (B.N r : ℝ)⁻¹ := (pr_exists_mem_le _ _).trans (Finset.sum_le_sum fun a _ => prob_rem_eq_le l ..)
    _ ≤ D * (2 * Δ) * (B.N r : ℝ)⁻¹ := by simp only [Finset.sum_const, Finset.card_product, nsmul_eq_mul, Finset.card_univ, Fintype.card_fin, Nat.cast_mul]; gcongr
    _ = _ := by ring

theorem not_cut_top : ¬Cut B.R x := by simp [Cut]

theorem prob_cut_le (r : ℕ) : pr (Cut r : B.State D → Prop) ≤ 4 * D / 2 ^ B.len r := by
  have N := B.cast_N_pos
  have sum (t) (l : r ≤ t) : ∑ s ∈ Finset.Ioc r t, (B.N s : ℝ)⁻¹ + 2 / B.N (t + 1) ≤ 2 / B.N (r + 1) := by
    induction t, l using Nat.le_induction with
    | base => simp
    | succ t l ih =>
      have : (2 : ℝ) / B.N (t + 1 + 1) ≤ 2 / (2 ^ 1 * B.N (t + 1)) := by
        have := N (t + 1); rw [N_succ]; push_cast; gcongr; exacts [one_le_two, B.len_pos _]
      rw [Finset.sum_Ioc_succ_top l]; rw [pow_one, ← div_div] at this; simp only [div_eq_mul_inv] at *; linarith
  obtain l | l := le_total r B.R
  · calc _ ≤ ∑ s ∈ Finset.Ioc r B.R, 2 * D * ((B.N r : ℝ) / B.N s) :=
          (pr_exists_mem_le _ _).trans (Finset.sum_le_sum fun s m => prob_close_le (Finset.mem_Ioc.1 m).2 (N r).le)
      _ ≤ 2 * D * (B.N r * (2 / B.N (r + 1))) := by
          simp only [div_eq_mul_inv (B.N r : ℝ), ← Finset.mul_sum]; have := N r; gcongr; linarith [sum _ l, div_pos two_pos (N (B.R + 1))]
      _ = _ := by have := N r; rw [N_succ]; push_cast; field_simp; ring
  · exact (pr_exists_mem_le _ _).trans (by rw [Finset.Ioc_eq_empty_of_le l, Finset.sum_empty]; positivity)

end Blocks
end FiniteCoverTheory.Isolation.Dither
