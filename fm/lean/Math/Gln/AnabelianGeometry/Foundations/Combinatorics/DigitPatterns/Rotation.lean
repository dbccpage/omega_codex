import Mathlib
import Gln.AnabelianGeometry.Foundations.Combinatorics.DigitPatterns.Reduction
import Gln.AnabelianGeometry.Foundations.Combinatorics.DigitPatterns.DigitExtraction

noncomputable section

namespace PadicSections
namespace G
namespace DigitBackgroundSet

open Finset KummerReductionSourceData

theorem add_sub_mod_add_mod_cancel (y l n : ℕ) (hy : y < n) (hl : l < n) : ((y + n - l) % n + l) % n = y := by
  rw [DigitExtraction.mod_two (y + n - l) n (by omega)]
  split_ifs with h
  · rw [DigitExtraction.mod_two _ n (by omega)]; split_ifs <;> omega
  · rw [DigitExtraction.mod_two _ n (by omega)]; split_ifs <;> omega

theorem add_mod_add_sub_mod_cancel (i l n : ℕ) (hi : i < n) (hl : l < n) : ((i + l) % n + n - l) % n = i := by
  rw [DigitExtraction.mod_two (i + l) n (by omega)]
  split_ifs with h
  · rw [DigitExtraction.mod_two _ n (by omega)]; split_ifs <;> omega
  · rw [DigitExtraction.mod_two _ n (by omega)]; split_ifs <;> omega

theorem digit_rotation_holds {K : Type} [Field K] : Rot (K := K) := by
  intro X hq n hn d hd hper ha0
  set q := qq X with hqdef
  have hq1 : 1 ≤ q := by omega
  have hQ : q ^ n - 1 + 1 = q ^ n := by have := Nat.one_le_pow n q (by omega); omega
  have hqn : (q : ZMod (q ^ n - 1)) ^ n = 1 := by
    rw [← Nat.cast_pow, ← hQ, Nat.cast_add, ZMod.natCast_self, zero_add, Nat.cast_one]
  have hpow : ∀ m, (q : ZMod (q ^ n - 1)) ^ m = (q : ZMod (q ^ n - 1)) ^ (m % n) := by
    intro m; conv_lhs => rw [← Nat.mod_add_div m n, pow_add, pow_mul, hqn, one_pow, mul_one]
  have hcast : ∀ w, aOf X n d w = ((∑ i ∈ range n, d i w * q ^ i : ℕ) : ZMod (q ^ n - 1)) := by
    intro w; unfold aOf; push_cast; rfl
  have hval : ∀ w, (aOf X n d w).val = ∑ i ∈ range n, d i w * q ^ i := by
    intro w
    have hle := DigitExtraction.sum_le q hq1 (fun i => d i w) (fun i => hd i w) n
    have hne : ∑ i ∈ range n, d i w * q ^ i ≠ q ^ n - 1 := by
      intro h; apply ha0 w; rw [hcast w, h, ZMod.natCast_self]
    rw [hcast w, ZMod.val_natCast, ← hqdef, Nat.mod_eq_of_lt (by omega)]
  refine ⟨hval, ?_⟩
  intro j x
  funext w
  have : NeZero n := ⟨by omega⟩
  set l := (X.la j n).val with hldef
  have hl : l < n := ZMod.val_lt _
  show (xa X n (aOf X n d) (Sum.inl (j, w))).val / qq X ^ (x % n) % qq X = _
  simp only [xa]
  rw [← hldef]
  change ((q : ZMod (q ^ n - 1)) ^ l * aOf X n d w).val / q ^ (x % n) % q = _
  set e : ℕ → ℕ := fun i => d ((i + n - l) % n) w with hedef
  have hC : ((∑ y ∈ range n, e y * q ^ y : ℕ) : ZMod (q ^ n - 1)) = (q : ZMod (q ^ n - 1)) ^ l * aOf X n d w := by
    rw [hcast w]; push_cast
    rw [mul_sum]
    have h2 : ∀ i ∈ range n, (q : ZMod (q ^ n - 1)) ^ l * ((d i w : ZMod (q ^ n - 1)) * (q : ZMod (q ^ n - 1)) ^ i) =
        (d i w : ZMod (q ^ n - 1)) * (q : ZMod (q ^ n - 1)) ^ ((i + l) % n) := by
      intro i _; rw [← hpow, pow_add]; ring
    rw [sum_congr rfl h2]
    apply sum_nbij' (fun y => (y + n - l) % n) (fun i => (i + l) % n)
    · intro y _; simp only [mem_range]; exact Nat.mod_lt _ (by omega)
    · intro i _; simp only [mem_range]; exact Nat.mod_lt _ (by omega)
    · intro y hy; simp only [mem_range] at hy; exact add_sub_mod_add_mod_cancel y l n hy hl
    · intro i hi; simp only [mem_range] at hi; exact add_mod_add_sub_mod_cancel i l n hi hl
    · intro y hy; simp only [mem_range] at hy; simp only [hedef]; rw [add_sub_mod_add_mod_cancel y l n hy hl]
  have heq : ∀ i, e i < q := fun i => hd _ _
  have hle := DigitExtraction.sum_le q hq1 e heq n
  have hne : ∑ y ∈ range n, e y * q ^ y ≠ q ^ n - 1 := by
    intro h
    have h0 : (q : ZMod (q ^ n - 1)) ^ l * aOf X n d w = 0 := by rw [← hC, h, ZMod.natCast_self]
    apply ha0 w
    have : aOf X n d w = (q : ZMod (q ^ n - 1)) ^ (n - l) * ((q : ZMod (q ^ n - 1)) ^ l * aOf X n d w) := by
      rw [← mul_assoc, ← pow_add, Nat.sub_add_cancel hl.le, hqn, one_mul]
    rw [this, h0, mul_zero]
  rw [← hC, ZMod.val_natCast, Nat.mod_eq_of_lt (a := ∑ y ∈ range n, e y * q ^ y) (by omega)]
  rw [DigitExtraction.digit q hq1 e heq (x % n) n (Nat.mod_lt _ (by omega))]
  simp only [hedef]
  congr 1
  have : x % n + n - l = x % n + (n - l) := by omega
  rw [this, Nat.mod_add_mod, ← Nat.add_sub_assoc hl.le]

end DigitBackgroundSet
end G
end PadicSections
