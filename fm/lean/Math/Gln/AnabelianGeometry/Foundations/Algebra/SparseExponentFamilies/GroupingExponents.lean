import Mathlib
import Gln.AnabelianGeometry.Foundations.Algebra.SparseExponentFamilies.Defs

namespace PadicSections
namespace G
namespace ExponentsModuloIntegers

open LevelCasts SparseExponentFamily

def NoIntegerExponentDifference {J : ℕ} (la : Fin J → (n : ℕ) → ZMod n) : Prop :=
  ∀ j j', j ≠ j' → ¬ ∃ m : ℤ, ∀ n, 1 ≤ n → la j n - la j' n = (m : ZMod n)

theorem pair_nat {M : ℕ} {mu : Fin M → (n : ℕ) → ZMod n} (h : ¬ NoIntegerExponentDifference mu) :
    ∃ i k, i ≠ k ∧ ∃ D : ℕ, ∀ n, 1 ≤ n → mu i n = mu k n + (D : ZMod n) := by
  unfold NoIntegerExponentDifference at h; push Not at h
  obtain ⟨j, j', hne, d, hd⟩ := h
  rcases le_or_gt 0 d with h0 | h0
  · refine ⟨j, j', hne, d.toNat, fun n hn => ?_⟩
    have := hd n hn
    have hc : ((d.toNat : ℕ) : ZMod n) = (d : ZMod n) := by
      rw [← Int.cast_natCast, Int.toNat_of_nonneg h0]
    rw [hc, ← this]; ring
  · refine ⟨j', j, hne.symm, (-d).toNat, fun n hn => ?_⟩
    have := hd n hn
    have hc : (((-d).toNat : ℕ) : ZMod n) = ((-d : ℤ) : ZMod n) := by
      rw [← Int.cast_natCast, Int.toNat_of_nonneg (by omega)]
    rw [hc, Int.cast_neg, ← this]; ring

theorem far_merge {q : ℕ} (hq : 1 ≤ q) {ι : Type} : ∀ (M : ℕ) (cc : Fin M → ι → ℤ)
    (mu : Fin M → (n : ℕ) → ZMod n), (∀ m, Cpt (mu m)) →
    ∃ (J : ℕ) (la : Fin J → (n : ℕ) → ZMod n) (C : Fin J → ι → ℤ), (∀ j, Cpt (la j)) ∧
      NoIntegerExponentDifference la ∧ ∀ n, 1 ≤ n → ∀ w,
        ∑ m, (cc m w : ZMod (q ^ n - 1)) * (q : ZMod (q ^ n - 1)) ^ (mu m n).val =
        ∑ j, (C j w : ZMod (q ^ n - 1)) * (q : ZMod (q ^ n - 1)) ^ (la j n).val := by
  intro M
  induction M with
  | zero =>
    intro cc mu _
    exact ⟨0, mu, cc, fun j => j.elim0, fun j => j.elim0, fun n _ w => rfl⟩
  | succ M ih =>
    intro cc mu hm
    by_cases hF : NoIntegerExponentDifference mu
    · exact ⟨M + 1, mu, cc, hm, hF, fun n _ w => rfl⟩
    obtain ⟨i, k, hik, D, hD⟩ := pair_nat hF
    obtain ⟨k', hk'⟩ := Fin.exists_succAbove_eq (x := k) (y := i) (Ne.symm hik)
    obtain ⟨J, la, C, hla, hFar, he⟩ := ih
      (fun l w => cc (i.succAbove l) w + if l = k' then cc i w * (q : ℤ) ^ D else 0)
      (fun l => mu (i.succAbove l)) (fun l => hm _)
    refine ⟨J, la, C, hla, hFar, fun n hn w => ?_⟩
    have key : (q : ZMod (q ^ n - 1)) ^ (mu i n).val =
        (q : ZMod (q ^ n - 1)) ^ (mu (i.succAbove k') n).val * (q : ZMod (q ^ n - 1)) ^ D := by
      rw [hk', hD n hn]
      show PowModPowSubOne q n _ = PowModPowSubOne q n _ * _
      rw [QP_add_eq_mul hq hn, QP_natCast_eq_pow hq]
    rw [← he n hn w, Fin.sum_univ_succAbove _ i]
    simp only [Int.cast_add, add_mul, Finset.sum_add_distrib, Int.cast_ite, Int.cast_zero,
      zero_mul, ite_mul, Finset.sum_ite_eq', Finset.mem_univ, if_true,
      Int.cast_mul, Int.cast_pow, Int.cast_natCast, key]
    ring

end ExponentsModuloIntegers
end G
end PadicSections
