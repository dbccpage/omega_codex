import Mathlib
import Gln.AnabelianGeometry.Foundations.LFunctions.FunctionalEquation.Defs

noncomputable section

open scoped Classical

namespace PadicSections
namespace G
namespace FunctionFieldLFunctionRoots

open Finset MvPolynomial

theorem newton_identity_esymm_powerSum {R : Type} [Field R] (B : Multiset R) (k : ℕ) :
    (k : R) * ((-1) ^ k * B.esymm k) = - ∑ a ∈ antidiagonal k with a.1 < k,
      ((-1) ^ a.1 * B.esymm a.1) * ps B a.2 := by
  set s := Multiset.card B
  let l := B.toList
  have hl : l.length = s := Multiset.length_toList B
  let f : Fin s → R := fun i => l.get (Fin.cast hl.symm i)
  have hB : (univ.val.map f) = B := by
    rw [Fin.univ_val_map]
    have : List.ofFn f = l := by
      apply List.ext_get
      · simp [hl]
      · intro n h1 h2; simp [f]
    rw [this]; exact Multiset.coe_toList B
  have hN := congrArg (aeval f) (mul_esymm_eq_sum (Fin s) ℤ k)
  simp only [map_mul, map_pow, map_neg, map_one, map_natCast, map_sum,
    aeval_esymm_eq_multiset_esymm, hB] at hN
  have hps : ∀ m, aeval f (psum (Fin s) ℤ m) = ps B m := by
    intro m
    simp only [psum, map_sum, map_pow, aeval_X, ps]
    rw [← hB, Multiset.map_map]
    rfl
  simp only [hps] at hN
  rw [mul_left_comm, hN, ← mul_assoc, ← pow_add, Finset.mul_sum, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun a _ => ?_
  have : ((-1 : R) ^ (k + (k + 1))) = -1 := by
    rw [show k + (k + 1) = 2 * k + 1 by ring, pow_succ, pow_mul]; simp
  rw [this]; ring

theorem multiset_esymm_zero {R : Type} [CommRing R] (B : Multiset R) : B.esymm 0 = 1 := by
  simp [Multiset.esymm, Multiset.powersetCard_zero_left]

theorem multiset_esymm_eq_zero_of_card_lt {R : Type} [CommRing R] (B : Multiset R) (k : ℕ)
    (hk : Multiset.card B < k) : B.esymm k = 0 := by
  simp [Multiset.esymm, Multiset.powersetCard_eq_empty _ hk]

theorem not_eq_neg_powerSum_of_pos_multiples {R : Type} [Field R] [CharZero R] (c : ℕ → ℕ) (e : ℕ) (he : 0 < e)
    (hc : ∀ k, 0 < k → 0 < c (k * e)) (B : Multiset R)
    (hB : ∀ m, 1 ≤ m → (c m : R) = - ps B m) : False := by
  have key : ∀ k, ∃ r : ℚ, 0 ≤ r ∧ (-1 : R) ^ k * B.esymm k = (r : R) ∧ (0 < k → e ∣ k → 0 < r) := by
    intro k
    induction k using Nat.strong_induction_on with
    | _ k IH =>
      rcases Nat.eq_zero_or_pos k with rfl | hk
      · exact ⟨1, zero_le_one, by simp [multiset_esymm_zero], fun h => absurd h (lt_irrefl 0)⟩
      · let rf : ℕ → ℚ := fun j => if h : j < k then Classical.choose (IH j h) else 0
        have hrf : ∀ j, j < k → 0 ≤ rf j ∧ (-1 : R) ^ j * B.esymm j = (rf j : R) := by
          intro j hj
          have := Classical.choose_spec (IH j hj)
          simp only [rf, dif_pos hj]
          exact ⟨this.1, this.2.1⟩
        have hr0 : rf 0 = 1 := by
          have h := (hrf 0 hk).2
          rw [multiset_esymm_zero] at h
          simp only [pow_zero, mul_one] at h
          exact_mod_cast h.symm
        set S := ∑ a ∈ antidiagonal k with a.1 < k, rf a.1 * (c a.2 : ℚ) with hS
        have hN := newton_identity_esymm_powerSum B k
        have hsum : ∑ a ∈ antidiagonal k with a.1 < k, ((-1) ^ a.1 * B.esymm a.1) * ps B a.2
            = - ((S : ℚ) : R) := by
          rw [hS, Rat.cast_sum, ← Finset.sum_neg_distrib]
          refine Finset.sum_congr rfl fun a ha => ?_
          rw [Finset.mem_filter, HasAntidiagonal.mem_antidiagonal] at ha
          have h2 : 1 ≤ a.2 := by omega
          rw [(hrf a.1 ha.2).2, Rat.cast_mul, Rat.cast_natCast, hB a.2 h2]
          ring
        rw [hsum, neg_neg] at hN
        have hkR : (k : R) ≠ 0 := Nat.cast_ne_zero.mpr hk.ne'
        have hS0 : 0 ≤ S := Finset.sum_nonneg fun a ha => by
          rw [Finset.mem_filter] at ha
          exact mul_nonneg (hrf a.1 ha.2).1 (Nat.cast_nonneg _)
        refine ⟨S / k, div_nonneg hS0 (Nat.cast_nonneg _), ?_, fun _ hek => ?_⟩
        · rw [Rat.cast_div, Rat.cast_natCast, eq_div_iff hkR, mul_comm, hN]
        · apply div_pos _ (by exact_mod_cast hk)
          have hmem : ((0 : ℕ), k) ∈ Finset.filter (fun a : ℕ × ℕ => a.1 < k) (antidiagonal k) := by
            rw [Finset.mem_filter, HasAntidiagonal.mem_antidiagonal]; exact ⟨by simp, hk⟩
          have hpos : 0 < rf 0 * (c k : ℚ) := by
            rw [hr0, one_mul]
            obtain ⟨j, rfl⟩ := hek
            have hj : 0 < j := by
              rcases Nat.eq_zero_or_pos j with rfl | h
              · simp at hk
              · exact h
            rw [mul_comm]; exact_mod_cast hc j hj
          calc (0 : ℚ) < rf 0 * (c k : ℚ) := hpos
            _ ≤ S := by
              rw [hS]
              exact Finset.single_le_sum (f := fun a : ℕ × ℕ => rf a.1 * (c a.2 : ℚ))
                (fun a ha => by
                  rw [Finset.mem_filter] at ha
                  exact mul_nonneg (hrf a.1 ha.2).1 (Nat.cast_nonneg _)) hmem
  set k := (Multiset.card B + 1) * e
  have hk : Multiset.card B < k := by
    have : Multiset.card B + 1 ≤ k := Nat.le_mul_of_pos_right _ he
    omega
  obtain ⟨r, -, hr, hpos⟩ := key k
  rw [multiset_esymm_eq_zero_of_card_lt B k hk, mul_zero] at hr
  have h1 := hpos (by omega) (Dvd.intro_left _ rfl)
  have : r = 0 := by exact_mod_cast hr.symm
  linarith

end FunctionFieldLFunctionRoots
end G
end PadicSections
