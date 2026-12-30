import Mathlib

noncomputable section

namespace PadicSections
namespace G

open MvPowerSeries Finsupp

variable {R : Type} [CommRing R] {n : ℕ}

theorem coeff_mul_X_eq_ite (f : MvPowerSeries (Fin n) R) (j : Fin n) (q : Fin n →₀ ℕ) :
    coeff q (f * X j) = if 1 ≤ q j then coeff (q - single j 1) f else 0 := by
  classical
  rw [X, coeff_mul_monomial, mul_one]
  simp only [Finsupp.single_le_iff]

theorem finsupp_sub_single_apply_ne (q : Fin n →₀ ℕ) {i j : Fin n} (h : i ≠ j) :
    (q - single j 1 : Fin n →₀ ℕ) i = q i := by
  rw [Finsupp.tsub_apply, Finsupp.single_apply, if_neg (Ne.symm h), Nat.sub_zero]

theorem finsupp_add_single_apply_ne (q : Fin n →₀ ℕ) {i j : Fin n} (h : i ≠ j) :
    (q + single j 1 : Fin n →₀ ℕ) i = q i := by
  rw [Finsupp.add_apply, Finsupp.single_apply, if_neg (Ne.symm h), Nat.add_zero]

def koszulSyzygyCoeff (r : Fin n → MvPowerSeries (Fin n) R) (j l : Fin n) : MvPowerSeries (Fin n) R :=
  fun b => if j < l ∧ ∀ i < j, b i = 0 then coeff (b + single j 1) (r l) else 0

theorem koszulSyzygyCoeff_coeff (r : Fin n → MvPowerSeries (Fin n) R) (j l : Fin n) (b : Fin n →₀ ℕ) :
    coeff b (koszulSyzygyCoeff r j l) =
      if j < l ∧ ∀ i < j, b i = 0 then coeff (b + single j 1) (r l) else 0 := rfl

theorem syzygy_eq_koszul_sum (r : Fin n → MvPowerSeries (Fin n) R) (hr : ∑ l, r l * X l = 0) (l : Fin n) :
    r l = ∑ j, (koszulSyzygyCoeff r j l - koszulSyzygyCoeff r l j) * X j := by
  classical
  ext q
  rw [map_sum]
  simp only [coeff_mul_X_eq_ite, map_sub, koszulSyzygyCoeff_coeff]
  have hsz := congrArg (coeff (q + single l 1)) hr
  rw [map_sum, map_zero] at hsz
  simp only [coeff_mul_X_eq_ite] at hsz
  by_cases h0 : ∀ i < l, q i = 0
  · have key : ∀ j : Fin n,
        (if 1 ≤ q j then
          ((if j < l ∧ ∀ i < j, (q - single j 1 : Fin n →₀ ℕ) i = 0 then
              coeff (q - single j 1 + single j 1) (r l) else 0) -
            (if l < j ∧ ∀ i < l, (q - single j 1 : Fin n →₀ ℕ) i = 0 then
              coeff (q - single j 1 + single l 1) (r j) else 0)) else 0) =
        (if j = l then coeff q (r l) else 0) -
          (if 1 ≤ (q + single l 1 : Fin n →₀ ℕ) j then
            coeff (q + single l 1 - single j 1) (r j) else 0) := by
      intro j
      rcases lt_trichotomy j l with h | rfl | h
      · have hqj : q j = 0 := h0 j h
        rw [finsupp_add_single_apply_ne q h.ne, hqj, if_neg h.ne]
        simp
      · have e : (q + single j 1 - single j 1 : Fin n →₀ ℕ) = q := add_tsub_cancel_right _ _
        rw [e, Finsupp.add_apply, Finsupp.single_eq_same]
        simp
      · rw [finsupp_add_single_apply_ne q h.ne', if_neg h.ne']
        have t1 : ¬ (j < l ∧ ∀ i < j, (q - single j 1 : Fin n →₀ ℕ) i = 0) :=
          fun hh => lt_asymm h hh.1
        simp only [if_neg t1]
        by_cases hq : 1 ≤ q j
        · have hc : ∀ i < l, (q - single j 1 : Fin n →₀ ℕ) i = 0 := fun i hi => by
            rw [finsupp_sub_single_apply_ne q (hi.trans h).ne]; exact h0 i hi
          have e : (q - single j 1 + single l 1 : Fin n →₀ ℕ) = q + single l 1 - single j 1 := by
            ext i
            simp only [Finsupp.add_apply, Finsupp.tsub_apply, Finsupp.single_apply]
            split_ifs <;> omega
          rw [if_pos hq, if_pos hq, if_pos ⟨h, hc⟩, e]
        · rw [if_neg hq, if_neg hq]
          simp
    rw [Finset.sum_congr rfl (fun j _ => key j), Finset.sum_sub_distrib, hsz,
      Finset.sum_ite_eq' Finset.univ l]
    simp
  · push Not at h0
    obtain ⟨i0, hi0l, hi0⟩ := h0
    let s := Finset.univ.filter (fun i : Fin n => q i ≠ 0)
    have hs : s.Nonempty := ⟨i0, by simp [s, hi0]⟩
    have hj0q : q (s.min' hs) ≠ 0 := by
      have := s.min'_mem hs
      simpa [s] using this
    have hzeroBelowMin : ∀ i < s.min' hs, q i = 0 := fun i hi => by
      by_contra hc
      exact absurd (s.min'_le i (by simp [s, hc])) (not_le.mpr hi)
    have hj0l : s.min' hs < l := lt_of_le_of_lt (s.min'_le i0 (by simp [s, hi0])) hi0l
    rw [Finset.sum_eq_single (s.min' hs)]
    · have h1 : 1 ≤ q (s.min' hs) := Nat.one_le_iff_ne_zero.mpr hj0q
      have hc : ∀ i < s.min' hs, (q - single (s.min' hs) 1 : Fin n →₀ ℕ) i = 0 := fun i hi => by
        rw [finsupp_sub_single_apply_ne q hi.ne]; exact hzeroBelowMin i hi
      have e : (q - single (s.min' hs) 1 + single (s.min' hs) 1 : Fin n →₀ ℕ) = q :=
        tsub_add_cancel_of_le (Finsupp.single_le_iff.mpr h1)
      rw [if_pos h1, if_pos ⟨hj0l, hc⟩, if_neg (fun hh => lt_asymm hh.1 hj0l), e, sub_zero]
    · intro j _ hj
      by_cases hq : 1 ≤ q j
      · rw [if_pos hq]
        have t1 : ¬ (j < l ∧ ∀ i < j, (q - single j 1 : Fin n →₀ ℕ) i = 0) := by
          rintro ⟨-, hc⟩
          rcases lt_trichotomy j (s.min' hs) with hh | hh | hh
          · exact absurd (hzeroBelowMin j hh) (Nat.one_le_iff_ne_zero.mp hq)
          · exact hj hh
          · have := hc _ hh
            rw [finsupp_sub_single_apply_ne q hh.ne] at this
            exact hj0q this
        have t2 : ¬ (l < j ∧ ∀ i < l, (q - single j 1 : Fin n →₀ ℕ) i = 0) := by
          rintro ⟨hlj, hc⟩
          have := hc i0 hi0l
          rw [finsupp_sub_single_apply_ne q (hi0l.trans hlj).ne] at this
          exact hi0 this
        rw [if_neg t1, if_neg t2, sub_zero]
      · rw [if_neg hq]
    · intro hh; exact absurd (Finset.mem_univ _) hh

end G
end PadicSections
