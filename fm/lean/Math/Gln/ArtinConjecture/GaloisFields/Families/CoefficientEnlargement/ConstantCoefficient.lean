import Mathlib
set_option autoImplicit false
noncomputable section

namespace ArtinGaloisProofs.rk_l4
open MvPowerSeries in
def tail {d : ℕ} {R : Type} [CommRing R] (s : MvPowerSeries (Fin d) R) (i : Fin d) : MvPowerSeries (Fin d) R :=
  fun n => if ∀ j, j < i → n j = 0 then coeff (n + Finsupp.single i 1) s else 0

open MvPowerSeries in
theorem decomp {d : ℕ} {R : Type} [CommRing R] (s : MvPowerSeries (Fin d) R) :
    s = C (constantCoeff s) + ∑ i, X i * tail s i := by
  classical
  ext m
  have hX : ∀ i, coeff m (X i * tail s i : MvPowerSeries (Fin d) R) =
      if Finsupp.single i 1 ≤ m then coeff (m - Finsupp.single i 1) (tail s i) else 0 := by
    intro i
    rw [X_def, coeff_monomial_mul, one_mul]
  rw [map_add, map_sum, coeff_C]
  simp only [hX]
  by_cases hm : m = 0
  · subst hm
    have : ∀ i : Fin d, ¬ Finsupp.single i 1 ≤ (0 : Fin d →₀ ℕ) := fun i h => by
      have := h i; simp at this
    rw [if_pos rfl]
    simp only [this, if_false, Finset.sum_const_zero, add_zero]
    exact (coeff_zero_eq_constantCoeff_apply s).symm
  · rw [if_neg hm, zero_add]
    have hne : (Finset.univ.filter fun i => m i ≠ 0).Nonempty := by
      by_contra h
      apply hm
      ext i
      by_contra hi
      exact h ⟨i, by simpa using hi⟩
    set i0 := (Finset.univ.filter fun i => m i ≠ 0).min' hne
    have hi0 : m i0 ≠ 0 := by
      have := Finset.min'_mem _ hne
      simpa using this
    have hmin : ∀ j, m j ≠ 0 → i0 ≤ j := fun j hj => Finset.min'_le _ _ (by simp [hj])
    have hle : ∀ i, m i ≠ 0 → Finsupp.single i 1 ≤ m := fun i hi j => by
      by_cases h : j = i
      · subst h; simp; omega
      · simp [Ne.symm h]
    rw [Finset.sum_eq_single i0]
    · rw [if_pos (hle i0 hi0)]
      show coeff m s = (if ∀ j, j < i0 → (m - Finsupp.single i0 1 : Fin d →₀ ℕ) j = 0 then
        coeff (m - Finsupp.single i0 1 + Finsupp.single i0 1) s else 0)
      rw [if_pos, tsub_add_cancel_of_le (hle i0 hi0)]
      intro j hj
      have : m j = 0 := by
        by_contra h
        exact absurd (hmin j h) (not_le.2 hj)
      simp [Finsupp.single_apply, this]
    · intro i _ hi
      split_ifs with h
      · show (if ∀ j, j < i → (m - Finsupp.single i 1 : Fin d →₀ ℕ) j = 0 then coeff (m - Finsupp.single i 1 + Finsupp.single i 1) s
          else 0) = 0
        rw [if_neg]
        intro hall
        have hmi : m i ≠ 0 := by
          have := h i; simp at this; omega
        have hlt : i0 < i := lt_of_le_of_ne (hmin i hmi) (Ne.symm hi)
        have := hall i0 hlt
        simp [Finsupp.single_apply, (ne_of_lt hlt)] at this
        exact hi0 this
      · rfl
    · intro h; exact absurd (Finset.mem_univ _) h

open MvPowerSeries in
theorem hom_eq_of_X {d : ℕ} {R S : Type} [CommRing R] [CommRing S] (φ₁ φ₂ : MvPowerSeries (Fin d) R →+* S)
    (hC : ∀ r, φ₁ (C r) = φ₂ (C r)) (h₁ : ∀ i, φ₁ (X i) = 0) (h₂ : ∀ i, φ₂ (X i) = 0) : φ₁ = φ₂ := by
  ext s
  rw [decomp s]
  simp [map_add, map_sum, map_mul, h₁, h₂, hC]

end ArtinGaloisProofs.rk_l4
