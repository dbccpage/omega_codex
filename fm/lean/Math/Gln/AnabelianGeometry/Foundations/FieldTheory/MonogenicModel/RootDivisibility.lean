import Mathlib

noncomputable section

namespace PadicSections
namespace G
namespace KummerReductionSourceData

open Polynomial

theorem dvd_X_mul_prod_pow_natDegree {k Ω : Type} [Field k] [Field Ω] [IsAlgClosed Ω] (ρ : k →+* Ω)
    (N : Polynomial k) (hN : N ≠ 0) (Fs : Finset k)
    (hr : ∀ a : Ω, a ≠ 0 → (N.map ρ).eval a = 0 → ∃ b ∈ Fs, ρ b = a) :
    N ∣ (X * ∏ b ∈ Fs, (X - C b)) ^ N.natDegree := by
  classical
  rw [← Polynomial.map_dvd_map' ρ]
  set P := N.map ρ with hPdef
  have hQ : ((X * ∏ b ∈ Fs, (X - C b)) ^ N.natDegree).map ρ =
      (X * ∏ b ∈ Fs, (X - C (ρ b))) ^ N.natDegree := by
    simp [Polynomial.map_pow, Polynomial.map_prod]
  rw [hQ]
  set Q := X * ∏ b ∈ Fs, (X - C (ρ b)) with hQdef
  have hP0 : P ≠ 0 := Polynomial.map_ne_zero hN
  have hQ0 : Q ≠ 0 := by
    rw [hQdef]
    refine mul_ne_zero Polynomial.X_ne_zero ?_
    rw [Finset.prod_ne_zero_iff]
    intro b _; exact Polynomial.X_sub_C_ne_zero _
  have hd : N.natDegree = P.natDegree := (Polynomial.natDegree_map ρ).symm
  have hspl := IsAlgClosed.splits P
  have hcard : Multiset.card P.roots = P.natDegree := (splits_iff_card_roots.mp hspl)
  have hPeq := Polynomial.C_leadingCoeff_mul_prod_multiset_X_sub_C hcard
  rw [← hPeq]
  have hu : IsUnit (C P.leadingCoeff) :=
    Polynomial.isUnit_C.mpr (IsUnit.mk0 _ (Polynomial.leadingCoeff_ne_zero.mpr hP0))
  rw [hu.mul_left_dvd, Multiset.prod_X_sub_C_dvd_iff_le_roots (pow_ne_zero _ hQ0),
    Polynomial.roots_pow, Multiset.le_iff_count]
  intro a
  rw [Multiset.count_nsmul]
  by_cases ha : Multiset.count a P.roots = 0
  · rw [ha]; exact Nat.zero_le _
  · have hmem : a ∈ P.roots := Multiset.count_ne_zero.mp ha
    have hroot : P.eval a = 0 := (Polynomial.mem_roots hP0).mp hmem
    have hQa : Q.eval a = 0 := by
      rw [hQdef, Polynomial.eval_mul, Polynomial.eval_X]
      by_cases h0 : a = 0
      · rw [h0, zero_mul]
      · obtain ⟨b, hb, hba⟩ := hr a h0 hroot
        rw [Polynomial.eval_prod, Finset.prod_eq_zero hb (by rw [Polynomial.eval_sub, Polynomial.eval_X,
          Polynomial.eval_C, hba, sub_self]), mul_zero]
    have hQm : a ∈ Q.roots := (Polynomial.mem_roots hQ0).mpr hQa
    have h1 : 1 ≤ Multiset.count a Q.roots := Multiset.one_le_count_iff_mem.mpr hQm
    calc Multiset.count a P.roots ≤ Multiset.card P.roots := Multiset.count_le_card _ _
      _ = N.natDegree := by rw [hcard, hd]
      _ ≤ N.natDegree * Multiset.count a Q.roots := Nat.le_mul_of_pos_right _ h1

end KummerReductionSourceData
end G
end PadicSections
