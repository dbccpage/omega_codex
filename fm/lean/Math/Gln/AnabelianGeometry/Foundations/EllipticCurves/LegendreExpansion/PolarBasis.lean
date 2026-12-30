import Mathlib
import Gln.AnabelianGeometry.Foundations.EllipticCurves.LegendreExpansion.PolarPartUniqueness
noncomputable section
open Classical
namespace PadicSections.G.LocalCurveModels

section G0B
variable {R : Type} [CommRing R] [IsDomain R] [CharZero R] (c : R)

theorem laurent_coeff_algebraMap_mul₂ (r : R) (g : LaurentSeries R) (n : ℤ) :
    (algebraMap R (LaurentSeries R) r * g).coeff n = r * g.coeff n := by
  rw [laurent_algebraMap_eq_C, laurent_C_eq_single, laurent_coeff_single_mul, sub_zero]

theorem laurent_coeff_algebraMap (r : R) (i : ℤ) : (algebraMap R (LaurentSeries R) r).coeff i = if i = 0 then r else 0 := by
  rw [laurent_algebraMap_eq_C, laurent_C_eq_single, HahnSeries.coeff_single]
  split_ifs <;> rfl

theorem exists_mem_legendreRing_monic_pole (m : ℕ) (hm : 2 ≤ m) : ∃ e ∈ LegendreCoordinateRing c, e.coeff (-(m : ℤ)) = 1 ∧
    ∀ i < -(m : ℤ), e.coeff i = 0 := by
  rcases Nat.even_or_odd m with ⟨k, hk⟩ | ⟨k, hk⟩
  · refine ⟨LegendreXSeries c ^ k, pow_mem (legendreX_mem_coordinateRing c) k, ?_, fun i hi => ?_⟩
    · rw [coeff_legendreX_pow, show -(m : ℤ) + 2 * k = 0 by omega, coeff_zero_legendreInverseUnit_pow]
    · rw [coeff_legendreX_pow, coeff_ofPowerSeries_of_neg _ (by omega)]
  · obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
    refine ⟨-(LegendreXSeries c ^ k' * LegendreYSeries c), neg_mem (mul_mem (pow_mem (legendreX_mem_coordinateRing c) k') (legendreY_mem_coordinateRing c)),
      ?_, fun i hi => ?_⟩
    · rw [HahnSeries.coeff_neg, coeff_legendreX_pow_mul_legendreY, show -(m : ℤ) + (2 * k' + 3) = 0 by omega, coeff_zero_legendreInverseUnit_pow, neg_neg]
    · rw [HahnSeries.coeff_neg, coeff_legendreX_pow_mul_legendreY, coeff_ofPowerSeries_of_neg _ (by omega), neg_zero, neg_zero]

theorem exists_mem_legendreRing_polarPart (N : ℕ) : ∀ t : ℤ → R, (∀ i, i < -(N : ℤ) → t i = 0) →
    ∃ g ∈ LegendreCoordinateRing c, (∀ i ≤ (-2 : ℤ), g.coeff i = t i) ∧ g.coeff 0 = 0 := by
  induction N with
  | zero =>
    intro t ht
    exact ⟨0, zero_mem _, fun i hi => by rw [ht i (by omega)]; rfl, rfl⟩
  | succ N ih =>
    intro t ht
    by_cases hm : N + 1 < 2
    · obtain ⟨g, hg, h1, h2⟩ := ih (fun i => if i ≤ -2 then t i else 0) (fun i hi => by
        split_ifs with h
        · exact ht i (by omega)
        · rfl)
      exact ⟨g, hg, fun i hi => by rw [h1 i hi, if_pos hi], h2⟩
    · obtain ⟨e, he, he1, he0⟩ := exists_mem_legendreRing_monic_pole c (N + 1) (by omega)
      set g₁ := algebraMap R (LaurentSeries R) (t (-((N + 1 : ℕ) : ℤ))) * e with hg₁
      have hc₁ : ∀ i, g₁.coeff i = t (-((N + 1 : ℕ) : ℤ)) * e.coeff i := fun i => by
        rw [hg₁, laurent_coeff_algebraMap_mul₂]
      obtain ⟨g₂, hg₂, h21, h22⟩ := ih (fun i => t i - g₁.coeff i) (fun i hi => by
        rw [hc₁]
        rcases lt_or_eq_of_le (show i ≤ -((N + 1 : ℕ) : ℤ) by push_cast; omega) with h | h
        · rw [ht i (by push_cast at h ⊢; omega), he0 i h, mul_zero, sub_zero]
        · rw [h, he1, mul_one, sub_self])
      refine ⟨g₁ + g₂ - algebraMap R (LaurentSeries R) (g₁.coeff 0), ?_, fun i hi => ?_, ?_⟩
      · exact sub_mem (add_mem (mul_mem (Subalgebra.algebraMap_mem _ _) he) hg₂) (Subalgebra.algebraMap_mem _ _)
      · rw [HahnSeries.coeff_sub, HahnSeries.coeff_add, h21 i hi, laurent_coeff_algebraMap, if_neg (by omega)]; ring
      · rw [HahnSeries.coeff_sub, HahnSeries.coeff_add, h22, laurent_coeff_algebraMap, if_pos rfl]; ring

theorem pole_indicator_eq_zero_of_lt (n : ℕ) : ∀ i, i < -((n + 1 : ℕ) : ℤ) →
    (fun i : ℤ => if i = -((n : ℤ) + 1) then (1 : R) else 0) i = 0 := fun i hi => by
  simp only; rw [if_neg (by push_cast at hi; omega)]

def LegendrePolarBasis (n : ℕ) : LaurentSeries R :=
  if n = 0 then 0 else (exists_mem_legendreRing_polarPart c (n + 1) _ (pole_indicator_eq_zero_of_lt n)).choose

theorem legendrePolarBasis_mem (n : ℕ) : LegendrePolarBasis c n ∈ LegendreCoordinateRing c := by
  unfold LegendrePolarBasis; split_ifs
  · exact zero_mem _
  · exact (exists_mem_legendreRing_polarPart c (n + 1) _ (pole_indicator_eq_zero_of_lt n)).choose_spec.1

theorem legendrePolarBasis_zero : LegendrePolarBasis c 0 = (0 : LaurentSeries R) := by simp [LegendrePolarBasis]

theorem coeff_legendrePolarBasis_polar (n : ℕ) (i : ℤ) (hi : i ≤ -2) :
    (LegendrePolarBasis c n).coeff i = if n = (-i - 1).toNat then 1 else 0 := by
  unfold LegendrePolarBasis; split_ifs with h h'
  · exfalso; omega
  · rfl
  · rw [(exists_mem_legendreRing_polarPart c (n + 1) _ (pole_indicator_eq_zero_of_lt n)).choose_spec.2.1 i hi, if_pos (by omega)]
  · rw [(exists_mem_legendreRing_polarPart c (n + 1) _ (pole_indicator_eq_zero_of_lt n)).choose_spec.2.1 i hi, if_neg (by omega)]

theorem coeff_zero_legendrePolarBasis (n : ℕ) : (LegendrePolarBasis c n).coeff 0 = 0 := by
  unfold LegendrePolarBasis; split_ifs
  · rfl
  · exact (exists_mem_legendreRing_polarPart c (n + 1) _ (pole_indicator_eq_zero_of_lt n)).choose_spec.2.2

theorem legendrePolarBasis_expansion {f : LaurentSeries R} (hf : f ∈ LegendreCoordinateRing c) (n : ℤ) :
    ∑ᶠ m : ℕ, f.coeff (-((m : ℤ) + 1)) * (LegendrePolarBasis c m).coeff n = f.coeff n - if n = 0 then f.coeff 0 else 0 := by
  set K := (-f.order).toNat + 1 with hK
  have hz : ∀ m : ℕ, K ≤ m → f.coeff (-((m : ℤ) + 1)) = 0 := fun m hm =>
    HahnSeries.coeff_eq_zero_of_lt_order (by omega)
  set h := f - ∑ m ∈ Finset.range K, algebraMap R (LaurentSeries R) (f.coeff (-((m : ℤ) + 1))) * LegendrePolarBasis c m -
    algebraMap R (LaurentSeries R) (f.coeff 0) with hh
  have hsum : ∀ i, (∑ m ∈ Finset.range K, algebraMap R (LaurentSeries R) (f.coeff (-((m : ℤ) + 1))) *
      LegendrePolarBasis c m).coeff i = ∑ m ∈ Finset.range K, f.coeff (-((m : ℤ) + 1)) * (LegendrePolarBasis c m).coeff i := by
    intro i
    let φ : LaurentSeries R →+ R := ⟨⟨fun g => g.coeff i, by simp⟩, fun g g' => by simp⟩
    change φ _ = _
    rw [map_sum]
    exact Finset.sum_congr rfl fun m _ => laurent_coeff_algebraMap_mul₂ _ _ _
  have hmem : h ∈ LegendreCoordinateRing c := sub_mem (sub_mem hf (Subalgebra.sum_mem _ fun m _ =>
    mul_mem (Subalgebra.algebraMap_mem _ _) (legendrePolarBasis_mem c m))) (Subalgebra.algebraMap_mem _ _)
  have h0 : h = 0 := by
    refine eq_zero_of_polarPart_eq_zero_of_mem_coordinateRing c hmem (fun i hi => ?_) ?_
    · rw [hh, HahnSeries.coeff_sub, HahnSeries.coeff_sub, hsum, laurent_coeff_algebraMap, if_neg (by omega), sub_zero]
      simp only [coeff_legendrePolarBasis_polar c _ i hi, mul_ite, mul_one, mul_zero]
      rw [Finset.sum_ite_eq']
      split_ifs with hin
      · rw [show -((((-i - 1).toNat : ℕ) : ℤ) + 1) = i by omega]; ring
      · rw [Finset.mem_range, not_lt] at hin
        rw [HahnSeries.coeff_eq_zero_of_lt_order (x := f) (by omega)]; ring
    · rw [hh, HahnSeries.coeff_sub, HahnSeries.coeff_sub, hsum, laurent_coeff_algebraMap, if_pos rfl]
      simp only [coeff_zero_legendrePolarBasis, mul_zero, Finset.sum_const_zero]; ring
  have hn := congrArg (fun g : LaurentSeries R => g.coeff n) h0
  simp only [hh, HahnSeries.coeff_sub, hsum, laurent_coeff_algebraMap, HahnSeries.coeff_zero] at hn
  rw [finsum_eq_sum_of_support_subset (s := Finset.range K)]
  · split_ifs at hn ⊢ with h1
    · linear_combination -hn
    · linear_combination -hn
  · intro m hm
    simp only [Function.mem_support] at hm
    simp only [Finset.coe_range, Set.mem_Iio]
    by_contra h'
    exact hm (by rw [hz m (not_lt.1 h'), zero_mul])

end G0B
end PadicSections.G.LocalCurveModels
