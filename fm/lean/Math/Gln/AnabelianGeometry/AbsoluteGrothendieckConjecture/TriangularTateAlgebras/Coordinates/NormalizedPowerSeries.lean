import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.TriangularTateAlgebras.GaussNormReduction

namespace AbsoluteGrothendieck.UltrametricPolydiscs

open MvPowerSeries

noncomputable section

theorem co_binom {A : Type} [CommRing A] (y : A) (q : ℕ) :
    (y + 1) ^ (q + 2) = (∑ j ∈ Finset.range q, y ^ (j + 1 + 1) * ((q + 2).choose (j + 1 + 1) : A))
      + y * ((q + 2 : ℕ) : A) + 1 + y ^ (q + 2) := by
  rw [add_pow, Finset.sum_range_succ, Finset.sum_range_succ', Finset.sum_range_succ']
  simp only [one_pow, mul_one, pow_zero, one_mul, Nat.choose_zero_right, Nat.choose_one_right,
    Nat.choose_self, Nat.cast_one, zero_add, pow_one]

theorem co_norm_choose {K : Type} [NontriviallyNormedField K] [IsUltrametricDist K] {p : ℕ}
    (hp : p.Prime) {k : ℕ} (hk : k ≠ 0) (hkp : k < p) : ‖((p.choose k : ℕ) : K)‖ ≤ ‖(p : K)‖ := by
  obtain ⟨m, hm⟩ := hp.dvd_choose_self hk hkp
  rw [hm, Nat.cast_mul, norm_mul]
  have h1 : ‖(m : K)‖ ≤ 1 := (isUltrametricDist_iff_forall_norm_natCast_le_one.mp inferInstance) m
  calc ‖(p : K)‖ * ‖(m : K)‖ ≤ ‖(p : K)‖ * 1 := by gcongr
    _ = _ := mul_one _

variable (p : ℕ) [Fact p.Prime]

theorem co_Q_core {K : Type} [NontriviallyNormedField K] [IsUltrametricDist K] [CharZero K]
    {σ : Type} [Fintype σ] (β : K) (z : MvPowerSeries σ K) (hp : ‖(p : K)‖ ≤ ‖β‖ ^ (p - 1))
    (hb : ‖β‖ < 1) (hz : IsInUnitTateAlgebra z) (hz1 : gn z ≤ 1) :
    IsInUnitTateAlgebra (ScaledPthPowerSeries p β z) ∧ gn (ScaledPthPowerSeries p β z - (z ^ p + C ((p : K) / β ^ (p - 1)) * z)) < 1 := by
  have hpr : p.Prime := Fact.out
  obtain ⟨q, rfl⟩ : ∃ q, p = q + 2 := ⟨p - 2, by have := hpr.two_le; omega⟩
  have hq1 : q + 2 - 1 = q + 1 := by omega
  rw [hq1] at hp ⊢
  have hp0 : (0 : ℝ) < ‖((q + 2 : ℕ) : K)‖ := norm_pos_iff.mpr (Nat.cast_ne_zero.mpr (by omega))
  have hβ : β ≠ 0 := by
    rintro rfl
    rw [norm_zero, zero_pow (by omega)] at hp
    linarith
  have hr : 0 < ‖β‖ := norm_pos_iff.mpr hβ
  have hRs : IsInUnitTateAlgebra (ScaledPthPowerSeries (q + 2) β z) :=
    (isInUnitTateAlgebra_C _).mul (((isInUnitTateAlgebra_one.add ((isInUnitTateAlgebra_C _).mul hz)).pow _).sub isInUnitTateAlgebra_one)
  refine ⟨hRs, ?_⟩
  have hid : ScaledPthPowerSeries (q + 2) β z - (z ^ (q + 2) + C (((q + 2 : ℕ) : K) / β ^ (q + 1)) * z) =
      ∑ j ∈ Finset.range q, C ((β ^ (q + 2))⁻¹ * β ^ (j + 1 + 1) *
        ((q + 2).choose (j + 1 + 1) : K)) * z ^ (j + 1 + 1) := by
    have h3 : C ((β ^ (q + 2))⁻¹) * (∑ j ∈ Finset.range q, (C β * z) ^ (j + 1 + 1) *
        (((q + 2).choose (j + 1 + 1) : ℕ) : MvPowerSeries σ K)) =
        ∑ j ∈ Finset.range q, C ((β ^ (q + 2))⁻¹ * β ^ (j + 1 + 1) *
          ((q + 2).choose (j + 1 + 1) : K)) * z ^ (j + 1 + 1) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [← map_natCast (C : K →+* MvPowerSeries σ K)]
      simp only [map_mul, map_pow]
      ring
    have h1 : C ((β ^ (q + 2))⁻¹) * (C β * z) ^ (q + 2) = z ^ (q + 2) := by
      rw [mul_pow, ← mul_assoc, ← map_pow, ← map_mul, inv_mul_cancel₀ (pow_ne_zero _ hβ), map_one,
        one_mul]
    have hυ : (β ^ (q + 2))⁻¹ * β * ((q + 2 : ℕ) : K) = ((q + 2 : ℕ) : K) / β ^ (q + 1) := by
      field_simp
      ring
    have h2 : C ((β ^ (q + 2))⁻¹) * (C β * z * (((q + 2 : ℕ) : ℕ) : MvPowerSeries σ K)) =
        C (((q + 2 : ℕ) : K) / β ^ (q + 1)) * z := by
      rw [← map_natCast (C : K →+* MvPowerSeries σ K), ← hυ]
      simp only [map_mul]
      ring
    unfold ScaledPthPowerSeries
    rw [add_comm (1 : MvPowerSeries σ K) (C β * z), co_binom]
    linear_combination h3 + h2 + h1
  rw [hid]
  refine lt_of_le_of_lt (gaussNorm_sum_le _ (norm_nonneg β) (fun j hj => ⟨(isInUnitTateAlgebra_C _).mul (hz.pow _), ?_⟩)) hb
  have hj' : j < q := Finset.mem_range.mp hj
  have hz2 : gn (z ^ (j + 1 + 1)) ≤ 1 := by
    rw [gaussNorm_pow₂ hz]; exact pow_le_one₀ (gaussNorm_nonneg₂ z) hz1
  have hch : ‖(((q + 2).choose (j + 1 + 1) : ℕ) : K)‖ ≤ ‖β‖ ^ (q + 1) :=
    (co_norm_choose hpr (by omega) (by omega)).trans hp
  calc gn (C ((β ^ (q + 2))⁻¹ * β ^ (j + 1 + 1) * ((q + 2).choose (j + 1 + 1) : K)) *
        z ^ (j + 1 + 1))
      = ‖(β ^ (q + 2))⁻¹ * β ^ (j + 1 + 1) * ((q + 2).choose (j + 1 + 1) : K)‖ *
          gn (z ^ (j + 1 + 1)) := gaussNorm_C_mul _ _
    _ ≤ ‖(β ^ (q + 2))⁻¹ * β ^ (j + 1 + 1) * ((q + 2).choose (j + 1 + 1) : K)‖ * 1 := by gcongr
    _ = (‖β‖ ^ (q + 2))⁻¹ * ‖β‖ ^ (j + 1 + 1) * ‖(((q + 2).choose (j + 1 + 1) : ℕ) : K)‖ := by
        rw [mul_one, norm_mul, norm_mul, norm_inv, norm_pow, norm_pow]
    _ ≤ (‖β‖ ^ (q + 2))⁻¹ * ‖β‖ ^ (j + 1 + 1) * ‖β‖ ^ (q + 1) := by gcongr
    _ = ‖β‖ ^ (j + 1) := by field_simp; ring
    _ ≤ ‖β‖ := pow_le_of_le_one (norm_nonneg _) hb.le (by omega)

theorem co_Q : AdditivePolynomialReduction p := by
  intro K _ _ _ σ _ β z hp hb hz hz1
  exact co_Q_core p β z hp hb hz hz1

end

end AbsoluteGrothendieck.UltrametricPolydiscs
