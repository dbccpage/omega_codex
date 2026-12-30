import Mathlib
import Gln.AnabelianGeometry.Foundations.RigidGeometry.RootInDisc.PowerSeriesNorm
noncomputable section
open Classical Filter PowerSeries
namespace PadicSections.G.LocalCurveModels

section B
variable {S K : Type} [NormedCommRing S] [NormedCommRing K] (L : Lr 0 S K)

theorem hasBoundedCoeffs_sub {φ ψ : PowerSeries S} (h1 : HasBoundedCoeffs φ) (h2 : HasBoundedCoeffs ψ) :
    HasBoundedCoeffs (φ - ψ) := by
  obtain ⟨M, hM⟩ := h1; obtain ⟨N, hN⟩ := h2
  exact ⟨M + N, fun n => by rw [map_sub]; exact (norm_sub_le _ _).trans (add_le_add (hM n) (hN n))⟩

theorem laurentOfPowerSeries_sub {φ ψ : PowerSeries S} (h1 : HasBoundedCoeffs φ) (h2 : HasBoundedCoeffs ψ) :
    LaurentOfPowerSeries L (φ - ψ) = LaurentOfPowerSeries L φ - LaurentOfPowerSeries L ψ := by
  apply ext_of_coeff_eq L
  rw [map_sub, coeff_laurentOfPowerSeries L h1, coeff_laurentOfPowerSeries L h2, coeff_laurentOfPowerSeries L (hasBoundedCoeffs_sub h1 h2)]
  funext j i; simp only [PowerSeriesDiscCoeffs, Pi.sub_apply, map_sub]; split_ifs <;> simp

theorem hasBoundedCoeffs_C (s : S) : HasBoundedCoeffs (C s) :=
  ⟨‖s‖, fun n => by rw [coeff_C]; split_ifs <;> simp⟩

theorem laurentOfPowerSeries_C (s : S) : LaurentOfPowerSeries L (C s) = L.c s := by
  apply ext_of_coeff_eq L
  rw [coeff_laurentOfPowerSeries L (hasBoundedCoeffs_C s)]
  funext j i; rw [L.cs]; simp only [PowerSeriesDiscCoeffs, coeff_C]
  by_cases hi : 0 ≤ i
  · have : i.toNat = 0 ↔ i = 0 := by omega
    simp [hi, this]
  · simp [hi, show i ≠ 0 by omega]

theorem laurentOfPowerSeries_one : LaurentOfPowerSeries L (1 : PowerSeries S) = 1 := by
  rw [show (1 : PowerSeries S) = C 1 by simp, laurentOfPowerSeries_C, map_one]

theorem hasBoundedCoeffs_X : HasBoundedCoeffs (X : PowerSeries S) :=
  ⟨‖(1 : S)‖, fun n => by rw [coeff_X]; split_ifs <;> simp⟩

theorem laurentOfPowerSeries_X : LaurentOfPowerSeries L (X : PowerSeries S) = DiscCoordinate₃ L := by
  unfold LaurentOfPowerSeries DiscCoordinate₃
  congr 1
  funext j i
  simp only [PowerSeriesDiscCoeffs, coeff_X]
  by_cases hi : 0 ≤ i
  · have : i.toNat = 1 ↔ i = 1 := by omega
    simp [hi, this]
  · simp [hi, show i ≠ 1 by omega]

theorem hasBoundedCoeffs_mul (hu : IsUltrametricDist S) {φ ψ : PowerSeries S} (h1 : HasBoundedCoeffs φ) (h2 : HasBoundedCoeffs ψ) :
    HasBoundedCoeffs (φ * ψ) := by
  obtain ⟨M, hM⟩ := h1; obtain ⟨N, hN⟩ := h2
  refine ⟨max M 0 * max N 0, fun n => ?_⟩
  rw [coeff_mul]
  refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg
    (mul_nonneg (le_max_right _ _) (le_max_right _ _)) (fun x _ => ?_)
  exact (norm_mul_le _ _).trans (mul_le_mul ((hM _).trans (le_max_left _ _)) ((hN _).trans (le_max_left _ _))
    (norm_nonneg _) (le_max_right _ _))

theorem laurentOfPowerSeries_mul {φ ψ : PowerSeries S} (h1 : HasBoundedCoeffs φ) (h2 : HasBoundedCoeffs ψ) :
    LaurentOfPowerSeries L (φ * ψ) = LaurentOfPowerSeries L φ * LaurentOfPowerSeries L ψ := by
  apply ext_of_coeff_eq L
  funext j n
  obtain rfl : j = 0 := Subsingleton.elim (α := Fin 1) j 0
  have hs := L.mu (LaurentOfPowerSeries L φ) (LaurentOfPowerSeries L ψ) 0 n
  rw [coeff_laurentOfPowerSeries L h1, coeff_laurentOfPowerSeries L h2] at hs
  rw [coeff_laurentOfPowerSeries L (hasBoundedCoeffs_mul L.ul.1 h1 h2)]
  refine HasSum.unique ?_ hs
  rcases lt_or_ge n 0 with hn | hn
  · have hf : (fun i => PowerSeriesDiscCoeffs φ 0 i * PowerSeriesDiscCoeffs ψ 0 (n - i)) = fun _ => 0 := by
      funext i; unfold PowerSeriesDiscCoeffs
      by_cases hi : 0 ≤ i
      · rw [if_pos hi, if_neg (show ¬ 0 ≤ n - i by omega), mul_zero]
      · simp [hi]
    rw [hf]; simp only [PowerSeriesDiscCoeffs, if_neg (not_le.2 hn)]; exact hasSum_zero
  · obtain ⟨m, rfl⟩ := Int.eq_ofNat_of_zero_le hn
    have hz : ∀ i ∉ (Finset.range (m + 1)).image (fun k : ℕ => (k : ℤ)),
        PowerSeriesDiscCoeffs φ 0 i * PowerSeriesDiscCoeffs ψ 0 ((m : ℤ) - i) = 0 := by
      intro i hi
      simp only [Finset.mem_image, Finset.mem_range, not_exists, not_and] at hi
      unfold PowerSeriesDiscCoeffs
      by_cases h0 : 0 ≤ i
      · have : ¬ 0 ≤ (m : ℤ) - i := by
          intro h'; exact hi i.toNat (by omega) (by omega)
        rw [if_pos h0, if_neg this, mul_zero]
      · simp [h0]
    have key : HasSum (fun i => PowerSeriesDiscCoeffs φ 0 i * PowerSeriesDiscCoeffs ψ 0 ((m : ℤ) - i))
        (∑ i ∈ (Finset.range (m + 1)).image (fun k : ℕ => (k : ℤ)),
          PowerSeriesDiscCoeffs φ 0 i * PowerSeriesDiscCoeffs ψ 0 ((m : ℤ) - i)) := hasSum_sum_of_ne_finset_zero hz
    convert key using 1
    rw [Finset.sum_image (fun a _ b _ h => by exact_mod_cast h), PowerSeriesDiscCoeffs, if_pos (by omega),
      Int.toNat_natCast, coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    refine Finset.sum_congr rfl (fun k hk => ?_)
    rw [Finset.mem_range] at hk
    simp only [PowerSeriesDiscCoeffs]
    rw [if_pos (by omega), if_pos (by omega), Int.toNat_natCast, show ((m : ℤ) - k).toNat = m - k by omega]

end B

theorem boundedSeriesUnitCriterion_holds : BoundedSeriesUnitCriterion := by
  intro S K _ _ L g hg hn h0
  have := L.ul.1
  set φ := PowerSeriesOfLaurent L g with hφ
  have hc : constantCoeff φ = L.co g 0 0 := by
    rw [← coeff_zero_eq_constantCoeff_apply, hφ, PowerSeriesOfLaurent, coeff_mk]; rfl
  have hne : constantCoeff φ ≠ 0 := by
    intro h; rw [hc] at h; rw [h, norm_zero] at h0; exact zero_ne_one h0
  have hb : ∀ n, ‖coeff n φ⁻¹‖ ≤ 1 := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      rw [coeff_inv]
      split_ifs with hn0
      · rw [norm_inv, hc, h0, inv_one]
      · rw [norm_mul, norm_neg, norm_inv, hc, h0, inv_one, one_mul]
        refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg zero_le_one (fun x hx => ?_)
        split_ifs with hlt
        · rw [norm_mul]
          have h1 : ‖coeff x.1 φ‖ ≤ 1 := by
            rw [hφ, PowerSeriesOfLaurent, coeff_mk]; exact (L.nr g 1 zero_le_one).1 hn 0 _
          exact mul_le_one₀ h1 (norm_nonneg _) (ih _ hlt)
        · simp
  have hbd : HasBoundedCoeffs φ⁻¹ := ⟨1, hb⟩
  refine ⟨LaurentOfPowerSeries L φ⁻¹, hasNoPolarPart_laurentOfPowerSeries L _ hbd, norm_laurentOfPowerSeries_le L _ hbd zero_le_one hb, ?_⟩
  conv_lhs => rw [← laurentOfPowerSeries_powerSeriesOfLaurent L hg]
  rw [← hφ, ← laurentOfPowerSeries_mul L (hasBoundedCoeffs_powerSeriesOfLaurent L g) hbd, PowerSeries.mul_inv_cancel _ hne, laurentOfPowerSeries_one]

end PadicSections.G.LocalCurveModels
