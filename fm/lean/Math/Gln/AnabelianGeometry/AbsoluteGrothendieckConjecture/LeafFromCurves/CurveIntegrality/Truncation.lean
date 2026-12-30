import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.LeafFromCurves.CurveIntegrality.Basic

namespace AbsoluteGrothendieck.TiltCurvesLeaf

open AbsoluteGrothendieck.UltrametricPolydiscs AbsoluteGrothendieck.SenFunctionGaussPoints.U AbsoluteGrothendieck.SenFunctionGaussPoints.U.S1 AbsoluteGrothendieck.SenFunctionGaussPoints.U.Ty AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.GaloisActionOnSeries

noncomputable section

variable {K : Type} [NontriviallyNormedField K] [IsUltrametricDist K] [CharZero K]

theorem cl_subst_L {τ : Type} {g : ℕ} {z : Fin g → MvPowerSeries τ K}
    (hz : ∀ k, MvPowerSeries.constantCoeff (z k) = 0) (F : Fin g → PowerSeries K) :
    MvPowerSeries.subst z (cl_L F) = ∑ k : Fin g, PowerSeries.subst (z k) (F k) := by
  have hs : MvPowerSeries.HasSubst z := MvPowerSeries.hasSubst_of_constantCoeff_zero hz
  rw [cl_L, ← MvPowerSeries.coe_substAlgHom hs, map_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [MvPowerSeries.coe_substAlgHom hs]
  simp only [PowerSeries.subst_def]
  rw [MvPowerSeries.subst_comp_subst_apply (MvPowerSeries.hasSubst_of_constantCoeff_zero fun _ =>
    MvPowerSeries.constantCoeff_X k) hs]
  simp only [MvPowerSeries.subst_X hs]

theorem cl_pow_sub_dvd {a a' : PowerSeries K} (ha : PowerSeries.constantCoeff a = 0)
    (ha' : PowerSeries.constantCoeff a' = 0) {n : ℕ} (hn : PowerSeries.X ^ n ∣ a - a') (d : ℕ) :
    PowerSeries.X ^ (n + (d - 1)) ∣ a ^ d - a' ^ d := by
  have hXa : PowerSeries.X ∣ a := PowerSeries.X_dvd_iff.mpr ha
  have hXa' : PowerSeries.X ∣ a' := PowerSeries.X_dvd_iff.mpr ha'
  rcases d with _ | d
  · simp
  · rw [← geom_sum₂_mul, Nat.add_sub_cancel, add_comm n d, pow_add]
    refine mul_dvd_mul (Finset.dvd_sum fun i hi => ?_) hn
    have hi' := Finset.mem_range.mp hi
    have e : (PowerSeries.X : PowerSeries K) ^ d = PowerSeries.X ^ i * PowerSeries.X ^ (d + 1 - 1 - i) := by
      rw [← pow_add]; congr 1; omega
    rw [e]
    exact mul_dvd_mul (pow_dvd_pow_of_dvd hXa i) (pow_dvd_pow_of_dvd hXa' _)

theorem cl_coeff_subst_eq {a a' : PowerSeries K} (ha : PowerSeries.constantCoeff a = 0)
    (ha' : PowerSeries.constantCoeff a' = 0) {n : ℕ} (hn : PowerSeries.X ^ n ∣ a - a')
    (f : PowerSeries K) {m : ℕ} (hm : m < n) :
    PowerSeries.coeff m (f.subst a) = PowerSeries.coeff m (f.subst a') := by
  rw [PowerSeries.coeff_subst' (PowerSeries.HasSubst.of_constantCoeff_zero' ha),
    PowerSeries.coeff_subst' (PowerSeries.HasSubst.of_constantCoeff_zero' ha')]
  refine finsum_congr fun d => ?_
  congr 1
  have h := PowerSeries.X_pow_dvd_iff.mp ((pow_dvd_pow PowerSeries.X
    (Nat.le_add_right n (d - 1))).trans (cl_pow_sub_dvd ha ha' hn d)) m hm
  rw [map_sub] at h
  exact sub_eq_zero.mp h

theorem cl_coeff_subst_sub {a a' : PowerSeries K} (ha : PowerSeries.constantCoeff a = 0)
    (ha' : PowerSeries.constantCoeff a' = 0) {n : ℕ}
    (hn : PowerSeries.X ^ n ∣ a - a') (f : PowerSeries K) :
    PowerSeries.coeff n (f.subst a) - PowerSeries.coeff n (f.subst a') =
      PowerSeries.coeff 1 f * (PowerSeries.coeff n a - PowerSeries.coeff n a') := by
  have hs := PowerSeries.HasSubst.of_constantCoeff_zero' ha
  have hs' := PowerSeries.HasSubst.of_constantCoeff_zero' ha'
  rw [PowerSeries.coeff_subst' hs, PowerSeries.coeff_subst' hs',
    ← finsum_sub_distrib (PowerSeries.coeff_subst_finite' hs f n)
      (PowerSeries.coeff_subst_finite' hs' f n), finsum_eq_single _ 1]
  · simp [smul_eq_mul, mul_sub]
  · intro d hd
    rw [← smul_sub]
    rcases d with _ | _ | d
    · simp
    · exact absurd rfl hd
    · have h := PowerSeries.X_pow_dvd_iff.mp ((pow_dvd_pow PowerSeries.X
        (by omega : n + 1 ≤ n + (d + 2 - 1))).trans (cl_pow_sub_dvd ha ha' hn (d + 2))) n
        (by omega)
      rw [map_sub] at h
      rw [h, smul_zero]

end

end AbsoluteGrothendieck.TiltCurvesLeaf
