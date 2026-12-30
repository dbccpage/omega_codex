import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.LeafFromCurves.CurveIntegrality.Basic

namespace AbsoluteGrothendieck.TiltCurvesLeaf

open AbsoluteGrothendieck.UltrametricPolydiscs AbsoluteGrothendieck.SenFunctionGaussPoints.U AbsoluteGrothendieck.SenFunctionGaussPoints.U.S1 AbsoluteGrothendieck.SenFunctionGaussPoints.U.Ty AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.GaloisActionOnSeries

noncomputable section

variable {K : Type} [NontriviallyNormedField K] [IsUltrametricDist K] [CharZero K]

theorem cl_const_smul {σ : Type} (x : K) {G : MvPowerSeries σ K}
    (hG : MvPowerSeries.constantCoeff G = 0) : MvPowerSeries.constantCoeff (x • G) = 0 := by
  rw [MvPowerSeries.smul_eq_C_mul, map_mul, hG, mul_zero]

theorem formalExp_natCast_smul {σ : Type} {G : MvPowerSeries σ K} (hG : MvPowerSeries.constantCoeff G = 0)
    (n : ℕ) : formalExp ((n : K) • G) = formalExp G ^ n := by
  induction n with
  | zero => simp [cleanQuotient_lemma8]
  | succ n ih =>
    rw [Nat.cast_succ, add_smul, one_smul, cleanQuotient_lemma3 (cl_const_smul _ hG) hG, ih, pow_succ]

theorem coeff_exp_smul_eq_sum {G : PowerSeries K} (hG : PowerSeries.constantCoeff G = 0) (x : K)
    (m : ℕ) : PowerSeries.coeff m (ex1 (x • G)) = ∑ d ∈ Finset.range (m + 1),
      algebraMap ℚ K (1 / d.factorial) * (x ^ d * PowerSeries.coeff m (G ^ d)) := by
  have h0 : PowerSeries.constantCoeff (x • G) = 0 := cl_const_smul x hG
  have hs : PowerSeries.HasSubst (x • G) := PowerSeries.HasSubst.of_constantCoeff_zero' h0
  rw [ex1, PowerSeries.coeff_subst' hs, finsum_eq_sum_of_support_subset _ (s := Finset.range (m + 1))]
  · refine Finset.sum_congr rfl fun d _ => ?_
    simp only [PowerSeries.coeff_exp, smul_pow, map_smul, smul_eq_mul]
  · intro d hd
    rw [Function.mem_support] at hd
    rw [Finset.coe_range, Set.mem_Iio]
    by_contra hlt
    apply hd
    have hX : PowerSeries.X ∣ x • G := PowerSeries.X_dvd_iff.mpr h0
    rw [PowerSeries.X_pow_dvd_iff.mp (pow_dvd_pow_of_dvd hX d) m (by omega), smul_zero]

variable (p : ℕ) [Fact p.Prime]

theorem hasIntegralCoeffs_exp_padicInt_smul (zp : ℚ_[p] →+* K) (hzp : ∀ x : ℚ_[p], ‖zp x‖ = ‖x‖) {G : PowerSeries K}
    (hG : PowerSeries.constantCoeff G = 0) (hI : HasIntegralCoeffs₄ (ex1 G)) (a : ℤ_[p]) :
    HasIntegralCoeffs₄ (ex1 (zp (a : ℚ_[p]) • G)) := by
  intro m
  have hcont : Continuous fun b : ℤ_[p] => zp (b : ℚ_[p]) :=
    (AddMonoidHomClass.isometry_of_norm zp hzp).continuous.comp continuous_subtype_val
  refine DenseRange.induction_on
    (p := fun b : ℤ_[p] => ‖PowerSeries.coeff m (ex1 (zp (b : ℚ_[p]) • G))‖ ≤ 1)
    PadicInt.denseRange_natCast a ?_ ?_
  · have hc : Continuous fun b : ℤ_[p] => PowerSeries.coeff m (ex1 (zp (b : ℚ_[p]) • G)) := by
      simp_rw [coeff_exp_smul_eq_sum hG]
      exact continuous_finsetSum _ fun d _ =>
        continuous_const.mul ((hcont.pow d).mul continuous_const)
    exact isClosed_le (continuous_norm.comp hc) continuous_const
  · intro n
    have e : zp ((n : ℤ_[p]) : ℚ_[p]) = (n : K) := by simp
    have e2 : ex1 ((n : K) • G) = ex1 G ^ n := formalExp_natCast_smul hG n
    show ‖PowerSeries.coeff m (ex1 (zp ((n : ℤ_[p]) : ℚ_[p]) • G))‖ ≤ 1
    rw [e, e2]
    exact (hasIntegralCoeffs_iff_mem_integralSeriesSubring _).mpr (Subring.pow_mem _ ((hasIntegralCoeffs_iff_mem_integralSeriesSubring _).mp hI) n) m

theorem hasIntegralCoeffs_exp_sum_padicInt_smul (zp : ℚ_[p] →+* K) (hzp : ∀ x : ℚ_[p], ‖zp x‖ = ‖x‖) {h : ℕ}
    {G : Fin h → PowerSeries K} (hG : ∀ l, PowerSeries.constantCoeff (G l) = 0)
    (hI : ∀ l, HasIntegralCoeffs₄ (ex1 (G l))) (a : Fin h → ℤ_[p]) :
    HasIntegralCoeffs₄ (ex1 (∑ l : Fin h, zp (a l : ℚ_[p]) • G l)) := by
  have e : ex1 (∑ l : Fin h, zp (a l : ℚ_[p]) • G l) =
      ∏ l : Fin h, ex1 (zp (a l : ℚ_[p]) • G l) :=
    formalExp_sum (σ := Unit) _ _ fun l => cl_const_smul _ (hG l)
  rw [e, hasIntegralCoeffs_iff_mem_integralSeriesSubring]
  exact Subring.prod_mem _ fun l _ => (hasIntegralCoeffs_iff_mem_integralSeriesSubring _).mp (hasIntegralCoeffs_exp_padicInt_smul p zp hzp (hG l) (hI l) (a l))

end

end AbsoluteGrothendieck.TiltCurvesLeaf
