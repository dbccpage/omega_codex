import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenDataSplitting.RestrictionSplitting.RestrictionSubstitution

namespace AbsoluteGrothendieck.W71.Ti
open AbsoluteGrothendieck.L0 AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.SenModuleBundle.Stmt AbsoluteGrothendieck.PadicPeriodAnalysis.LeafBundleTheorem
noncomputable section

variable {p : ℕ} [Fact p.Prime] {Cp : Type} [NontriviallyNormedField Cp]
    [IsUltrametricDist Cp] [CompleteSpace Cp] [IsAlgClosed Cp] [CharZero Cp]
    {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [MulSemiringAction G Cp]
    {S : W4Base p Cp G} {L : LeafData S} (Y : leafFunctionData S L)

theorem be_nsmul₂ (k : ℕ) (a : padicRationalSpace p S.h) : S.be (k • a) = (k : Cp) * S.be a := by
  unfold W4Base.be
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [map_nsmul, nsmul_eq_mul]
  ring

theorem padic_prime_pow_ne_zero₂ (n : ℕ) : ((p : ℚ_[p]) ^ n) ≠ 0 :=
  pow_ne_zero _ (Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero)

theorem pow_mul_be_inv_pow_smul (n : ℕ) (a : padicRationalSpace p S.h) : (p : Cp) ^ n * S.be (((p : ℚ_[p]) ^ n)⁻¹ • a) = S.be a := by
  have h : ((p ^ n : ℕ)) • (((p : ℚ_[p]) ^ n)⁻¹ • a) = a := by
    rw [← Nat.cast_smul_eq_nsmul ℚ_[p], smul_smul, Nat.cast_pow, mul_inv_cancel₀ (padic_prime_pow_ne_zero₂ n), one_smul]
  conv_rhs => rw [← h]
  rw [be_nsmul₂, Nat.cast_pow]

theorem subst_curve_sF (n : ℕ) (hn : L.n0 ≤ n) : MvPowerSeries.subst (levelCurve₂ Y n) Y.sF = PowerSeries.X := by
  rw [← curveRestriction_jt_eq_subst Y n hn _ (Y.leafCoord_mem _ (Y.rho_mem n)), Y.levelRestriction_leafCoord n hn, exponentialCurveRestriction_mono_apply, restriction_be_zero, mul_zero, expSeries_zero₅,
    one_mul, map_mul, r0_C, r0_X0, map_mul, powerSeries_rescale_C₂, PowerSeries.rescale_X, ← mul_assoc,
    ← map_mul, inv_mul_cancel₀ (pow_ne_zero _ (Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero)), map_one,
    one_mul]

theorem subst_curve_uF (n : ℕ) (hn : L.n0 ≤ n) (l : Fin S.e) : MvPowerSeries.subst (levelCurve₂ Y n) (Y.uF l) = 0 := by
  rw [← curveRestriction_jt_eq_subst Y n hn _ (Y.leafFunctionMem _ (Y.rho_mem n) l), Y.levelRestriction_transverseCoord n hn, exponentialCurveRestriction_mono_apply, map_mul, curveRestriction_X_succ,
    mul_zero, map_zero, mul_zero]

theorem toV_lat (a : Fin S.h → ℤ_[p]) : toV p a ∈ S.lat 0 := by
  show ∀ i, ‖toV p a i‖ ≤ (p : ℝ) ^ 0
  intro i
  rw [pow_zero]
  exact PadicInt.norm_le_one (a i)

theorem subst_curve_ua (n : ℕ) (hn : L.n0 ≤ n) (a : padicRationalSpace p S.h) (ha : a ∈ S.lat 0) :
    MvPowerSeries.subst (levelCurve₂ Y n) (Y.ua a) = es (S.be a) := by
  rw [← curveRestriction_jt_eq_subst Y n hn _ (ua_mem_tateAlgebraEqualRadius (Y.rho_mem n) ha), Y.levelRestriction_unit n hn a ha, exponentialCurveRestriction_mono_apply]
  have h1 : ((p : ℚ_[p]) ^ n)⁻¹ = (((p : ℚ_[p]) ^ n))⁻¹ := rfl
  rw [pow_mul_be_inv_pow_smul, map_one, map_one, mul_one]

end
end AbsoluteGrothendieck.W71.Ti
