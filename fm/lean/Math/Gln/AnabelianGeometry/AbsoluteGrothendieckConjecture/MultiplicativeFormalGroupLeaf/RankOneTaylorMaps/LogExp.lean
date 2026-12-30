import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.MultiplicativeFormalGroupLeaf.RankOneTaylorMaps.TaylorFormula
import Gln.ForMathlib.Compatibility.MemLp

namespace AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.RankOneTaylorMaps

open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.KummerRestrictionMaps PowerSeries

noncomputable section

variable {Cp : Type} [Field Cp] [CharZero Cp]

theorem log_subst_rescale_exp_sub_one (c : Cp) :
    (log Cp).subst (rescale c (exp Cp) - 1) = C c * X := by
  have hu0 : constantCoeff (rescale c (exp Cp) - 1) = 0 := by
    rw [map_sub, map_one, ← coeff_zero_eq_constantCoeff_apply, coeff_rescale, coeff_exp]
    simp
  have hu : HasSubst (rescale c (exp Cp) - 1) := HasSubst.of_constantCoeff_zero' hu0
  have hd : rescale c (exp Cp) * (derivative (R := Cp) (by first | exact ((log Cp)) | apply ((log Cp)) | (unfold MvPolynomial.coeff at *; exact ((log Cp))))).subst (rescale c (exp Cp) - 1) = 1 := by
    have h := congrArg (substAlgHom hu) (one_add_X_mul_dlog (Cp := Cp))
    rw [map_mul, map_add, map_one, coe_substAlgHom, subst_X hu,
      add_sub_cancel] at h
    exact h
  apply derivative.ext
  · rw [derivative_subst hu, map_sub, Derivation.map_one_eq_zero, sub_zero, deriv_rescale_exp,
      Derivation.leibniz, derivative_C, derivative_X, smul_zero, add_zero, smul_eq_mul, mul_one]
    linear_combination (C c) * hd
  · have h0 := constantCoeff_subst_eq_zero hu0 _ (constantCoeff_log (A := Cp))
    refine (show constantCoeff ((log Cp).subst (rescale c (exp Cp) - 1)) = 0 from h0).trans ?_
    simp

theorem scaledLog_subst_expDivSubOne (q : Cp) (hq : q ≠ 0) :
    MvPowerSeries.subst (fun _ : Fin 1 => expDivSubOne q)
      (MvPowerSeries.C q * (logOneAddSeries : MvPowerSeries (Fin 1) Cp)) = MvPowerSeries.X 0 := by
  have hv := hasSubst_v q
  have hu0 : constantCoeff (rescale q⁻¹ (exp Cp) - 1) = 0 := by
    rw [map_sub, map_one, ← coeff_zero_eq_constantCoeff_apply, coeff_rescale, coeff_exp]
    simp
  have hu : HasSubst (rescale q⁻¹ (exp Cp) - 1) := HasSubst.of_constantCoeff_zero' hu0
  have hX : HasSubst (MvPowerSeries.X (0 : Fin 1) : MvPowerSeries (Fin 1) Cp) := HasSubst.X 0
  have hvE : expDivSubOne q =
      PowerSeries.subst (MvPowerSeries.X (0 : Fin 1)) (rescale q⁻¹ (exp Cp) - 1) := by
    rw [expDivSubOne, expScaledSeriesOneVar_eq, PowerSeries.subst_sub hX, ← map_one (PowerSeries.C (R := Cp)),
      PowerSeries.subst_C, map_one]
  rw [MvPowerSeries.subst_mul hv, MvPowerSeries.subst_C, logOneAddSeries_eq, PowerSeries.subst_def,
    MvPowerSeries.subst_comp_subst_apply (HasSubst.X (0 : Fin 1)).const hv]
  simp only [MvPowerSeries.subst_X hv]
  rw [← PowerSeries.subst_def, hvE, ← PowerSeries.subst_comp_subst_apply hu hX, log_subst_rescale_exp_sub_one,
    PowerSeries.subst_mul hX, PowerSeries.subst_C, PowerSeries.subst_X hX, ← mul_assoc, ← map_mul,
    mul_inv_cancel₀ hq, map_one, one_mul]

theorem scaledLogTaylorFormula_holds₂ (p : ℕ) (hp : (p : Cp) ≠ 0) : scaledLogTaylorFormula p Cp :=
  scaledLogTaylorFormula_of p hp fun _ => scaledLog_subst_expDivSubOne _ (pow_ne_zero _ hp)

end

end AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.RankOneTaylorMaps
