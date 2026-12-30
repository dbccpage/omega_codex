import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.LeafBundles.Example.RankOneBase

namespace AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.KummerRestrictionMaps

open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.LeafBundles.LeafBundleExample

noncomputable section

section Series

variable {Cp : Type} [Field Cp] [CharZero Cp]

def logOneAddSeries : MvPowerSeries (Fin 1) Cp :=
  fun I => if I 0 = 0 then 0 else (-1 : Cp) ^ (I 0 + 1) / (I 0 : Cp)

theorem logOneAddSeries_const : MvPowerSeries.constantCoeff (logOneAddSeries (Cp := Cp)) = 0 := by
  rw [← MvPowerSeries.coeff_zero_eq_constantCoeff_apply]
  show (logOneAddSeries : MvPowerSeries (Fin 1) Cp) 0 = 0
  simp [logOneAddSeries]

theorem logOneAddSeries_smul_const (q : Cp) :
    MvPowerSeries.constantCoeff (MvPowerSeries.C q * logOneAddSeries (Cp := Cp)) = 0 := by
  rw [map_mul, logOneAddSeries_const, mul_zero]

theorem hasSubst_L : PowerSeries.HasSubst (logOneAddSeries (Cp := Cp)) :=
  PowerSeries.HasSubst.of_constantCoeff_zero logOneAddSeries_const

def expMulLog (c : Cp) : MvPowerSeries (Fin 1) Cp :=
  PowerSeries.subst (logOneAddSeries (Cp := Cp)) (PowerSeries.rescale c (PowerSeries.exp Cp))

theorem expMulLog_add (c d : Cp) : expMulLog (c + d) = expMulLog c * expMulLog d := by
  unfold expMulLog
  rw [← PowerSeries.exp_mul_exp_eq_exp_add, ← PowerSeries.coe_substAlgHom hasSubst_L,
    map_mul]

theorem expMulLog_zero : expMulLog (0 : Cp) = 1 := by
  unfold expMulLog
  rw [PowerSeries.rescale_zero_apply, PowerSeries.constantCoeff_exp, map_one,
    ← PowerSeries.coe_substAlgHom hasSubst_L, map_one]

theorem subst_C_mul_logOneAddSeries_exp (q c : Cp) :
    PowerSeries.subst (MvPowerSeries.C q * logOneAddSeries (Cp := Cp))
      (PowerSeries.rescale c (PowerSeries.exp Cp)) = expMulLog (q * c) := by
  unfold expMulLog
  rw [mul_comm q c, PowerSeries.rescale_mul, RingHom.comp_apply,
    PowerSeries.rescale_eq_subst q,
    PowerSeries.subst_comp_subst_apply (PowerSeries.HasSubst.smul_X' q) hasSubst_L,
    ← PowerSeries.coe_substAlgHom hasSubst_L, map_smul, PowerSeries.coe_substAlgHom,
    PowerSeries.subst_X hasSubst_L, MvPowerSeries.smul_eq_C_mul]

theorem exp_coeff {ι : Type} [Subsingleton ι] [DecidableEq ι] (s : ι) (c : Cp) (I : ι →₀ ℕ) :
    MvPowerSeries.coeff I (PowerSeries.subst (MvPowerSeries.X s : MvPowerSeries ι Cp)
      (PowerSeries.rescale c (PowerSeries.exp Cp))) = c ^ (I s) / ((I s).factorial : Cp) := by
  rw [PowerSeries.coeff_subst_single, if_pos, PowerSeries.coeff_rescale, PowerSeries.coeff_exp]
  · simp [div_eq_mul_inv]
  · exact Finsupp.ext fun i => by rw [Subsingleton.elim i s]; simp

end Series

end

end AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.KummerRestrictionMaps
