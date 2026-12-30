import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.MultiplicativeFormalGroupLeaf.RankOneTaylorMaps.RestrictionCompatibility

namespace AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.RankOneTaylorMaps

open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.KummerRestrictionMaps AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Cauchy MvPowerSeries

noncomputable section

variable (p : ℕ) {Cp : Type} [Field Cp] [CharZero Cp]

theorem scaledLogSubst_zero_ex (c : Cp) : scaledLogSubst p 0 (expScaledSeriesOneVar c) = expMulLog c := by
  rw [scaledLogSubst_apply]
  exact (expScaledSeriesOneVar_subst ((p : Cp) ^ 0) c).trans (by rw [pow_zero, one_mul])

theorem scaledLogSubst_C (n : ℕ) (r : Cp) : scaledLogSubst p n (C r) = C r := by
  rw [scaledLogSubst_apply, subst_C]

theorem expMulLog_addition_formula_of_taylor_formula
    (hS0 : ∀ g : MvPowerSeries (Fin 1) Cp, hasseMulTaylor (scaledLogSubst p 0 g) =
      subst (fun _ : Fin 1 => map (C : Cp →+* MvPowerSeries (Fin 1) Cp) (C ((p : Cp) ^ 0) * logOneAddSeries))
        (map (scaledLogSubst p 0) (addTaylor g)))
    (c : Cp) :
    hasseMulTaylor (expMulLog c) = C (expMulLog c) * map (C : Cp →+* MvPowerSeries (Fin 1) Cp) (expMulLog c) := by
  have hs : HasSubst (fun _ : Fin 1 => C ((p : Cp) ^ 0) * (logOneAddSeries : MvPowerSeries (Fin 1) Cp)) :=
    hasSubst_of_constantCoeff_zero fun _ => logOneAddSeries_smul_const _
  have hks : (scaledLogSubst p 0).comp (C : Cp →+* MvPowerSeries (Fin 1) Cp) = C :=
    RingHom.ext fun r => scaledLogSubst_C p 0 r
  have h2 := map_subst hs (h := (C : Cp →+* MvPowerSeries (Fin 1) Cp)) (expScaledSeriesOneVar c)
  rw [expScaledSeriesOneVar_subst, pow_zero, one_mul] at h2
  conv_lhs => rw [← scaledLogSubst_zero_ex p c, hS0, addTaylor_ex,
    map_mul (map (scaledLogSubst p 0)) (C (expScaledSeriesOneVar c)) (map C (expScaledSeriesOneVar c)), map_C, map_map, hks,
    subst_mul (hs.map _), subst_C, scaledLogSubst_zero_ex p c]
  rw [h2, pow_zero]

def scaledLogTaylorFormula (Cp : Type) [Field Cp] [CharZero Cp] : Prop :=
  ∀ (n : ℕ) (g : MvPowerSeries (Fin 1) Cp), hasseMulTaylor (scaledLogSubst p n g) =
    subst (fun _ : Fin 1 => map (C : Cp →+* MvPowerSeries (Fin 1) Cp) (C ((p : Cp) ^ n) * logOneAddSeries))
      (map (scaledLogSubst p n) (addTaylor g))

end

end AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.RankOneTaylorMaps
