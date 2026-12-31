import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenDataSplitting.SenOperatorJets.ActionInCoordinates
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenDataSplitting.JetStatements
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.OpenGroupSplitting.WeightOneOccurrence.TateVanishing

namespace AbsoluteGrothendieck.W71.Sn
open AbsoluteGrothendieck.L0 AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.GaussPointSenTheory.Stmt AbsoluteGrothendieck.GaussPointSenTheory.SenOperator AbsoluteGrothendieck.SenSplittingMarkedGroup.O
  AbsoluteGrothendieck.SenSplittingMarkedGroup MvPowerSeries
noncomputable section
variable {p : ℕ} [Fact p.Prime]

theorem functionJets_subst_C_mul {h : ℕ} {Y : Fin h → padicComplexPowerSeries p h} (hY : HasSubst Y) (x : ℂ_[p]) (g : padicComplexPowerSeries p h) :
    subst Y (C x * g) = C x * subst Y g := by
  rw [← coe_substAlgHom hY, map_mul, coe_substAlgHom, subst_C]

theorem function_jets_eigenvalue_of_pure_weight : AbsoluteGrothendieck.W71.EulerEigenvalueOnFunctionJets p := by
  intro hp3 d e act c up hHT H f w k hH hsg t u hL I hI
  have hY := hasSubst_append_of_logId hHT hL
  set g := subst (inverseExpCoordinates (p := p) c up) f with hgdef
  have hfg : f = subst (Fin.append t u) g := (subst_append_subst_inverseExpCoordinates hHT hL f).symm
  have hback : ∀ D : padicComplexPowerSeries p (d + 1 + e), mvSeriesVanishesToOrder k (subst (Fin.append t u) D) → mvSeriesVanishesToOrder k D := by
    intro D hD
    rw [← subst_inverseExpCoordinates_subst_append hHT hL D]
    exact mvSeriesVanishesToOrder_subst k (fun i => constantCoeff_inverseExpCoordinates i) _ hD
  have hHo : IsOpen ((H ⊓ act.G : Subgroup (padicInertiaSubgroup p)) : Set (padicInertiaSubgroup p)) := by
    rw [Subgroup.coe_inf]; exact hH.inter act.G_open
  have hg : ∀ α, multiIndexTotalDegree α ≤ k → (thetaDegree α : ℤ) ≠ w → coeff α g = 0 := by
    intro α hα hne
    refine AbsoluteGrothendieck.SenSplittingMarkedGroup.WeightOneOccurrence.tateTwistNoInvariants_holds (by omega) (H ⊓ act.G) ((thetaDegree α : ℤ) - w) (coeff α g) hHo
      (sub_ne_zero.mpr hne) ?_
    intro σ hσ
    set x : ℂ_[p] := (rankOneBaseCp p).ι (inertiaCyclotomicCharVal p σ) with hx
    have hx0 : x ≠ 0 := by
      have := AbsoluteGrothendieck.FreeProPHodgeTateWeights.chiPow_ne (p := p) σ 1
      rwa [AbsoluteGrothendieck.FreeProPHodgeTateWeights.chiPow_eq, zpow_one] at this
    set D := rescale (coordinateWeights (e := e) x) (MvPowerSeries.map (MulSemiringAction.toRingHom (padicInertiaSubgroup p) ℂ_[p] σ) g) -
      C (x ^ w) * g with hDdef
    have hD : subst (Fin.append t u) D = semilinearSeriesAction₂ p act σ f - C (x ^ w) * f := by
      rw [hDdef, subst_sub hY, functionJets_subst_C_mul hY, ← seriesAction_subst_append_coordinates hHT hL σ hσ.2, ← hfg]
    have hZ : mvSeriesVanishesToOrder k D := by
      refine hback D ?_
      rw [hD]
      intro J hJ
      rw [map_sub, coeff_C_mul, hsg σ hσ.1 J hJ]
      exact sub_self _
    have hrel := hZ α hα
    rw [hDdef, map_sub, coeff_C_mul, coeff_rescale, finsupp_prod_coordinateWeights_pow, coeff_map, sub_eq_zero] at hrel
    change x ^ thetaDegree α * (σ • coeff α g) = x ^ w * coeff α g at hrel
    rw [AbsoluteGrothendieck.FreeProPHodgeTateWeights.chiPow_eq, ← hx, zpow_sub₀ hx0, zpow_natCast]
    field_simp
    rw [hrel]
  have hE : mvSeriesVanishesToOrder k (partialEulerOperator g - C (w : ℂ_[p]) * g) := by
    intro α hα
    rw [map_sub, coeff_C_mul, coeff_eulerOperator_eq_thetaDegree_mul]
    by_cases h1 : (thetaDegree α : ℤ) = w
    · rw [← h1]; push_cast; ring
    · rw [hg α hα h1, mul_zero, mul_zero, sub_zero]
  have hE2 : mvSeriesVanishesToOrder k (senDerivation₂ p d e c t f - C (w : ℂ_[p]) * f) := by
    have : senDerivation₂ p d e c t f - C (w : ℂ_[p]) * f = subst (Fin.append t u) (partialEulerOperator g - C (w : ℂ_[p]) * g) := by
      rw [subst_sub hY, functionJets_subst_C_mul hY, ← E_phi hHT hL, ← hfg]
    rw [this]
    exact mvSeriesVanishesToOrder_subst k (fun i => constantCoeff_append_coordinates hHT hL i) _ hE
  have := hE2 I hI
  rwa [map_sub, coeff_C_mul, sub_eq_zero] at this

end
end AbsoluteGrothendieck.W71.Sn
