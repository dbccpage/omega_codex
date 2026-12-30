import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.AbelRelationChowForm.FormalCoordinates.Defs

namespace AbsoluteGrothendieck.PointsSpecialisationsForms.FormalCoordinates₂
open MvPowerSeries AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.GaussPointSenTheory.Stmt AbsoluteGrothendieck.GaussPointSenTheory.SenOperator AbsoluteGrothendieck.SenSplittingMarkedGroup
  AbsoluteGrothendieck.SenSplittingMarkedGroup.O AbsoluteGrothendieck.L0

noncomputable section
variable {p : ℕ} [Fact p.Prime] {d e : ℕ} {act : OpenInertiaAction p (d + 1 + e)}
  {c : Fin (d + 1) → (padicRationalSpace p (d + 1 + e) →+ ℂ_[p])} {up : Fin e → (padicRationalSpace p (d + 1 + e) →+ ℂ_[p])}

theorem log_cc {h : ℕ} (i : Fin h) : constantCoeff (logOneAddX₂ p i) = 0 := by
  rw [← coeff_zero_eq_constantCoeff_apply]
  show logOneAddX₂ p i 0 = 0
  simp [logOneAddX₂]

theorem constantCoeff_formalCoordinate (k : Fin (d + 1 + e)) : constantCoeff (formalCoordinate c up k) = 0 := by
  simp [formalCoordinate, invMatrixLogCoordinate, map_sum, log_cc]

theorem Y_hasSubst : HasSubst (formalCoordinate c up) := hasSubst_of_constantCoeff_zero constantCoeff_formalCoordinate

theorem inertia_smul_rankOneBaseCp_iota (σ : padicInertiaSubgroup p) (a : ℤ_[p]) : σ • (rankOneBaseCp p).ι a = (rankOneBaseCp p).ι a :=
  padicAbsGalois_smul_algebraMap (σ : padicAbsGaloisGroup p) (a : ℚ_[p])

theorem galoisAction_fromFormalCoordinates (hHT : openActionHodgeTateData p d e act c up) (σ : padicInertiaSubgroup p) (hσ : σ ∈ act.G) (G : padicComplexPowerSeries p (d + 1 + e)) :
    semilinearSeriesAction₂ p act σ (fromFormalCoordinates c up G) = fromFormalCoordinates c up (coordinateGaloisTwist σ G) := by
  have hY : HasSubst (formalCoordinate c up) := Y_hasSubst
  set s := MulSemiringAction.toRingHom (padicInertiaSubgroup p) ℂ_[p] σ with hs
  have hYs : HasSubst (fun k => map s (formalCoordinate c up k)) := hY.map s
  have hact : ∀ g : padicComplexPowerSeries p (d + 1 + e), semilinearSeriesAction₂ p act σ g = subst (variableActionSeries act σ) (map s g) := by
    intro g
    rw [action_eq_powerSeriesActionRingHom, powerSeriesActionRingHom, RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
      coe_substAlgHom]
  rw [hact, fromFormalCoordinates, map_subst hY, subst_comp_subst_apply hYs (variableActionSeries_hasSubst act σ), fromFormalCoordinates, coordinateGaloisTwist,
    rescale_eq_subst, subst_comp_subst_apply (HasSubst.smul_X _) hY]
  congr 1
  funext k
  rw [← hact, formalCoordinate, action_logCoordinate_eq_eigenvalue_mul₂ hHT σ hσ k]
  change _ = subst (invMatrixLogCoordinate c up) (cyclotomicEigenvalue d e σ k • (X k : padicComplexPowerSeries p (d + 1 + e)))
  have hY' : HasSubst (invMatrixLogCoordinate c up) := hY
  rw [subst_smul hY', subst_X hY', smul_eq_C_mul]

theorem map_subst_action_eq_galoisAction_map (σ : padicInertiaSubgroup p) (f : padicIntMvPowerSeries p (d + 1 + e)) :
    MvPowerSeries.map (rankOneBaseCp p).ι (openActionSubst p act σ f) =
      semilinearSeriesAction₂ p act σ (MvPowerSeries.map (rankOneBaseCp p).ι f) := by
  have hφ : HasSubst (fun i : Fin (d + 1 + e) => (∏ j, onePlusXPadicPow p j (openActionMatrixEntry p act σ i j)) - 1) :=
    hasSubst_of_constantCoeff_zero fun i => by
      rw [map_sub, map_prod, map_one]
      simp [AbsoluteGrothendieck.MultivariableSenOperator.MultiplicativeLeafOperator.constantCoeff_padicBinomialPow_eq_one]
  rw [openActionSubst, map_subst hφ, semilinearSeriesAction₂]
  congr 1
  ext I
  change _ = σ • coeff I (map (rankOneBaseCp p).ι f)
  simp only [coeff_map, inertia_smul_rankOneBaseCp_iota]

end
end AbsoluteGrothendieck.PointsSpecialisationsForms.FormalCoordinates₂
