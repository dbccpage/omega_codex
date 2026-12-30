import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.TorsionTranslateInvariance.FoxCalculus.Intertwining
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenDataSplitting.SenOperatorJets.RestrictionRingMap

namespace AbsoluteGrothendieck.W72.Fox
open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.GaussPointSenTheory.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.ProcyclicUniformWeights
  AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.IwasawaAlgebraModules AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.SenSplittingMarkedGroup AbsoluteGrothendieck.L0 Filter Topology
  AbsoluteGrothendieck.SenSplittingMarkedGroup.OpenGroupFoxCalculus AbsoluteGrothendieck.SenSplittingMarkedGroup.SenEquivariantTransport AbsoluteGrothendieck.FreeProPHodgeTateWeights.ActionMatrices AbsoluteGrothendieck.SenOperatorRankOne.Stmt MvPowerSeries
noncomputable section
variable {p : ℕ} [Fact p.Prime]

section
variable {CC : Type} [NontriviallyNormedField CC] [CharZero CC] {h h' : ℕ}

theorem mvPowerSeries_map_galois_one (f : padicComplexPowerSeries p h) :
    MvPowerSeries.map (MulSemiringAction.toRingHom (padicAbsGaloisGroup p) ℂ_[p] 1) f = f := by
  ext I
  simp only [coeff_map, MulSemiringAction.toRingHom_apply, one_smul]

theorem onS_iota (io : ℂ_[p] →+* CC) (β : (Fin h → ℤ_[p]) → CC) (g : padicIntMvPowerSeries p h) :
    onS io β (MvPowerSeries.map (rankOneBaseCp p).ι g) = onZ io β g := rfl

theorem restriction_pushforward_eq (io : ℂ_[p] →+* CC) (β : (Fin h → ℤ_[p]) → CC)
    (hth : ∀ a, onZ io β (th p a) = es (β a)) (M : Fin h' → Fin h → ℤ_[p])
    (β0 : (Fin h' → ℤ_[p]) → CC) (hβ0 : ∀ i, β0 (Pi.single i 1) = β (M i)) (f : padicComplexPowerSeries p h') :
    onS io β (twistedSubstitutionCp p 1 M f) = onS io β0 f := by
  have hS' : HasSubst (fun i => MvPowerSeries.map io (transportSubstSeries M i)) :=
    hasSubst_of_constantCoeff_zero fun i => by
      rw [constantCoeff_map, constantCoeff_transportSubstSeries, map_zero]
  rw [pshC_eq, mvPowerSeries_map_galois_one]
  unfold onS
  rw [map_subst (hasSubst_transportSubstSeries M), subst_comp_subst_apply hS' (AbsoluteGrothendieck.W71.Sn.hasSubst_es_single_sub_one β)]
  congr 1
  funext i
  have e : subst (fun i : Fin h => es (β (Pi.single i 1)) - 1) (MvPowerSeries.map io (transportSubstSeries M i)) =
      onS io β (transportSubstSeries M i) := rfl
  rw [e, transportSubstSeries, map_sub, map_one, ← AbsoluteGrothendieck.W71.Sn.restrictionToSigmaHom_apply, map_sub, map_one, AbsoluteGrothendieck.W71.Sn.restrictionToSigmaHom_apply,
    onS_iota, hth, hβ0]
end

end
end AbsoluteGrothendieck.W72.Fox
