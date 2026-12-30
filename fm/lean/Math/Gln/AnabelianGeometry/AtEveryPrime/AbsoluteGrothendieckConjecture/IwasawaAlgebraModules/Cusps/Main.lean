import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.IwasawaAlgebraModules.Cusps.Main
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.GenusZeroAndOpenSubgroups.Main
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.IwasawaAlgebraModules.IdealsAndModules


namespace AbsoluteGrothendieck.IwasawaAlgebraModules.CuspCocycles
open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.PadicPeriodAnalysis.Stmt AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Arch AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.GaussPointSenTheory.Stmt
  AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.FreeProPHodgeTateWeights.B AbsoluteGrothendieck.SenOperatorDepthTwo AbsoluteGrothendieck.SenOperatorDepthTwo.Top AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.GenusZeroAndOpenSubgroups AbsoluteGrothendieck.MagnusFoxCusps AbsoluteGrothendieck.MagnusFoxCusps.Top AbsoluteGrothendieck.TruncatedMagnusSeries
  AbsoluteGrothendieck.TruncatedMagnusSeries.TruncatedSeriesAlgebra AbsoluteGrothendieck.IwasawaAlgebraModules MvPowerSeries Matrix Filter Topology

noncomputable section
variable (p : ℕ) [Fact p.Prime]

theorem cuspDifferenceLowersWeight_holds_atEveryPrime : CuspPropertiesAtEveryPrime p := by
  intro H0 F _ _ _ _ _ _ ρ g n α β x hM hW c hc V hV hN
  have hA : isJointlyContinuousAction p H0 F ρ := hM.1.2.2.2.2.1
  obtain ⟨g', m, α', β', y, hMS, hCO, hlast⟩ :=
    AbsoluteGrothendieck.GenusZeroAndOpenSubgroups.Top.open_subgroup_type_with_cusps p F g n α β x hM.1.2.2.1 hM.2.1 V hV c
  obtain ⟨H1, h10, ρ1, hρ1, hM1, -, hW1⟩ :=
    AbsoluteGrothendieck.GenusZeroAndOpenSubgroups.Top.restriction_to_open_subgroup_atEveryPrime p H0 F ρ g n α β x hM V g' (m + 1) α' β' y hV hMS hCO
  refine ⟨H1, h10, ρ1, g', m, α', β', y, hρ1, hM1, hW1 hW,
    atCusp_res p ρ hA (x c) hc V (y (Fin.last m)) hlast h10 ρ1 hρ1, fun q => ?_⟩
  have hH1 : IsOpen (H1 : Set (padicInertiaSubgroup p)) := hM1.1.2.1
  obtain ⟨f, hf, hK⟩ := exists_cusp_cocycle_near p ρ hA V hV q h10 hH1 ρ1 hρ1
  obtain ⟨c', v, hv, hcy⟩ := hCO.2 c q⁻¹
  exact ⟨f, c', ⟨v, hv⟩, hf, cusp_at_of_near p ρ hA (x c) hc V q _ hcy.symm h10 ρ1 hρ1 f hK, hK⟩

end

end AbsoluteGrothendieck.IwasawaAlgebraModules.CuspCocycles
