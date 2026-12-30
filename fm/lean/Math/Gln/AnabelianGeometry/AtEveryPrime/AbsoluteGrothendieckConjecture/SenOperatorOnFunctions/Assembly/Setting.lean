import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenOperatorOnFunctions.Assembly.Setting
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.GenusZeroAndOpenSubgroups.Main
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.MarkedGroupsManyCusps.MagnusSeriesIdentities.FreeBasis.Part01
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.SenOperatorOnFunctions.DerivativeOnFunctions


namespace AbsoluteGrothendieck.SenOperatorOnFunctions.Top
open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Arch AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SenOperatorDepthTwo AbsoluteGrothendieck.SenOperatorDepthTwo.Top AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.MagnusFoxCusps
  AbsoluteGrothendieck.MagnusFoxCusps.Top AbsoluteGrothendieck.TruncatedMagnusSeries AbsoluteGrothendieck.SenOperatorTraceBound Filter Topology

noncomputable section
variable (p : ℕ) [Fact p.Prime]

theorem senOnFunctions_setting_holds_atEveryPrime : CappedGroupContextAtEveryPrime p := by
  intro H0 F _ _ _ _ _ _ ρ g n α β x hM hW c hc
  refine ⟨hM.1, hW, fun V hVo => ?_⟩
  have : CompactSpace V := isCompact_iff_compactSpace.mp (V.isClosed_of_isOpen hVo).isCompact
  obtain ⟨g', m, α', β', y, hMS, hCO, -⟩ :=
    AbsoluteGrothendieck.GenusZeroAndOpenSubgroups.Top.open_subgroup_type_with_cusps p F g n α β x hM.1.2.2.1 hM.2.1 V hVo c
  obtain ⟨H1, h10, ρ1, hρ1, hM1, -, hW1⟩ :=
    AbsoluteGrothendieck.GenusZeroAndOpenSubgroups.Top.restriction_to_open_subgroup_atEveryPrime p H0 F ρ g n α β x hM V g' (m + 1) α' β' y hVo hMS hCO
  obtain ⟨R, b1, hb1⟩ := hM1.1.2.2.2.1
  have hBH : IsFreeProPContinuousActionAtEveryPrime p H1 V ρ1 b1 := ⟨hM1.1.1, hM1.1.2.1, hM1.1.2.2.1, hb1, hM1.1.2.2.2.2.1⟩
  obtain ⟨μ, hμ⟩ := AbsoluteGrothendieck.MagnusFoxCusps.MagnusSeriesIdentities.magnusIdentityOne_freeBasis_holds_atEveryPrime p H1 V ρ1 _ _ hBH
  exact ⟨hBH.2.2.1, R, b1, μ, hb1, hμ⟩

end

end AbsoluteGrothendieck.SenOperatorOnFunctions.Top
