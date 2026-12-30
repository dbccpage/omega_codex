import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.MarkedGroupsManyCusps.Assembly.Reduction
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.DepthTwo.MagnusExpansion.DerivativeExists
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.DepthTwo.MagnusExpansion.Frames
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.DepthTwo.MagnusExpansion.LogarithmStableSubspace
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.DepthTwo.MagnusExpansion.KernelLemma
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.DepthTwo.MagnusExpansion.EigenCovectors
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.DepthTwo.MagnusExpansion.SenConverse
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.MarkedGroupsManyCusps.IntermediateStatements
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.MarkedGroupsManyCusps.Assembly.FreeBasisStatements


namespace AbsoluteGrothendieck.MagnusFoxCusps.Top
open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.FreeProPHodgeTateWeights.B AbsoluteGrothendieck.SenOperatorRankOne.Arch AbsoluteGrothendieck.PadicPeriodAnalysis.BoundedMatrices AbsoluteGrothendieck.SenOperatorDepthTwo
  AbsoluteGrothendieck.SenOperatorDepthTwo.Top AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.GenusZeroAndOpenSubgroups AbsoluteGrothendieck.MagnusFoxCusps
variable (p : ℕ) [Fact p.Prime]

theorem basis_hypothesis_of_presentation_hypothesis_atEveryPrime (hF : SurfaceGeneratorsFreeBasisAtEveryPrime p) {H0 : Subgroup (padicInertiaSubgroup p)} {V : Type} [Group V]
    [TopologicalSpace V] [IsTopologicalGroup V] [CompactSpace V] [T2Space V]
    [TotallyDisconnectedSpace V] {ρ : H0 →* MulAut V} {g m : ℕ} {α β : Fin g → V}
    {x : Fin (m + 1) → V} {e : Multiplicative ℤ_[p] →* V} (hP : MarkedGroupHypothesesAtEveryPrime p H0 V ρ α β x e) :
    IsFreeProPContinuousActionAtEveryPrime p H0 V ρ (bs α β x) :=
  ⟨hP.1, hP.2.1, hP.2.2.1, hF H0 V ρ g m α β x e hP, hP.2.2.2.2.1⟩

theorem derivTensorSumMarkedBasis_of_anyBasis_atEveryPrime (hF : SurfaceGeneratorsFreeBasisAtEveryPrime p) (h : DerivTensorSumAnyBasisAtEveryPrime p) : DerivTensorSumMarkedBasisAtEveryPrime p :=
  fun H0 V _ _ _ _ _ _ ρ g m α β x _ μ A Θ hg =>
    h H0 V ρ (g * 2 + m) (bs α β x) μ A Θ ⟨basis_hypothesis_of_presentation_hypothesis_atEveryPrime p hF hg.1, hg.2.1, hg.2.2.1, hg.2.2.2⟩

theorem diagonalisableIntegerLengthTwo_of_blocks_atEveryPrime (hFOX : ExistsFoxDataAtEveryPrime p) (hNAT : SenDerivativeProperty p) (hprojDerivVanish : ProjDerivProjVanishesAtEveryPrime p) (hG4 : G4N_Cut_atEveryPrime p)
    (hG6 : G6N_Cut_atEveryPrime p) (hG2 : DerivTensorSumMarkedBasisAtEveryPrime p) (hG3 : LengthOneBlockDiagonalisableAtEveryPrime p) (hG5 : DerivSymmetricPartAtEveryPrime p) : DiagonalisableIntegerLengthTwoAtEveryPrime p := by
  intro H0 V _ _ _ _ _ _ ρ g m α β x e hP μ hμ A hA
  obtain ⟨Θ, hΘ⟩ := continuousRep_has_derivative_atEveryPrime (p := p) (nonemptyWordLe (g * 2 + m) 2) H0 A hP.1 hP.2.1 hA.2.2
  have hg : MagnusDerivativeDataMarkedBasisAtEveryPrime p H0 V ρ α β x e μ A Θ := ⟨hP, hμ, hA, hΘ⟩
  obtain ⟨h2a, h2b⟩ := hG2 H0 V ρ g m α β x e μ A Θ hg
  have h4 := hG4 hFOX hprojDerivVanish hNAT H0 V ρ g m α β x e hP μ A Θ hμ hA hΘ
  have h6 := hG6 hNAT H0 V ρ g m α β x e hP μ A Θ hμ hA hΘ h4
  have h3 := hG3 H0 V ρ g m α β x e μ A Θ hg
  refine ⟨H0, hP.2.1, le_rfl, Θ, hΘ, ?_, h3⟩
  exact wordBlockMatrix_diagonalisable (p := p) (g * 2 + m) Θ h2a h2b h3 (fun y hy => (h4 y hy).2)
    (hG5 H0 V ρ g m α β x e μ A Θ hg) h6

theorem action_eigenvectors_of_operator_eigenvectors_atEveryPrime : senConverseIntWeightsAtEveryPrime p :=
  H_of_pieces_atEveryPrime p (derivOfCyclotomicTwist_holds (p := p)) (existsFramesAtEveryLevel_holds_atEveryPrime (p := p)) (derivCommutesWithAction_holds (p := p))
    (logStableImpPowStable_holds_atEveryPrime (p := p)) (stableSubspaceSpannedByFixed_holds (p := p)) (senKernelLemmaOfFrame_holds_atEveryPrime (p := p)) (senConverseOfKernelInvariants_holds_atEveryPrime (p := p))

end AbsoluteGrothendieck.MagnusFoxCusps.Top
