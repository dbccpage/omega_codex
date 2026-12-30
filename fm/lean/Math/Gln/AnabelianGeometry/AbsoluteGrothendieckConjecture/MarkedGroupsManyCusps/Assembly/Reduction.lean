import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.MarkedGroupsManyCusps.Assembly.FreeBasisStatements
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.DepthTwo.MagnusExpansion.Main
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.DepthTwo.MagnusExpansion.LogarithmStableSubspace
namespace AbsoluteGrothendieck.MagnusFoxCusps.Top
open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.FreeProPHodgeTateWeights.B AbsoluteGrothendieck.SenOperatorRankOne.Arch AbsoluteGrothendieck.PadicPeriodAnalysis.BoundedMatrices AbsoluteGrothendieck.SenOperatorDepthTwo
  AbsoluteGrothendieck.SenOperatorDepthTwo.Top AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.GenusZeroAndOpenSubgroups AbsoluteGrothendieck.MagnusFoxCusps

variable (p : ℕ) [Fact p.Prime]

theorem basis_hypothesis_of_presentation_hypothesis (hF : SurfaceGeneratorsFreeBasis p) {H0 : Subgroup (padicInertiaSubgroup p)} {V : Type} [Group V]
    [TopologicalSpace V] [IsTopologicalGroup V] [CompactSpace V] [T2Space V]
    [TotallyDisconnectedSpace V] {ρ : H0 →* MulAut V} {g m : ℕ} {α β : Fin g → V}
    {x : Fin (m + 1) → V} {e : Multiplicative ℤ_[p] →* V} (hP : MarkedGroupHypotheses p H0 V ρ α β x e) :
    IsFreeProPContinuousAction p H0 V ρ (bs α β x) :=
  ⟨hP.1, hP.2.1, hP.2.2.1, hF H0 V ρ g m α β x e hP, hP.2.2.2.2.1⟩

theorem existsMagnusSeriesMarkedBasis_of_anyBasis (hF : SurfaceGeneratorsFreeBasis p) (h : ExistsMagnusSeriesAnyBasis p) : ExistsMagnusSeriesMarkedBasis p :=
  fun H0 V _ _ _ _ _ _ ρ g m α β x _ hP => h H0 V ρ (g * 2 + m) (bs α β x) (basis_hypothesis_of_presentation_hypothesis p hF hP)

theorem magnusCoordRepMarkedBasis_of_anyBasis (hF : SurfaceGeneratorsFreeBasis p) (h : MagnusCoordRepAnyBasis p) : MagnusCoordRepMarkedBasis p :=
  fun H0 V _ _ _ _ _ _ ρ g m α β x _ hP => h H0 V ρ (g * 2 + m) (bs α β x) (basis_hypothesis_of_presentation_hypothesis p hF hP)

theorem derivTensorSumMarkedBasis_of_anyBasis (hF : SurfaceGeneratorsFreeBasis p) (h : DerivTensorSumAnyBasis p) : DerivTensorSumMarkedBasis p :=
  fun H0 V _ _ _ _ _ _ ρ g m α β x _ μ A Θ hg =>
    h H0 V ρ (g * 2 + m) (bs α β x) μ A Θ ⟨basis_hypothesis_of_presentation_hypothesis p hF hg.1, hg.2.1, hg.2.2.1, hg.2.2.2⟩

theorem diagonalisableIntegerLengthTwo_of_blocks (hFOX : ExistsFoxData p) (hNAT : SenDerivativeProperty p) (hprojDerivVanish : ProjDerivProjVanishes p) (hG4 : G4N_Cut p)
    (hG6 : G6N_Cut p) (hG2 : DerivTensorSumMarkedBasis p) (hG3 : LengthOneBlockDiagonalisable p) (hG5 : DerivSymmetricPart p) : DiagonalisableIntegerLengthTwo p := by
  intro H0 V _ _ _ _ _ _ ρ g m α β x e hP μ hμ A hA
  obtain ⟨Θ, hΘ⟩ := continuousRep_has_derivative (p := p) (nonemptyWordLe (g * 2 + m) 2) H0 A hP.1 hP.2.1 hA.2.2
  have hg : MagnusDerivativeDataMarkedBasis p H0 V ρ α β x e μ A Θ := ⟨hP, hμ, hA, hΘ⟩
  obtain ⟨h2a, h2b⟩ := hG2 H0 V ρ g m α β x e μ A Θ hg
  have h4 := hG4 hFOX hprojDerivVanish hNAT H0 V ρ g m α β x e hP μ A Θ hμ hA hΘ
  have h6 := hG6 hNAT H0 V ρ g m α β x e hP μ A Θ hμ hA hΘ h4
  have h3 := hG3 H0 V ρ g m α β x e μ A Θ hg
  refine ⟨H0, hP.2.1, le_rfl, Θ, hΘ, ?_, h3⟩
  exact wordBlockMatrix_diagonalisable (p := p) (g * 2 + m) Θ h2a h2b h3 (fun y hy => (h4 y hy).2)
    (hG5 H0 V ρ g m α β x e μ A Θ hg) h6

theorem action_eigenvectors_of_operator_eigenvectors : senConverseIntWeights p :=
  H_of_pieces p (derivOfCyclotomicTwist_holds (p := p)) (existsFramesAtEveryLevel_holds (p := p)) (derivCommutesWithAction_holds (p := p))
    (logStableImpPowStable_holds (p := p)) (stableSubspaceSpannedByFixed_holds (p := p)) (senKernelLemmaOfFrame_holds (p := p)) (senConverseOfKernelInvariants_holds (p := p))

theorem propositionAllCuspNumbers_of_diagonalisable (hGN : DiagonalisableIntegerLengthTwo p) (h1 : ExistsMagnusSeriesMarkedBasis p) (h2 : VanishingOnCubeIsCoordCombination p) (h3 : CoordCombinationVanishesOnCube₂ p)
    (h4 : MagnusCoordRepMarkedBasis p) : PropositionAllCuspNumbers p := by
  intro H0 V _ _ _ _ _ _ ρ g m α β x e hP
  obtain ⟨μ, hμ⟩ := h1 H0 V ρ g m α β x e hP
  obtain ⟨A, hA⟩ := h4 H0 V ρ g m α β x e hP μ hμ 2
  obtain ⟨H1, hH1o, hH1, Θ, hΘ, hss, -⟩ := hGN H0 V ρ g m α β x e hP μ hμ A hA
  obtain ⟨H', hH'o, hH'1, n, c, k, hc, hspan⟩ :=
    action_eigenvectors_of_operator_eigenvectors p (nonemptyWordLe (g * 2 + m) 2) H0 H1 A Θ hP.1 hH1o hH1 hA.2.2 hΘ hss
  obtain ⟨heig, hsp⟩ := eigenCovectorTransfer_holds (p := p) H0 V (g * 2 + m) ρ μ A hA.1 H' n c k hc hspan
  refine ⟨H', hH'o, le_trans hH'1 hH1, fun f hf => ?_⟩
  obtain ⟨d, rfl⟩ := h2 H0 V ρ g m α β x e hP μ hμ f hf
  obtain ⟨t, ht⟩ := hsp d
  exact ⟨n, t, fun l => magnusCoordCombination p μ (c l), k,
    fun l => ⟨h3 V (g * 2 + m) (bs α β x) μ hμ (c l), heig l⟩, ht⟩

theorem propositionAllCuspNumbers_of_blocks (hFOX : ExistsFoxData p) (hNAT : SenDerivativeProperty p) (hprojDerivVanish : ProjDerivProjVanishes p) (hG4 : G4N_Cut p)
    (hG6 : G6N_Cut p) (h1 : ExistsMagnusSeriesMarkedBasis p) (h2 : VanishingOnCubeIsCoordCombination p) (h3 : CoordCombinationVanishesOnCube₂ p) (h4 : MagnusCoordRepMarkedBasis p)
    (hG2 : DerivTensorSumMarkedBasis p) (hG3 : LengthOneBlockDiagonalisable p) (hG5 : DerivSymmetricPart p) : PropositionAllCuspNumbers p :=
  propositionAllCuspNumbers_of_diagonalisable p (diagonalisableIntegerLengthTwo_of_blocks p hFOX hNAT hprojDerivVanish hG4 hG6 hG2 hG3 hG5) h1 h2 h3 h4

end AbsoluteGrothendieck.MagnusFoxCusps.Top
