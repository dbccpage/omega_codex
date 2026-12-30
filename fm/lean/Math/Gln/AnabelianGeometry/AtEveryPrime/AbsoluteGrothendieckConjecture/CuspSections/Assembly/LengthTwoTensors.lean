import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.CuspSections.Assembly.LengthTwoTensors
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.MarkedGroupsManyCusps.MagnusSeriesIdentities.ActionDerivative
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.MarkedGroupsManyCusps.MagnusSeriesIdentities.ActionCoefficients
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.MarkedGroupsManyCusps.Assembly.Reduction
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.CuspSections.IntermediateStatements


namespace AbsoluteGrothendieck.TruncatedMagnusSeries.Top
open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Arch AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SenOperatorDepthTwo AbsoluteGrothendieck.SenOperatorDepthTwo.Top AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SecondMomentModules
  AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.GenusZeroAndOpenSubgroups AbsoluteGrothendieck.MagnusFoxCusps AbsoluteGrothendieck.MagnusFoxCusps.Top AbsoluteGrothendieck.ProPTreeDecomposition AbsoluteGrothendieck.TruncatedMagnusSeries AbsoluteGrothendieck.TruncatedMagnusSeries.TruncatedSeriesAlgebra

noncomputable section
variable (p : ℕ) [Fact p.Prime]

theorem hodgeTate_of_eigenvector_span_atEveryPrime : HodgeTateOfEigenvectorSpanAtEveryPrime p := by
  classical
  intro H V _ _ _ _ _ _ ρ R b μ hB hμ Θ hΘ hK
  obtain ⟨A, hA⟩ := AbsoluteGrothendieck.MagnusFoxCusps.MagnusSeriesIdentities.magnusCoordRepAnyBasis_holds_atEveryPrime p H V ρ R b hB μ hμ 2
  obtain ⟨Θ', hΘ'⟩ := continuousRep_has_derivative_atEveryPrime (p := p) (nonemptyWordLe R 2) H A hB.1 hB.2.1 hA.2.2
  obtain ⟨h2a, h2b⟩ := AbsoluteGrothendieck.MagnusFoxCusps.MagnusSeriesIdentities.derivTensorSumAnyBasis_holds_atEveryPrime p H V ρ R b μ A Θ' ⟨hB, hμ, hA, hΘ'⟩
  have happ := top_bridge p hμ hA hB.2.1 hΘ' hΘ
  have hss : isDiagonalisableIntEigen p Θ' := isDiagonalisableIntEigen_of_letter_span p Θ' h2a h2b (by
    rw [eq_top_iff, ← hK]
    refine Submodule.span_mono ?_
    rintro y ⟨u, k, hu, rfl⟩
    exact ⟨fun j => u (topInc j), k, by rw [happ, hu]; rfl, rfl⟩)
  obtain ⟨H', hH'o, hH'1, n, c, k, hc, hspan⟩ :=
    action_eigenvectors_of_operator_eigenvectors_atEveryPrime p (nonemptyWordLe R 2) H H A Θ' hB.1 hB.2.1 le_rfl hA.2.2 hΘ' hss
  obtain ⟨heig, hsp⟩ := eigenCovectorTransfer_holds (p := p) H V R ρ μ A hA.1 H' n c k hc hspan
  refine ⟨H', hH'o, hH'1, fun f hf => ?_⟩
  obtain ⟨d, rfl⟩ := AbsoluteGrothendieck.MagnusFoxCusps.MagnusSeriesIdentities.exists_eq_magnusCoordCombination_of_isPoly2 p hB.2.2.1 hB.2.2.2.1 μ hμ f hf
  obtain ⟨t, ht⟩ := hsp d
  exact ⟨n, t, fun l => magnusCoordCombination p μ (c l), k,
    fun l => ⟨AbsoluteGrothendieck.MagnusFoxCusps.MagnusSeriesIdentities.magnusIdentityThree_holds p V R b μ hμ (c l), heig l⟩, ht⟩

end

end AbsoluteGrothendieck.TruncatedMagnusSeries.Top
