import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.IwasawaAlgebraModules.Words.LinearEigenvalues
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.MarkedGroupsManyCusps.MagnusSeriesIdentities.ActionDerivative
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.MarkedGroupsManyCusps.MagnusSeriesIdentities.EigenHomomorphismRows
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.MarkedGroupsManyCusps.MagnusSeriesIdentities.ActionCoefficients


namespace AbsoluteGrothendieck.IwasawaAlgebraModules.CuspWordEigenvectors
open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Arch AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SenOperatorDepthTwo AbsoluteGrothendieck.SenOperatorDepthTwo.Top AbsoluteGrothendieck.MagnusFoxCusps AbsoluteGrothendieck.MagnusFoxCusps.Top AbsoluteGrothendieck.TruncatedMagnusSeries AbsoluteGrothendieck.TruncatedMagnusSeries.TruncatedSeriesAlgebra
  AbsoluteGrothendieck.TruncatedMagnusSeries.Top

noncomputable section
variable (p : ℕ) [Fact p.Prime]

theorem eigenvalue_zero_or_one_of_linear_part_ne_zero_atEveryPrime {H : Subgroup (padicInertiaSubgroup p)} {V : Type} [Group V] [TopologicalSpace V]
    [IsTopologicalGroup V] [CompactSpace V] [T2Space V] [TotallyDisconnectedSpace V]
    {ρ : H →* MulAut V} {R : ℕ} {b : Fin R → (⊤ : Subgroup V)} {μ : V → List (Fin R) → ℤ_[p]}
    (hB : IsFreeProPContinuousActionAtEveryPrime p H V ρ b) (hμ : IsMagnusSeries₂ p b μ) (hW : homSpannedByWeightsZeroOne p H V ρ)
    {Θ0 : W0 R 2 → W0 R 2 → ℂ_[p]} (h0 : Der p ρ μ 2 (fun _ => 1) (fun _ => 1) Θ0)
    (m : W0 R 2 → ℂ_[p]) (k : ℤ) (_hm0 : m emptyWord = 0)
    (hm : infiniteMatrixMulVec p Θ0 m = (k : ℂ_[p]) • m) (hl : seriesLinearPart m ≠ 0) : k = 0 ∨ k = 1 := by
  classical
  obtain ⟨A, hA⟩ := AbsoluteGrothendieck.MagnusFoxCusps.MagnusSeriesIdentities.magnusCoordRepAnyBasis_holds_atEveryPrime p H V ρ R b hB μ hμ 2
  obtain ⟨Θ', hΘ'⟩ := AbsoluteGrothendieck.SenOperatorDepthTwo.Top.continuousRep_has_derivative_atEveryPrime p (nonemptyWordLe R 2) H A hB.1 hB.2.1 hA.2.2
  have hD := AbsoluteGrothendieck.MagnusFoxCusps.MagnusSeriesIdentities.isDiagonalisableZeroOne_lengthOneBlock_atEveryPrime p hB.1 b hB.2.2.2.1 ρ hW μ hμ A hA Θ' hΘ'
  have hG2 := (AbsoluteGrothendieck.MagnusFoxCusps.MagnusSeriesIdentities.derivTensorSumAnyBasis_holds_atEveryPrime p H V ρ R b μ A Θ' ⟨hB, hμ, hA, hΘ'⟩).1
  have happ := top_bridge p hμ hA hB.2.1 hΘ' h0 m
  refine eigenvalue_zero_or_one_of_isDiagonalisableZeroOne p hD (y := seriesLinearPart m) (k := k) ?_ hl
  funext i
  have h1 := congrFun happ (wordOfLetter i)
  rw [app_eq, sum_nonemptyWordLe_two₂] at h1
  simp only [hm, hG2, zero_mul, Finset.sum_const_zero, add_zero, Pi.smul_apply,
    smul_eq_mul] at h1
  simp only [Matrix.mulVec, dotProduct, Pi.smul_apply, smul_eq_mul, lengthOneBlock]
  exact h1

end

end AbsoluteGrothendieck.IwasawaAlgebraModules.CuspWordEigenvectors
