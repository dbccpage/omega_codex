import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenOperatorBound.DepthFourReduction
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.SenOperatorBound.DerivativeStructure


namespace AbsoluteGrothendieck.SenOperatorTraceBound.St
open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Arch AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SenOperatorDepthTwo AbsoluteGrothendieck.SenOperatorDepthTwo.Top AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.CuspedSurfaceGroupWeights
  AbsoluteGrothendieck.MagnusFoxCusps AbsoluteGrothendieck.MagnusFoxCusps.Top AbsoluteGrothendieck.TruncatedMagnusSeries AbsoluteGrothendieck.TruncatedMagnusSeries.TruncatedSeriesAlgebra AbsoluteGrothendieck.SenOperatorTraceBound

noncomputable section
open AbsoluteGrothendieck.TruncatedMagnusSeries.Top
variable (p : ℕ) [Fact p.Prime]

theorem st_d4_of_atEveryPrime (hP : PolynomialFunctionStatement p) (hL : CovectorEigenformAtEveryPrime p) (hGR : DerivationOnGradedPieces p) (hQL : FallingFactorialRaisesLength p)
    (hDEG : LengthFourPart p) (hALG : AlgebraicStep p) (hREL : RelationStatementAtEveryPrime p) (hCUS : CuspPropertyAtEveryPrime p) (hPR : PrimitivityStatementAtEveryPrime p)
    (hSYM : InertiaSubgroupPropertyAtEveryPrime p) (hEND : FinalStepAtEveryPrime p) (hS : SenOperatorBoundFirstAtEveryPrime p) : DepthFourStatementAtEveryPrime p := by
  intro H F _ _ _ _ _ _ ρ g n α β x hM hW c hc
  obtain ⟨R, b, hB, hN⟩ := hREL H F ρ g n α β x hM
  obtain ⟨μ, hμ⟩ := AbsoluteGrothendieck.MagnusFoxCusps.MagnusSeriesIdentities.magnusIdentityOne_freeBasis_holds_atEveryPrime p H F ρ _ _ hB
  have h1 := cocycle_const_one p (ρ := ρ) hB.2.1
  obtain ⟨Θ, hΘ⟩ := AbsoluteGrothendieck.TruncatedMagnusSeries.TruncatedDerivation.der_ex_atEveryPrime p H F ρ R b μ hB hμ 4 _ _ h1 h1
  have hGB := eigenvectorLinearPartsSpan_holds_atEveryPrime p H F ρ g n α β x hM hW c hc R b μ hB hμ
  have hWt := AbsoluteGrothendieck.GenusZeroAndOpenSubgroups.WeightOneMultiplicity₂.homSpannedByWeightsZeroOne_of_W01 p H F ρ hM.1.2.2.2.2.2 hW
  have hc' : ∀ c', ∃ (ξ β : W0 R 4 → ℂ_[p]) (γ : Fin R → ℂ_[p]), Low p 1 ξ ∧ Low p 3 β ∧
      tt p Θ ξ - ξ = truncMul ξ β - truncMul β ξ ∧
      (∀ i, ξ (s1 i) = lg p (mu0 p μ 4 (x c') - truncOne) (s1 i)) ∧
      ∀ i j, ξ (s2 i j) = lg p (mu0 p μ 4 (x c') - truncOne) (s2 i j) + ξ (s1 i) * γ j - γ i * ξ (s1 j) := by
    intro c'
    obtain ⟨f, -, -, -, -, -, hf, hat⟩ := AbsoluteGrothendieck.TruncatedMagnusSeries.CuspSections₃.sectionAtConjugateCusp_holds p H F ρ n x hB.2.1 hB.2.2.1
      hB.2.2.2.2 hM.2.2 c' 1
    have hT := hGB.2 f c' 1 hf hat
    rw [one_mul, inv_one, mul_one] at hat
    exact hCUS H F ρ R b μ hB hμ Θ hΘ f (x c') hf hat hT
  choose ξ β' γ hξ hβ he l1 l2 using hc'
  refine hEND hP H F ρ R b μ hB hμ Θ hΘ ?_
  exact hALG hGR hQL hDEG R n Θ ξ β' (st_str_atEveryPrime p H F ρ g n α β x hM hW c hc R b μ hB hμ Θ hΘ)
    (hPR hP H F ρ R b μ hB hμ Θ hΘ)
    (hSYM hP hL H F ρ R b μ hB hμ hWt (hS H F ρ g n α β x hM hW c hc ⊤ inferInstance isOpen_univ 3) Θ hΘ)
    (fun c' => ⟨hξ c', hβ c', he c'⟩) (st_nondeg p ξ _ γ l1 l2 (hN μ hμ))

end

end AbsoluteGrothendieck.SenOperatorTraceBound.St
