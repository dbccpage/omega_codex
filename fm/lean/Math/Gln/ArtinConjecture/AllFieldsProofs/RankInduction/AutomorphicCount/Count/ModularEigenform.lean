import Gln.ArtinConjecture.AllFieldsProofs.RankInduction.AutomorphicCount.Count.EigenformStatements
import Gln.ArtinConjecture.AllFieldsProofs.RankInduction.AutomorphicCount.Count.LocalDecomposition
import Gln.ArtinConjecture.AllFieldsProofs.AdelicLevels.ResidualEigenform.Main
import Gln.ArtinConjecture.AllFieldsProofs.AdelicLevels.ResidualEigenform.Operators.FiniteClasses
import Gln.ArtinConjecture.AllFieldsProofs.AdelicLevels.ResidualEigenform.Operators.Iwasawa
import Gln.ArtinConjecture.AllFieldsProofs.AdelicLevels.ResidualEigenform.Operators.TopOperatorCommutation
import Gln.ArtinConjecture.AllFieldsProofs.AdelicLevels.ResidualEigenform.Model.Existence
import Gln.ArtinConjecture.AllFieldsProofs.AdelicLevels.UnitaryWeakApproximation.Main
import Gln.ArtinConjecture.AllFieldsProofs.AdelicLevels.HighestWeightCharacter.Main
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace ArtinAllFieldsProofs.EligibleFormCount.Count

theorem modEig_holds : ModEigP := by
  intro k _ _ n unr so p _ ι κ l w₁ W₀ h₁ E dξ ξ e Y Δ g₀ hn hdvdp hpN hκ hdvd hsp hl hlW hw₁ hw₁W hcw₁W hW₀ htor C G
  obtain ⟨P, half⟩ := ArtinAllFieldsProofs.ResidualEigenfunction.exists_half (Fact.out : p.Prime).ne_zero hW₀ (fun w hw => (hsp w hw).1)
  have hc := (hsp w₁ hw₁).1
  have hD : SplitPlaceDecomposition := splitPlaceDecomposition_holds
  have iwa : ArtinAllFieldsProofs.ResidualEigenfunction.HasIwasawaDecomposition (UnitaryBaseChange.DefiniteFrameBoxes.conjTransposeFrame n unr so) p P := ArtinAllFieldsProofs.ResidualEigenfunction.Ops.hasIwasawaDecomposition_conjTransposeFrame hD unr so hn p W₀ P half
  have H : ThetaMeasures.CharacterCongruences.HighestWeightCharacterHypotheses k n p ι κ l W₀ P := ⟨hn, hdvdp, hpN, hκ, hdvd, hsp, hl, hlW, hW₀, half⟩
  obtain ⟨hC1, hC2, hC3⟩ := ThetaMeasures.CharacterCongruences.chi_facts k n unr so p ι κ l W₀ P H
  have hM : Nonempty (ArtinAllFieldsProofs.ResidualEigenfunction.IntegralHighestWeightModel (UnitaryBaseChange.DefiniteFrameBoxes.conjTransposeFrame n unr so) κ W₀ P ξ) :=
    ArtinAllFieldsProofs.ResidualEigenfunction.IntegralHighestWeightModel.exists_coefficient_model unr so ι κ l W₀ P E ξ e Y ThetaMeasures.UnitaryWeakApproximationAtP.unitary_weakApproximation hn hκ (fun w hw => (hsp w hw).1) hlW
      (fun w hw => (hW₀ w hw).1) C half hC1 hC2 hC3
  obtain ⟨M⟩ := hM
  exact ArtinAllFieldsProofs.ResidualEigenfunction.modEig_of hD unr so ι l h₁ hn hκ hdvd hsp hw₁ C G half iwa M
    (ArtinAllFieldsProofs.ResidualEigenfunction.Ops.hasFinitelyManyLevelClasses₂ _ w₁ h₁ hc) (ArtinAllFieldsProofs.ResidualEigenfunction.Ops.rationalPointsActFreely_of_torsionFree _ w₁ h₁ hc htor) (fun η => ArtinAllFieldsProofs.ResidualEigenfunction.Ops.topEq η hD unr so hn κ W₀) (fun η => ArtinAllFieldsProofs.ResidualEigenfunction.Ops.topComm η hD unr so hn w₁ h₁ κ W₀)

end ArtinAllFieldsProofs.EligibleFormCount.Count
