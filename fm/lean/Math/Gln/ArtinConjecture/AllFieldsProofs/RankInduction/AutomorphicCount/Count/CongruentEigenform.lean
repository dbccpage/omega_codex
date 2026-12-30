import Gln.ArtinConjecture.AllFieldsProofs.RankInduction.AutomorphicCount.Count.PGroup
import Gln.ArtinConjecture.AllFieldsProofs.RankInduction.AutomorphicCount.Count.ModularEigenform
import Gln.ArtinConjecture.AllFieldsProofs.RankInduction.AutomorphicCount.Count.EigenformLift
import Gln.ArtinConjecture.AllFieldsProofs.RankInduction.AutomorphicCount.Count.CoefficientLattice
import Gln.ArtinConjecture.GaloisFields.RepresentationTheory.WeylModuleLattice.Main
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace ArtinAllFieldsProofs.EligibleFormCount.Count
attribute [local instance] UnitaryBaseChange.DefiniteFrameBoxes.dS UnitaryBaseChange.DefiniteFrameBoxes.starModule_matrixAlgebra

theorem lem2_holds : Lem2 := by
  intro k _ _ n unr so p _ ι κ l M i w₁ W₀ hn hAF hHM hp1 hpN hκ hκd hpl ha hcong hW0 hw₁ hw₁W hcw₁W hW0p hTor
  have h₁ : w₁ ∉ (UnitaryBaseChange.DefiniteFrameBoxes.conjTransposeFrame n unr so).SB := by
    show w₁ ∉ (∅ : Finset (AdelicSymplecticBasics.Pl k)); simp
  obtain ⟨E, dξ, ξ, e, Y, hC⟩ := padicCoefficientSystemExists_of ArtinGalois.UnitaryFormCount.weylLat_holds k n unr so p ι κ l W₀ hn hκ hW0
    (fun w hw => (hpl w hw).1) (fun w hw => (hW0p w hw).1)
  obtain ⟨Δ, g₀, hΔ⟩ := pGroup_holds k n unr so p hn hp1 (fun w hw => ⟨(hpl w hw).1, (hpl w hw).2.2⟩) ha
  obtain ⟨f, hf, hfi, hf1, hfe⟩ := modEig_holds k n unr so p ι κ l w₁ W₀ h₁ E dξ ξ e Y Δ g₀ hn hp1 hpN hκ hκd hpl hcong hW0
    hw₁ hw₁W hcw₁W hW0p hTor hC hΔ
  exact lift_holds k n unr so p ι κ l M i w₁ W₀ h₁ E dξ ξ e Y f hn hAF hHM hκ (fun w hw => ⟨(hpl w hw).1, (hpl w hw).2.1⟩)
    hW0 hw₁ hw₁W hcw₁W hW0p hC hf hfi hf1 hfe

end ArtinAllFieldsProofs.EligibleFormCount.Count
