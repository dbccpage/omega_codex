import Gln.ArtinConjecture.GaloisFields.Statements.FamilyAssembly.SecondCompositionEisenstein
set_option autoImplicit false
noncomputable section
namespace ArtinGalois.Fam.SecondComposition
open ArtinGalois.Fam ArtinGalois.Fam.FamilySecondComposition

theorem j2_holds : ArtinGalois.Fam.SecondComposition.J2 := by
  intro hdeg hroots hnorm hep n11 nsl n2a n2b n0 n1a nd neul n1 nB nK nL nP nS nJ
  intro _ up hyp ins o0 o1
  have a11 : HidaFamilyLimitTheorem := n11 up o0.coefficientRingProperties₂ o0.weightRingProperties₂ o0.dense o1.fake hroots hnorm
  have asl : SliceBasicProperties := nsl up o0.coefficientRingProperties₂ o0.weightRingProperties₂ o1.fake o1.f8_0 o0.f10_0
  have a2a : SliceCompleteLocal := n2a up o0.coefficientRingProperties₂ o0.weightRingProperties₂ o1.fake o1.f8_0 o0.f10_0
  have a2b : SliceExistenceAndDensity := n2b up o0.coefficientRingProperties₂ o0.weightRingProperties₂ o0.dense o1.fake o1.f8_0 o0.f10_0
  have a0 : CyclicGeneratorAction := n0 up ins o0.coefficientRingProperties₂ o0.weightRingProperties₂ o1.fake o1.recognition
  have a1a : ComponentAnchorEtale := n1a up o0.coefficientRingProperties₂ o0.weightRingProperties₂ o0.dense o1.fake hep o0.l8b a0
  have ad : InvariantCyclicDescent := nd ins o0.tower
  have ae : TwistedEulerPolynomialRational := neul up hyp ins o0.coefficientRingProperties₂ o0.weightRingProperties₂ o0.dense o1.fake
  have a1 : FixedComponentCyclicDescent := n1 up ins o0.coefficientRingProperties₂ o0.weightRingProperties₂ o0.dense o1.fake o0.tower hdeg o0.l7b o1.f9_lev o1.f9_1
    o1.f9_2a o1.f10_1 a0 a1a ad ae
  have aB : FixedComponentDescentBaseChange := nB ⟨up, ins, o0.coefficientRingProperties₂, o0.weightRingProperties₂, o0.dense, o1.fake, o0.tower, hdeg, o0.l7b, o1.f9_lev,
    o1.f9_1, o1.f9_2a, o1.f10_1, a0, a1a, ad, ae⟩
  have a3 : FamilyComparisonProposition := nJ
    (nK up ins o0.coefficientRingProperties₂ o0.weightRingProperties₂ o1.fake hroots o1.recognition o1.f9_lev o1.f9_1 o1.f9_2a o1.f10_1)
    (nL up ins o0.coefficientRingProperties₂ o0.weightRingProperties₂ o1.fake hroots o1.recognition o1.f9_lev o1.f9_1 o1.f9_2a)
    (nP up ins o0.coefficientRingProperties₂ o0.weightRingProperties₂ o1.fake hroots o1.recognition o1.f9_lev o1.f9_1 o1.f9_2a o1.f10_1)
    (nS up ins o0.coefficientRingProperties₂ o0.weightRingProperties₂ o1.fake hroots o1.recognition o1.f9_lev o1.f9_1 o1.f9_2a o1.f10_1)
    up ins o0.coefficientRingProperties₂ o0.weightRingProperties₂ o1.fake o1.f10_1
  exact ⟨{ f11_1 := a11, slice := asl, f11_2a := a2a, f11_2b := a2b, f12_0 := a0, f12_1a := a1a,
           cyclicDescentOfFixedComponent := a1, f12_3 := a3 }, aB⟩

end ArtinGalois.Fam.SecondComposition
