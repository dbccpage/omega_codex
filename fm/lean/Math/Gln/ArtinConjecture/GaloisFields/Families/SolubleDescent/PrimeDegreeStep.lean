import Gln.ArtinConjecture.GaloisFields.Families.DescentComponent.Statement
import Gln.ArtinConjecture.GaloisFields.Families.SolubleDescent.BaseCase
import Gln.ArtinConjecture.GaloisFields.Families.FormBaseChange.PlacesBelow
import Gln.ArtinConjecture.GaloisFields.Families.FormBaseChange.PullbackCharacter
import Gln.ArtinConjecture.GaloisFields.Families.SolubleDescent.PowerRootsTransitivity
import Gln.ArtinConjecture.GaloisFields.Families.DescentComponent.AbstractStatement
import Gln.ArtinConjecture.GaloisFields.Families.SolubleDescent.IntermediatePlaces
import Gln.ArtinConjecture.GaloisFields.Families.SolubleDescent.CoefficientIntegrality
set_option autoImplicit false
set_option maxHeartbeats 800000
open NumberField Filter Polynomial
noncomputable section
namespace ArtinGaloisProofs.FamilyInductionStep
open ArtinGalois.Fam ArtinGalois.Fam.SubfieldDescentStep
open DworkFamily.St (Fld Ql AbsGaloisRat Gal)

theorem subfieldDescentAt_of_cyclic_step [CanP] (hUp : Up) (hIns : AutomorphicInputs) (hO : CoefficientRingProperties) (hS : WeightRingProperties) (hTow : BaseChangeTowerProperties) (hT : HeckeBaseChangeHom)
    (hdesc : DescentsExistUnique) (hform : DescentsToralLevelZero) (h130 : DescendedOldformExists) (hF10 : AxisWeightMapUnique)
    (hGL : GermLift) (hLS : LiesSub) (hSP : SatPow) (h63u : SimplePointUniqueComponent) (hLE : SimplePointLimitEigensystem) (hGT : GamTriv) (hDC : ArtinGalois.Fam.FamilyInductionStep.DescComp2)
    {B : Base} {D : Datum B} {c : Coef B} {𝔊 : Loci D c} {φ0 : RamanujanSelberg.G D.K D.N → ℂ} (𝓕 : FamilyThroughAnchor 𝔊 φ0) (A : F0 D)
    (hA : Seed A c φ0) (K1 K2 : Fld) [NumberField K1] [NumberField K2] (h1 : D.kF ≤ K1) (h12 : K1 ≤ K2) (h2 : K2 ≤ D.K)
    (l : ℕ) (hl : l.Prime) (hcyc : ArtinGalois.Data.CycExt l K1 K2) (hsol : Sol K2 D.K)
    (hIH : SubfieldDescentAt 𝓕 A K2 (h1.trans h12) h2) : SubfieldDescentAt 𝓕 A K1 h1 (h12.trans h2) := by
  intro φ1 hφ1 hcoef hroot 𝔊1 hcan1
  have hsol1 : Sol K1 D.K := sol_step hcyc hsol
  obtain ⟨hyp455, -, hφ1'⟩ := h130 B D A c φ0 hA K1 h1 (h12.trans h2) hsol1
  obtain ⟨hyp456, ⟨φ2, hφ2⟩, -⟩ := h130 B D A c φ0 hA K2 (h1.trans h12) h2 hsol
  have hreach : Reach K1 K2 := Relation.ReflTransGen.single ⟨l, hcyc⟩
  have hbc : IsCuspidalBaseChange₃ φ1 φ2 := baseChange_of_isDescent_of_reach hS hdesc hF10 c A K1 K2 h1 h12 h2 hreach φ1 φ2 hφ1 hφ2
  have hroot2 := root_step c K1 K2 h12 h2 hroot
  have hcoef2 := coef_step hIns hTow hSP c A K1 K2 h1 h12 h2 hreach φ1 φ2 hφ1 hbc hcoef
  obtain ⟨𝔊2, hcan2⟩ := hUp.ex B (D.sub K2 (h1.trans h12) h2) c hyp456
  obtain ⟨T2, x2, hcomp2, hpt2, huniq2, -, ⟨hloc2, hfin2, hinj2, het2, hden2⟩, ⟨e2, heTwoInjective, he2x, heTwoAlgebraMap, heTwoPow, g2, hg2, hg2'⟩, -⟩ :=
    hIH φ2 hφ2 hcoef2 hroot2 𝔊2 hcan2
  have hT2 : T2Data 𝔊2 φ2 T2 x2 := ⟨hcomp2, hpt2, huniq2, hloc2, hfin2, hinj2, het2, hden2⟩
  have descentField2 := fun g hg hg' => hGT hUp hIns hO hS hTow hT hdesc hform h130 h63u hLE B D c A φ0 hA K1 K2 h1 h12 h2 l hl
    hcyc hsol φ1 φ2 hφ1 (hφ2) hbc 𝔊2 hcan2 T2 x2 hT2 g hg hg'
  obtain ⟨T, x1, j, hcomp, hpt, huniq, hA1, hjalg, hjx, hjpow⟩ :=
    hDC hUp hIns hO hS hTow hT hdesc hform h130 h63u hLE hLS hSP B D c A φ0 hA K1 K2 h1 h12 h2 l hl hcyc hsol φ1 φ2 hφ1 hφ2
      hbc hcoef hroot 𝔊2 hcan2 T2 x2 hT2 descentField2 𝔊1 hcan1
  obtain ⟨H, C, hCl, hC0, hC9⟩ := hUp.spec B _ c 𝔊1 hyp455 hcan1
  subst hCl
  have hx1O : ∀ a, x1 a ∈ Oof B c.Ep := by
    obtain ⟨χ, -, hp⟩ := hpt
    exact hp.2
  refine ⟨T, x1, hcomp, hpt, huniq, fun w hw => ArtinGaloisProofs.FamilyInductionBase.off_const (D := D.sub K1 h1 (h12.trans h2)) hA.2.1 w hw, hA1,
    partB2 hGL 𝓕 h1 h12 h2 T2 x2 T x1 j hfin2 hA1.2.2.1 hA1.2.2.2.1 hx1O hjalg hjx hjpow e2 heTwoInjective he2x heTwoAlgebraMap heTwoPow g2 hg2,
    fun χ x hχ hev => ArtinGaloisProofs.FamilyInductionBase.system_at (D := D.sub K1 h1 (h12.trans h2)) C hUp.occurringPointsClosed₂ hC0 hC9 hA.2.1 T hcomp.1 χ x hχ hev⟩
end ArtinGaloisProofs.FamilyInductionStep
