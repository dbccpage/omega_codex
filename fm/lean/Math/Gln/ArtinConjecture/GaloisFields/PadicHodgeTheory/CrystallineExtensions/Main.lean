import Gln.ArtinConjecture.GaloisFields.PadicHodgeTheory.CrystallineExtensions.ExtensionCriterion
import Gln.ArtinConjecture.GaloisFields.PadicHodgeTheory.DeRhamFamilies.ImplicationsFamilyFibres
import Gln.ArtinConjecture.GaloisFields.PadicHodgeTheory.DeRhamFamilies.AllPrimes

set_option autoImplicit false
set_option maxHeartbeats 800000

open PadicHodge PadicHodge.G PadicHodge.W ArtinSoluble.P ArtinGalois.TateSenFontaineInputs Filter Topology
open scoped TensorProduct

attribute [-instance] DworkFamily.St.instAlgebraPadicIntBdR DworkFamily.St.instCommRingBdR

theorem ArtinGalois.DeRhamStatementsOfTateInputs.positiveWeightExtensionOfTateSen_holds {p : ℕ} [Fact p.Prime] : @ArtinGalois.DeRhamStatementsOfTateInputs.PositiveWeightExtensionOfTateSen p _ := by
  intro hTate hT1 hT2 hT3 hR f H U _ _ _ ρ m η _ hf hρ hTri hcr hgen hw c hc
  obtain ⟨b0, ht⟩ := hTri
  obtain ⟨n, r, ⟨b, hr⟩, hrc, W, hW⟩ := hcr
  obtain ⟨e, he, hav⟩ := ArtinGaloisProofs.CrystallineDeRhamInclusion.all_exp hT1 hT2 hT3 hR hTate hρ η b0 ht hw b r hr hf hgen hrc W hW c hc
  choose y hyφ hy using fun i => ArtinGaloisProofs.CrystallineDeRhamInclusion.mem_EBe_iff.1 (he i)
  refine ArtinGaloisProofs.CrystallineDeRhamInclusion.crys_ext b r hr hrc W hW c hc y fun g hg i => ArtinGaloisProofs.CrystallineDeRhamInclusion.jQ_injective ?_
  rw [AlgHom.commutes]
  refine Eq.trans ?_ (congrFun (hav g hg) i)
  simp only [map_sub, map_sum, map_smul, ← ArtinGaloisProofs.CrystallineDeRhamInclusion.jQ_equivariant, hy, Pi.sub_apply, ArtinGaloisProofs.CrystallineDeRhamInclusion.vectorAction_apply]

theorem ArtinGalois.PadicHodgeTateDualityStatements.extPosWeightsOfInputsAllPrimes_holds : ArtinGalois.PadicHodgeTateDualityStatements.ExtPosWeightsOfInputsAllPrimes := fun q _ => ArtinGalois.DeRhamStatementsOfTateInputs.positiveWeightExtensionOfTateSen_holds
