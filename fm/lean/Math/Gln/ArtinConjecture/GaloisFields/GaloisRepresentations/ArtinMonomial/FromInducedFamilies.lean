import Gln.ArtinConjecture.GaloisFields.GaloisRepresentations.ArtinMonomial.IrreducibleNormPairing
import Gln.ArtinConjecture.GaloisFields.Statements.LocalConstants.Propositions
set_option autoImplicit false
open NumberField IsDedekindDomain
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.ArtinFiniteLevels
set_option linter.unusedSectionVars false
open DworkFamily.St (Qb AbsGaloisRat Fld Gal Zb)
open ArtinGalois.Aut ArtinGalois.Par ArtinGalois.Pair ArtinGalois.LocalGlobalCompatibilityInputs ArtinGalois.E

theorem artMono (hM : Main) (hB : ArtinGalois.BaseChangeIntermediate.Base) (hO : Ops) (hAI : ArtinGalois.ArtinFamilyInduction.ArtinInductionCompatibility) : ArtinFamilyMonomial := by
  intro a₀ ε r hL F _ n ρ hρ
  refine ⟨exists_ofArtin ρ hρ, fun A hA => ⟨mono hM hO.1 hAI hL ρ hρ A hA, fun hirr => ?_⟩⟩
  obtain ⟨L, hf, hG, h1⟩ := level ρ hρ
  obtain ⟨a, hd, hbd, hdt⟩ := exists_artin_datum_bounded hM hO.1 hL hG hρ h1 hA
  exact ⟨mono hM hO.1 hAI hL ρ hρ A hA, hA.1.symm ▸ hirr.1, a, hd, hbd,
    pair_irr hM hB hO.1 hO.2.1 hO.2.2.2.1 hAI hL hG hρ h1 hirr hdt⟩

theorem artinMonomialReduction_of (h : ArtinGalois.BaseChangeIntermediate.Base → Main → ArtinGalois.ArtinFamilyInduction.ArtinInductionCompatibility) : ArtinGalois.EN.ArtinMonomialReduction :=
  fun hM hB hO => artMono hM hB hO (h hB hM)

end ArtinGaloisProofs.ArtinFiniteLevels
end
