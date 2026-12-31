import Gln.ArtinConjecture.GaloisFields.Statements.ConditionalStatements.MackeyFormula
import Gln.ArtinConjecture.GaloisFields.GaloisRepresentations.MackeyFormula.FinitePlaces
import Gln.ArtinConjecture.GaloisFields.GaloisRepresentations.MackeyFormula.InfinitePlaces
import Gln.ArtinConjecture.GaloisFields.Statements.LocalConstants.Propositions
set_option autoImplicit false
open NumberField
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.MackeyFormulaFamilies
open ArtinGalois.Par ArtinGalois.BaseChangeIntermediate

theorem nMackeyF_of (hI : ArtinGalois.InducedFamilyCharacter.IndTr) : ArtinGalois.EN.NMackeyF := by
  unfold ArtinGalois.EN.NMackeyF MackeyF ForAllExtensionPairs
  intro hL F K₁ K₂ _ _ _ _ _ _ _ _ d φ₁ φ ψ θ h1 h2 h3
  choose ρ hρ using h3
  refine ⟨fun w => ?_, fun w hw => ?_, fun w hw => ?_⟩
  · rw [Finset.univ_unique, Finset.sum_singleton]
    exact fin_part hL.2.1 hI d φ₁ φ ψ θ h1 h2 ρ hρ w
  · rw [Finset.univ_unique, Finset.sum_singleton]
    exact inf_re d φ₁ φ ψ θ h1 h2 ρ hρ w hw
  · rw [Finset.univ_unique, Finset.sum_singleton]
    exact inf_co d φ₁ φ ψ θ h1 h2 ρ hρ w hw
end ArtinGaloisProofs.MackeyFormulaFamilies


theorem ArtinGalois.ConditionalReductions.nMackeyF_holds : ArtinGalois.ConditionalReductions.NMackeyF := ArtinGaloisProofs.MackeyFormulaFamilies.nMackeyF_of
