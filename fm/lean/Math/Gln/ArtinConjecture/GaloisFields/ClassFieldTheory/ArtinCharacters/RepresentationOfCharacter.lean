import Gln.ArtinConjecture.GaloisFields.ClassFieldTheory.ArtinCharacters.SphericalGL1Forms
set_option autoImplicit false
open NumberField Filter
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.ClassFieldTheoryCharacters
set_option linter.unusedSectionVars false
variable {F : DworkFamily.St.Fld} [NumberField F]

def rhoOf (ψ : ↥(CharactersWithLocalConditions.Gal F) →* ℂˣ) : DworkFamily.St.AbsGaloisRat → GL (Fin 1) ℂ := fun g =>
  if h : g ∈ CharactersWithLocalConditions.Gal F then Matrix.GeneralLinearGroup.scalar (Fin 1) (ψ ⟨g, h⟩) else 1

theorem rhoOf_mem (ψ : ↥(CharactersWithLocalConditions.Gal F) →* ℂˣ) {g : DworkFamily.St.AbsGaloisRat} (h : g ∈ CharactersWithLocalConditions.Gal F) :
    rhoOf ψ g = Matrix.GeneralLinearGroup.scalar (Fin 1) (ψ ⟨g, h⟩) := dif_pos h

theorem artinRep_rhoOf_of_continuous (ψ : ↥(CharactersWithLocalConditions.Gal F) →* ℂˣ) (hc : Continuous ψ) : ArtinGalois.Aut.ArtinRep F (rhoOf ψ) := by
  refine ⟨fun a ha b hb => ?_, ?_⟩
  · rw [rhoOf_mem ψ (show a * b ∈ CharactersWithLocalConditions.Gal F from (CharactersWithLocalConditions.Gal F).mul_mem ha hb), rhoOf_mem ψ (show a ∈ CharactersWithLocalConditions.Gal F from ha),
      rhoOf_mem ψ (show b ∈ CharactersWithLocalConditions.Gal F from hb), ← map_mul, ← map_mul]; rfl
  · refine continuousOn_iff_continuous_domRestrict.2 ?_
    have e : (DworkFamily.St.Gal F : Set DworkFamily.St.AbsGaloisRat).domRestrict
        (fun g => ((rhoOf ψ g : GL (Fin 1) ℂ) : Matrix (Fin 1) (Fin 1) ℂ)) =
        fun g => Matrix.scalar (Fin 1) ((ψ ⟨g.1, g.2⟩ : ℂˣ) : ℂ) := by
      funext g
      simp only [Set.domRestrict]
      rw [rhoOf_mem ψ (show g.1 ∈ CharactersWithLocalConditions.Gal F from g.2)]
      rfl
    rw [e]
    simp only [Matrix.scalar_apply]
    exact Continuous.matrix_diagonal (continuous_pi fun _ =>
      Units.continuous_val.comp (hc.comp (continuous_subtype_val.subtype_mk _)))

theorem chi_rhoOf (ψ : ↥(CharactersWithLocalConditions.Gal F) →* ℂˣ) (hc : Continuous ψ) : chi (rhoOf ψ) (artinRep_rhoOf_of_continuous ψ hc) = ψ := by
  ext g
  rw [chi_val, rhoOf_mem ψ g.2]
  simp

end ArtinGaloisProofs.ClassFieldTheoryCharacters
