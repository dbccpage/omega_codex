import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.InducedAutomorphy.CharacterUnramified
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.InducedAutomorphy.RegularWeights
import Gln.ArtinConjecture.GaloisFields.GaloisRepresentations.BasePoint.InducedHodgeTate
set_option autoImplicit false
open scoped NumberField Pointwise Matrix
open DworkFamily.St ArtinGalois.Data
noncomputable section
namespace ArtinGaloisProofs.StepWeightsRepresentation
variable {p : ℕ} [Fact p.Prime]

theorem isInd_indRep {kf Mf : Fld} {s : Fin p → AbsGaloisRat} {ψ : Rep p 1} (hψ : IsRep Mf ψ) (cos : Cosets kf Mf s) :
    RegularReciprocity.IsInd kf Mf s ψ (IndRep s Mf ψ) := by
  have uniq : ∀ a b g, (s a)⁻¹ * g ∈ Gal Mf → (s b)⁻¹ * g ∈ Gal Mf → a = b := by
    intro a b g ha hb
    refine cos.2.1 a b ?_
    have : (s a)⁻¹ * s b = ((s a)⁻¹ * g) * ((s b)⁻¹ * g)⁻¹ := by group
    rw [this]; exact mul_mem ha (inv_mem hb)
  refine ⟨⟨cos.1, fun g hg => ?_⟩, LinearEquiv.piCongrRight fun _ =>
    (LinearEquiv.funUnique (Fin 1) (Ql p) (Ql p)).symm, ?_⟩
  · obtain ⟨a, ha⟩ := cos.2.2 g hg
    exact ⟨a, ha, fun b hb => uniq b a g hb ha⟩
  · intro g hg v i i' hii
    funext j
    have hj : j = 0 := Subsingleton.elim _ _
    subst hj
    simp only [LinearEquiv.piCongrRight_apply, LinearEquiv.funUnique_symm_apply]
    rw [ArtinGaloisProofs.InducedHodgeTateWeightStep.val_indRep hψ cos hg]
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_one]
    rw [Finset.sum_eq_single i']
    · simp only [ArtinGaloisProofs.InducedHodgeTateWeightStep.mat, if_pos hii]
      rfl
    · intro b _ hb
      simp only [ArtinGaloisProofs.InducedHodgeTateWeightStep.mat]
      rw [if_neg, zero_mul]
      intro hm
      refine hb (cos.2.1 b i' ?_)
      rw [show (s b)⁻¹ * s i' = ((s i)⁻¹ * g * s b)⁻¹ * ((s i)⁻¹ * g * s i') by group]
      exact mul_mem (inv_mem hm) hii
    · intro h; exact absurd (Finset.mem_univ _) h

end ArtinGaloisProofs.StepWeightsRepresentation
