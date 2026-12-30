import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.InducedAutomorphy.AttachedRepresentation
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.InducedAutomorphy.ConjugateSelfDual
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.InducedAutomorphy.InducedIrreducible
set_option autoImplicit false
open scoped NumberField
open NumberField DworkFamily.St ArtinGalois.Data
noncomputable section
namespace ArtinGaloisProofs.StepWeightsRepresentation
variable {p : ℕ} [Fact p.Prime]

theorem stepW_map_neg (b κ : ℕ) : (stepWeights b κ).map (fun m : ℤ => -m) = stepWeights b κ := by
  unfold stepWeights
  have hs : (Finset.Icc (-(b : ℤ)) b).val.map (fun j => -j) = (Finset.Icc (-(b : ℤ)) b).val := by
    apply (Multiset.Nodup.ext ((Finset.Icc _ _).nodup.map neg_injective) (Finset.Icc _ _).nodup).2
    intro x
    simp only [Multiset.mem_map, Finset.mem_val, Finset.mem_Icc]
    constructor
    · rintro ⟨y, ⟨h1, h2⟩, rfl⟩
      constructor <;> omega
    · rintro ⟨h1, h2⟩
      exact ⟨-x, ⟨by omega, by omega⟩, by simp⟩
  conv_rhs => rw [← hs]
  rw [Multiset.map_map, Multiset.map_map]
  congr 1
  funext j
  simp [neg_mul]

theorem inf_step {K : Fld} [NumberField K] (ι : Ql p ≃+* ℂ) {φ : RamanujanSelberg.G K p → ℂ} (e : ℤ) (he : e = (p : ℤ) - 1)
    (b κ : ℕ) (hw : RegularReciprocity.St.Wt ι φ e (fun _ => stepWeights b κ)) :
    ∀ τ : K →+* ℂ, RamanujanSelberg.HasInfinitesimalCharacter τ φ ((stepWeights b κ).map fun a : ℤ => (a : ℂ)) := by
  intro τ
  obtain ⟨j, rfl⟩ := exists_j K ι τ
  have key : (stepWeights b κ).map (fun m : ℤ => ((p : ℂ) - 1 - (e : ℂ)) / 2 - (m : ℂ)) =
      ((stepWeights b κ).map (fun m : ℤ => -m)).map (fun a : ℤ => (a : ℂ)) := by
    rw [Multiset.map_map]
    congr 1
    funext m
    simp only [Function.comp_apply, he]
    push_cast
    ring
  rw [stepW_map_neg] at key
  rw [← key]
  exact hw j

theorem semisimple_of_irreducible₁₁ {K : Fld} {n : ℕ} {r : Rep p n} (h : RegularReciprocity.St.Irr K r) : RegularReciprocity.St.IsSemisimpleOver K r := by
  intro V hV
  rcases h V hV with rfl | rfl
  · exact ⟨⊤, fun g _ v _ => Submodule.mem_top, isCompl_bot_top⟩
  · refine ⟨⊥, fun g _ v hv => ?_, isCompl_top_bot⟩
    rw [Submodule.mem_bot] at hv ⊢
    rw [hv, Matrix.mulVec_zero]

end ArtinGaloisProofs.StepWeightsRepresentation
