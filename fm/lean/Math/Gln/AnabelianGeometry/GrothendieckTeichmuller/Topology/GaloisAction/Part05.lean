import Gln.AnabelianGeometry.GrothendieckTeichmuller.Statements.GaloisAction.Topology

namespace PadicSections.GrothendieckTeichmullerTheory.GaloisActionOnCovers

section
variable {E B I : Type} [TopologicalSpace E] [TopologicalSpace B] [TopologicalSpace I]

theorem apply_trivialization_symm (f : E → B) {U : Set B} (H : f ⁻¹' U ≃ₜ U × I)
    (hH : ∀ e, (H e).1.1 = f e) (c : U × I) : f (H.symm c).1 = c.1.1 := by
  rw [← hH, H.apply_symm_apply]

theorem trivialization_symm_mk_snd (f : E → B) {U : Set B} (H : f ⁻¹' U ≃ₜ U × I)
    (hH : ∀ e, (H e).1.1 = f e) (e : f ⁻¹' U) (u : U) (hu : u.1 = f e.1) :
    H.symm (u, (H e).2) = e := by
  rw [H.symm_apply_eq]
  exact Prod.ext (Subtype.ext (by rw [hH]; exact hu)) rfl

theorem trivialization_snd_symm (f : E → B) {U : Set B} (H : f ⁻¹' U ≃ₜ U × I)
    (c : U × I) (hm : (H.symm c).1 ∈ f ⁻¹' U) : (H ⟨(H.symm c).1, hm⟩).2 = c.2 := by
  have : (⟨(H.symm c).1, hm⟩ : f ⁻¹' U) = H.symm c := Subtype.ext rfl
  rw [this, H.apply_symm_apply]

end

end PadicSections.GrothendieckTeichmullerTheory.GaloisActionOnCovers
