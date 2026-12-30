import Mathlib
import Gln.AnabelianGeometry.Foundations.FieldTheory.AutomorphismExtension.Places

noncomputable section

namespace PadicSections
namespace G

open PadicSections.B

theorem place_ext_of_mem_iff₄ {k L : Type} [Field k] [Field L] [Algebra k L] {V W : HPlace k L}
    (h : ∀ x, x ∈ V.1 ↔ x ∈ W.1) : V = W :=
  Subtype.ext (by ext x; exact h x)

theorem placeComapAut_mem_of_symm_mem {k L : Type} [Field k] [Field L] [Algebra k L] (S : Set (HPlace k L))
    (hS : S.Finite) (σ : L ≃+* L)
    (h1 : ∀ c : k, ∃ c' : k, σ.symm (algebraMap k L c) = algebraMap k L c')
    (h2 : ∀ c : k, ∃ c' : k, σ (algebraMap k L c) = algebraMap k L c')
    (hf : ∀ V ∈ S, PlaceComapAut σ.symm h1 V ∈ S) : ∀ V ∈ S, PlaceComapAut σ h2 V ∈ S := by
  have : Finite S := hS.to_subtype
  let g : S → S := fun V => ⟨PlaceComapAut σ.symm h1 V.1, hf V.1 V.2⟩
  have hg : Function.Injective g := by
    intro V W hVW
    have hVW' : PlaceComapAut σ.symm h1 V.1 = PlaceComapAut σ.symm h1 W.1 := congrArg Subtype.val hVW
    apply Subtype.ext
    apply place_ext_of_mem_iff₄
    intro x
    have := congrArg (fun P : HPlace k L => σ x ∈ P.1) hVW'
    simp only [placeComapAut_mem, RingEquiv.symm_apply_apply] at this
    exact this.to_iff
  have hsurj := Finite.injective_iff_surjective.mp hg
  intro V hV
  obtain ⟨W, hW⟩ := hsurj ⟨V, hV⟩
  have hW' : PlaceComapAut σ.symm h1 W.1 = V := congrArg Subtype.val hW
  have : PlaceComapAut σ h2 V = W.1 := by
    apply place_ext_of_mem_iff₄
    intro x
    rw [placeComapAut_mem, ← hW', placeComapAut_mem, RingEquiv.symm_apply_apply]
  rw [this]; exact W.2

end G
end PadicSections
