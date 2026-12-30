import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.LogarithmicForms.ArtinRingStatements
import Gln.AnabelianGeometry.Foundations.Curves.Curves.RiemannRoch.Main02

noncomputable section

namespace PadicSections
namespace G
open PadicSections.B PadicSections.O

theorem hOm_holds : RegularFormBasisCard := by
  intro k F _ _ _ _ g hF hg
  obtain ⟨hfd, hr⟩ := PadicSections.V.holomorphicForms_dim_eq_genus_algClosed k F hF g hg
  obtain ⟨b, hbs, hspan, hli⟩ :=
    exists_linearIndependent k {ω : KaehlerDifferential k F | FormIn (0 : HDiv k F) ω}
  have hsp : Submodule.span k (Set.range ((↑) : b → KaehlerDifferential k F)) =
      BoundedPoleForms k F (0 : HDiv k F) := by
    rw [Subtype.range_coe]; exact hspan
  let B : Module.Basis b k (BoundedPoleForms k F (0 : HDiv k F)) :=
    (Module.Basis.span hli).map (LinearEquiv.ofEq _ _ hsp)
  have : Finite b := Module.Finite.finite_basis B
  let _ : Fintype b := Fintype.ofFinite b
  have hcard : Fintype.card b = g := by rw [← Module.finrank_eq_card_basis B, hr]
  let e : b ≃ Fin g := Fintype.equivFinOfCardEq hcard
  refine ⟨fun i => ((e.symm i : b) : KaehlerDifferential k F), ?_, ?_, ?_⟩
  · exact hli.comp _ e.symm.injective
  · intro i; exact hbs (e.symm i).2
  · intro η hη
    have h1 : η ∈ BoundedPoleForms k F (0 : HDiv k F) := Submodule.subset_span hη
    rw [← hsp] at h1
    refine Submodule.span_mono ?_ h1
    rintro _ ⟨x, rfl⟩
    exact ⟨e x, by simp⟩

end G
end PadicSections

end
