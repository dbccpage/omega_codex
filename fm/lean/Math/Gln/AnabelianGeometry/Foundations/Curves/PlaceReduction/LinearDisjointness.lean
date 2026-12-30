import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.PlaceReduction.NonconstantElement
import Gln.AnabelianGeometry.Foundations.Curves.PlaceReduction.LinearIndependence

noncomputable section

namespace PadicSections.G.ThetaVarieties

theorem constantExtensionLinearDisjoint_holds : ConstantExtensionLinearDisjoint₂ := by
  intro p K k Ω _ _ _ _ _ _ _ hp hU C hC
  obtain ⟨-, -, -, hK0, -, hli0, -, -, -, -, -⟩ := hC
  have hliι : ∀ (ι : Type) (b : ι → C.F), (∀ i, b i ∈ C.F₀) → LinearIndependent K b →
      LinearIndependent Ω b := by
    intro ι b hb hbi
    rw [linearIndependent_iff_finset_linearIndependent]
    intro S
    let e := S.equivFin
    have h1 := hli0 S.card (fun j => b (e.symm j)) (fun j => hb _)
      (hbi.comp _ (Subtype.val_injective.comp e.symm.injective))
    have := h1.comp e e.injective
    simpa [Function.comp_def] using this
  have hL : ∀ c ∈ k0 K k Ω, IsIntegral K c := by
    rintro _ ⟨a, rfl⟩
    haveI : Algebra.IsAlgebraic K k := hU.2.1.isAlgebraic
    exact (Algebra.IsIntegral.isIntegral a).map (IsScalarTower.toAlgHom K k Ω)
  intro ι b hb hbi
  exact linearIndependent_of_mem_closure C.F₀ hK0 hliι (k0 K k Ω) hL ι b hb hbi

end PadicSections.G.ThetaVarieties
