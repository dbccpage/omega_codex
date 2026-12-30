import Mathlib
import Gln.AnabelianGeometry.Foundations.AbelianVarieties.GenericPowerRoots.StatementModuloLattice

noncomputable section

open Classical

open scoped TensorProduct

namespace PadicSections.G.Mv

open PadicSections.G.ThetaVarieties

theorem biformSpaceFiniteDimensional_holds : BiformSpaceFiniteDimensional := by
  intro K Ω _ _ _ C₁ C₂ hC₁ hC₂ Δ₁ Δ₂ D
  have h1 : FiniteDimensional Ω (Δ₁.FormsWithBoundedPoles D.1) := (hC₁.2.1.1 (Δ₁.K₀ + D.1)).1
  have h2 : FiniteDimensional Ω (Δ₂.FormsWithBoundedPoles D.2) := (hC₂.2.1.1 (Δ₂.K₀ + D.2)).1
  let φ := TensorProduct.map (Δ₁.FormsWithBoundedPoles D.1).subtype (Δ₂.FormsWithBoundedPoles D.2).subtype
  have hle : TensorDifferentials Δ₁ Δ₂ D ≤ LinearMap.range φ := by
    rw [TensorDifferentials, Submodule.span_le]
    rintro t ⟨x, hx, x', hx', rfl⟩
    exact ⟨⟨x, hx⟩ ⊗ₜ[Ω] ⟨x', hx'⟩, by simp [φ]⟩
  exact Module.Finite.of_injective (Submodule.inclusion hle) (Submodule.inclusion_injective hle)

end PadicSections.G.Mv
