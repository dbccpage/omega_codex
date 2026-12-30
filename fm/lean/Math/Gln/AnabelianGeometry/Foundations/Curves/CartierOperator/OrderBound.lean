import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.CartierOperator.LocalDifferentials
import Gln.AnabelianGeometry.Foundations.Curves.Curves.RiemannHurwitz.PlacesInExtensions

namespace PadicSections
namespace G
open PadicSections.B PadicSections.O PadicSections.V PadicSections.Z

section
variable {k F E₁ E : Type} [Field k] [Field F] [Algebra k F] [Field E₁] [Algebra k E₁]
  [Algebra F E₁] [IsScalarTower k F E₁] [Field E] [Algebra k E] [Algebra E₁ E]
  [IsScalarTower k E₁ E]

theorem pull_pull_smul_smul_differential (g h : F) (t : F) :
    pull E (pull E₁ (g • h • dd (k := k) t)) =
      (algebraMap E₁ E (algebraMap F E₁ g) * algebraMap E₁ E (algebraMap F E₁ h)) •
        dd (k := k) (algebraMap E₁ E (algebraMap F E₁ t)) := by
  rw [LinearMap.map_smul, LinearMap.map_smul, ← algebraMap_smul E₁ g, ← algebraMap_smul E₁ h,
    LinearMap.map_smul, LinearMap.map_smul]
  simp only [pull, KaehlerDifferential.map_D]
  rw [← algebraMap_smul E (algebraMap F E₁ g), ← algebraMap_smul E (algebraMap F E₁ h), smul_smul]

theorem exists_ramificationIndex_tower [FiniteDimensional F E₁] [FiniteDimensional E₁ E]
    (hUF : ∀ V : HPlace k F, ∃ t, IsUnif V t) (hDF : ∀ f : F, f ≠ 0 → ∃ D : HDiv k F, IsDivOf k F f D)
    (hU1 : ∀ V : HPlace k E₁, ∃ t, IsUnif V t) (hD1 : ∀ f : E₁, f ≠ 0 → ∃ D : HDiv k E₁, IsDivOf k E₁ f D)
    (hUE : ∀ V : HPlace k E, ∃ t, IsUnif V t) (hDE : ∀ f : E, f ≠ 0 → ∃ D : HDiv k E, IsDivOf k E f D)
    (W : HPlace k E) : ∃ e : ℤ, 0 < e ∧ ∀ a : F, a ≠ 0 →
      PlaceOrder₂ W (algebraMap E₁ E (algebraMap F E₁ a)) = e * PlaceOrder₂ (PlaceRestriction₄ (PlaceRestriction₄ (F := E₁) W)) a := by
  obtain ⟨e2, he2, h2⟩ := exists_placeOrder_algebraMap_eq_mul hU1 hD1 hUE hDE W
  obtain ⟨e1, he1, h1⟩ := exists_placeOrder_algebraMap_eq_mul hUF hDF hU1 hD1 (PlaceRestriction₄ (F := E₁) W)
  refine ⟨e2 * e1, mul_pos he2 he1, fun a ha => ?_⟩
  rw [h2 _ ((map_ne_zero _).2 ha), h1 a ha, mul_assoc]

end
end G
end PadicSections
