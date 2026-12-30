import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.SUnits.Products

noncomputable section

namespace PadicSections
namespace G
namespace KummerReductionSourceData

variable {ka K' : Type} [Field ka] [Field K'] [Algebra ka K']

def OrderVectorOnPlaces (S : Set (ValuationSubring K')) (x : K') : S → ℤ :=
  fun v => OrderAtValuationSubring₂ v.1 x

theorem span_orderVector_eq_image (hF : B.IsFunField ka K') {S : Set (ValuationSubring K')}
    (hSPl : S ⊆ PlacesOverSubfield (K := K') ka) {w : S → ℤ}
    (hw : w ∈ Submodule.span ℤ (OrderVectorOnPlaces S '' {x | IsUnitOffPlaces (ka := ka) S x})) :
    ∃ s, IsUnitOffPlaces (ka := ka) S s ∧ OrderVectorOnPlaces S s = w := by
  induction hw using Submodule.span_induction with
  | mem x hx => obtain ⟨s, hs, rfl⟩ := hx; exact ⟨s, hs, rfl⟩
  | zero =>
    refine ⟨1, isUnitOffPlaces_one S, funext fun v => ?_⟩
    exact orderAtValuationSubring₂_one hF (hSPl v.2)
  | add x y _ _ hx hy =>
    obtain ⟨s, hs, rfl⟩ := hx
    obtain ⟨t, ht, rfl⟩ := hy
    refine ⟨s * t, isUnitOffPlaces_mul hs ht, funext fun v => ?_⟩
    exact orderAtValuationSubring₂_mul hF (hSPl v.2) hs.1 ht.1
  | smul n x _ hx =>
    obtain ⟨s, hs, rfl⟩ := hx
    refine ⟨s ^ n, isUnitOffPlaces_zpow hs n, funext fun v => ?_⟩
    simp only [Pi.smul_apply, smul_eq_mul]
    exact orderAtValuationSubring₂_zpow hF (hSPl v.2) hs.1 n

end KummerReductionSourceData
end G
end PadicSections
