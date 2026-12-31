import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.SUnits.OrderAtPlace

noncomputable section

namespace PadicSections
namespace G
namespace KummerReductionSourceData

variable {ka K' : Type} [Field ka] [Field K'] [Algebra ka K']

theorem isUnitOffPlaces_one (S : Set (ValuationSubring K')) : IsUnitOffPlaces (ka := ka) S (1 : K') :=
  ⟨one_ne_zero, fun v _ _ => map_one _⟩

theorem isUnitOffPlaces_mul {S : Set (ValuationSubring K')} {x y : K'} (hx : IsUnitOffPlaces (ka := ka) S x)
    (hy : IsUnitOffPlaces (ka := ka) S y) : IsUnitOffPlaces (ka := ka) S (x * y) :=
  ⟨mul_ne_zero hx.1 hy.1, fun v hv hvS => by rw [map_mul, hx.2 v hv hvS, hy.2 v hv hvS, one_mul]⟩

theorem isUnitOffPlaces_inv {S : Set (ValuationSubring K')} {x : K'} (hx : IsUnitOffPlaces (ka := ka) S x) :
    IsUnitOffPlaces (ka := ka) S x⁻¹ :=
  ⟨inv_ne_zero hx.1, fun v hv hvS => by rw [map_inv₀, hx.2 v hv hvS, inv_one]⟩

theorem isUnitOffPlaces_zpow {S : Set (ValuationSubring K')} {x : K'} (hx : IsUnitOffPlaces (ka := ka) S x)
    (n : ℤ) : IsUnitOffPlaces (ka := ka) S (x ^ n) :=
  ⟨zpow_ne_zero n hx.1, fun v hv hvS => by rw [map_zpow₀, hx.2 v hv hvS, one_zpow]⟩

theorem isUnitOffPlaces_prod {S : Set (ValuationSubring K')} {r : ℕ} {u : Fin r → K'}
    (hu : ∀ i, IsUnitOffPlaces (ka := ka) S (u i)) (a : Fin r → ℤ) (t : Finset (Fin r)) :
    IsUnitOffPlaces (ka := ka) S (∏ i ∈ t, u i ^ a i) := by
  classical
  induction t using Finset.induction_on with
  | empty => rw [Finset.prod_empty]; exact isUnitOffPlaces_one S
  | insert j t hj ih =>
    rw [Finset.prod_insert hj]
    exact isUnitOffPlaces_mul (isUnitOffPlaces_zpow (hu j) (a j)) ih

theorem order_prod_at_place (hF : B.IsFunField ka K') {v : ValuationSubring K'}
    (hv : v ∈ PlacesOverSubfield (K := K') ka) {r : ℕ} {u : Fin r → K'} (hu : ∀ i, u i ≠ 0) (a : Fin r → ℤ)
    (t : Finset (Fin r)) :
    OrderAtValuationSubring₂ v (∏ i ∈ t, u i ^ a i) = ∑ i ∈ t, a i * OrderAtValuationSubring₂ v (u i) := by
  classical
  induction t using Finset.induction_on with
  | empty => rw [Finset.prod_empty, Finset.sum_empty]; exact orderAtValuationSubring₂_one hF hv
  | insert j t hj ih =>
    have hP : ∏ i ∈ t, u i ^ a i ≠ 0 := Finset.prod_ne_zero_iff.2 fun i _ => zpow_ne_zero _ (hu i)
    rw [Finset.prod_insert hj, Finset.sum_insert hj,
      orderAtValuationSubring₂_mul hF hv (zpow_ne_zero _ (hu j)) hP, orderAtValuationSubring₂_zpow hF hv (hu j), ih]

end KummerReductionSourceData
end G
end PadicSections
