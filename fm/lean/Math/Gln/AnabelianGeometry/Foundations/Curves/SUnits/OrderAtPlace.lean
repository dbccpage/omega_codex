import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.SUnits.Defs
import Gln.AnabelianGeometry.Foundations.WildCovers.ZeroDivisorDegree.ExistenceOfZero
import Gln.AnabelianGeometry.Foundations.WildCovers.LaurentExpansion.DiscretePlaces
import Gln.AnabelianGeometry.Foundations.WildCovers.BasePoints.Uniformizer
import Gln.AnabelianGeometry.Foundations.WildCovers.BasePoints.RationalValues

noncomputable section

namespace PadicSections
namespace G
namespace KummerReductionSourceData

variable {ka K' : Type} [Field ka] [Field K'] [Algebra ka K']

def PlaceOfMemPlaces (v : ValuationSubring K') (hv : v ∈ PlacesOverSubfield (K := K') ka) : B.HPlace ka K' :=
  ⟨v, hv.2, hv.1⟩

theorem constant_of_forall_valuation_eq_one (hF : B.IsFunField ka K') {u : K'}
    (hu : ∀ v ∈ PlacesOverSubfield (K := K') ka, v.valuation u = 1) : ∃ z : ka, u = algebraMap ka K' z := by
  by_contra h
  have htr : Transcendental ka u := fun halg => by
    obtain ⟨c, hc⟩ := hF.2.2 u halg
    exact h ⟨c, hc.symm⟩
  obtain ⟨Q, hQ⟩ := PadicSections.Y.exists_zero_of_transcendental₂ htr
  have h1 := hu Q.1 ⟨Q.2.2, Q.2.1⟩
  rw [h1] at hQ
  exact lt_irrefl _ hQ

open Classical in
def ChosenUniformizerAt (v : ValuationSubring K') : K' :=
  if h : ∃ t : K', v.valuation t < 1 ∧ ∀ a : K', v.valuation a < 1 → v.valuation a ≤ v.valuation t
  then Classical.choose h else 0

open Classical in
def OrderAtValuationSubring₂ (v : ValuationSubring K') (x : K') : ℤ :=
  if h : ∃ n : ℤ, v.valuation x = v.valuation (ChosenUniformizerAt v) ^ n then Classical.choose h else 0

theorem chosenUniformizerAt_spec (hF : B.IsFunField ka K') {v : ValuationSubring K'}
    (hv : v ∈ PlacesOverSubfield (K := K') ka) : B.IsUnif (PlaceOfMemPlaces v hv) (ChosenUniformizerAt v) := by
  obtain ⟨t, ht⟩ := PadicSections.Y.exists_isUnif_of_isFunField₆ hF (PlaceOfMemPlaces v hv)
  have h : ∃ t : K', v.valuation t < 1 ∧ ∀ a : K', v.valuation a < 1 → v.valuation a ≤ v.valuation t :=
    ⟨t, ht⟩
  unfold ChosenUniformizerAt
  rw [dif_pos h]
  exact Classical.choose_spec h

theorem orderAtValuationSubring₂_spec (hF : B.IsFunField ka K') {v : ValuationSubring K'}
    (hv : v ∈ PlacesOverSubfield (K := K') ka) {x : K'} (hx : x ≠ 0) :
    v.valuation x = v.valuation (ChosenUniformizerAt v) ^ OrderAtValuationSubring₂ v x := by
  have h : ∃ n : ℤ, v.valuation x = v.valuation (ChosenUniformizerAt v) ^ n :=
    PadicSections.Y.B_disc hF (PlaceOfMemPlaces v hv) (chosenUniformizerAt_spec hF hv) hx
  unfold OrderAtValuationSubring₂
  rw [dif_pos h]
  exact Classical.choose_spec h

theorem orderAtValuationSubring₂_eq (hF : B.IsFunField ka K') {v : ValuationSubring K'}
    (hv : v ∈ PlacesOverSubfield (K := K') ka) {x : K'} (hx : x ≠ 0) {n : ℤ}
    (h : v.valuation x = v.valuation (ChosenUniformizerAt v) ^ n) : OrderAtValuationSubring₂ v x = n := by
  have ht := chosenUniformizerAt_spec hF hv
  have hne : v.valuation (ChosenUniformizerAt v) ≠ 0 := B.Voc_unif_ne_zero _ ht
  exact zpow_right_injective₀ (zero_lt_iff.mpr hne) (ne_of_lt ht.1)
    ((orderAtValuationSubring₂_spec hF hv hx).symm.trans h)

theorem orderAtValuationSubring₂_mul (hF : B.IsFunField ka K') {v : ValuationSubring K'}
    (hv : v ∈ PlacesOverSubfield (K := K') ka) {x y : K'} (hx : x ≠ 0) (hy : y ≠ 0) :
    OrderAtValuationSubring₂ v (x * y) = OrderAtValuationSubring₂ v x + OrderAtValuationSubring₂ v y := by
  have hne : v.valuation (ChosenUniformizerAt v) ≠ 0 := B.Voc_unif_ne_zero _ (chosenUniformizerAt_spec hF hv)
  apply orderAtValuationSubring₂_eq hF hv (mul_ne_zero hx hy)
  rw [map_mul, orderAtValuationSubring₂_spec hF hv hx, orderAtValuationSubring₂_spec hF hv hy, zpow_add₀ hne]

theorem orderAtValuationSubring₂_inv (hF : B.IsFunField ka K') {v : ValuationSubring K'}
    (hv : v ∈ PlacesOverSubfield (K := K') ka) {x : K'} (hx : x ≠ 0) :
    OrderAtValuationSubring₂ v x⁻¹ = - OrderAtValuationSubring₂ v x := by
  apply orderAtValuationSubring₂_eq hF hv (inv_ne_zero hx)
  rw [map_inv₀, orderAtValuationSubring₂_spec hF hv hx, zpow_neg]

theorem orderAtValuationSubring₂_one (hF : B.IsFunField ka K') {v : ValuationSubring K'}
    (hv : v ∈ PlacesOverSubfield (K := K') ka) : OrderAtValuationSubring₂ v (1 : K') = 0 := by
  apply orderAtValuationSubring₂_eq hF hv one_ne_zero
  rw [map_one, zpow_zero]

theorem orderAtValuationSubring₂_zpow (hF : B.IsFunField ka K') {v : ValuationSubring K'}
    (hv : v ∈ PlacesOverSubfield (K := K') ka) {x : K'} (hx : x ≠ 0) (n : ℤ) :
    OrderAtValuationSubring₂ v (x ^ n) = n * OrderAtValuationSubring₂ v x := by
  apply orderAtValuationSubring₂_eq hF hv (zpow_ne_zero n hx)
  rw [map_zpow₀, orderAtValuationSubring₂_spec hF hv hx, ← zpow_mul, mul_comm]

theorem orderAtValuationSubring₂_const (hF : B.IsFunField ka K') {v : ValuationSubring K'}
    (hv : v ∈ PlacesOverSubfield (K := K') ka) {z : ka} (hz : z ≠ 0) : OrderAtValuationSubring₂ v (algebraMap ka K' z) = 0 := by
  apply orderAtValuationSubring₂_eq hF hv ((map_ne_zero _).2 hz)
  rw [zpow_zero]
  exact PadicSections.Y.place_valuation_algebraMap_eq_one₂₇ (PlaceOfMemPlaces v hv) hz

theorem placeValuation_val_one (hF : B.IsFunField ka K') {v : ValuationSubring K'}
    (hv : v ∈ PlacesOverSubfield (K := K') ka) {x : K'} (hx : x ≠ 0) (h : OrderAtValuationSubring₂ v x = 0) :
    v.valuation x = 1 := by
  rw [orderAtValuationSubring₂_spec hF hv hx, h, zpow_zero]

end KummerReductionSourceData
end G
end PadicSections
