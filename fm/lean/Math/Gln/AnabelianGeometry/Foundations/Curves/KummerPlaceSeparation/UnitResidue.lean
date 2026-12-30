import Mathlib
import Gln.AnabelianGeometry.Foundations.CurvesGoodReduction.Tower.ValuationRingsAbove
import Gln.AnabelianGeometry.Foundations.Curves.KummerPlaceSeparation.PowerBasis
import Gln.AnabelianGeometry.Foundations.Curves.KummerPlaceSeparation.PlaceDeterminedByRoot

noncomputable section

namespace PadicSections
namespace G

open Polynomial PadicSections.B

variable {E F F' : Type} [Field E] [Field F] [Field F'] [Algebra E F] [Algebra F F'] [Algebra E F']
  [IsScalarTower E F F']

theorem comap_ringEquiv_valuation_lt_one_iff (Q : ValuationSubring F') (σ : F' ≃+* F') (x : F') :
    (Q.comap (σ : F' →+* F')).valuation x < 1 ↔ Q.valuation (σ x) < 1 := by
  rw [valuation_lt_one_iff_eq_zero_or_inv_notMem₁₂, valuation_lt_one_iff_eq_zero_or_inv_notMem₁₂, map_eq_zero_iff _ σ.injective]
  have : x⁻¹ ∈ Q.comap (σ : F' →+* F') ↔ (σ x)⁻¹ ∈ Q := by
    rw [← map_inv₀]; rfl
  rw [this]

theorem exists_pow_eq_and_valuation_sub_lt_one (P : HPlace E F) (Q : HPlace E F') (hQ : Q.deg = 1)
    (hc : Q.1.comap (algebraMap F F') = P.1) {l : ℕ} (hl : 0 < l) {u : F}
    (hu1 : P.1.valuation u = 1) {c : E} (huc : P.1.valuation (u - algebraMap E F c) < 1) {z : F'}
    (hz : z ^ l = algebraMap F F' u) :
    ∃ w : E, w ^ l = c ∧ Q.1.valuation (z - algebraMap E F' w) < 1 := by
  have hzQ : z ∈ Q.1 := (Q.1.valuation_le_one_iff _).1 (valuation_eq_one_of_pow_eq_unit hc hl hu1 hz).le
  obtain ⟨w, hw⟩ := PadicSections.V.TowAbB_deg1 hQ hzQ
  refine ⟨w, ?_, hw⟩
  by_contra hne
  have hwQ : algebraMap E F' w ∈ Q.1 := Q.2.1 w
  have hs : (∑ i ∈ Finset.range l, z ^ i * algebraMap E F' w ^ (l - 1 - i)) ∈ Q.1 :=
    Q.1.toSubring.sum_mem fun i _ => Q.1.mul_mem _ _ (Q.1.pow_mem hzQ _) (Q.1.pow_mem hwQ _)
  have hg := geom_sum₂_mul z (algebraMap E F' w) l
  have h1 : Q.1.valuation (z ^ l - algebraMap E F' w ^ l) < 1 := by
    rw [← hg, map_mul]
    exact (mul_le_of_le_one_left' ((Q.1.valuation_le_one_iff _).2 hs)).trans_lt hw
  have h2 : Q.1.valuation (z ^ l - algebraMap E F' c) < 1 := by
    rw [hz, IsScalarTower.algebraMap_apply E F F', ← map_sub]
    exact (valuation_algebraMap_lt_one_iff₂ hc _).2 huc
  have e : algebraMap E F' (w ^ l - c) =
      (z ^ l - algebraMap E F' c) - (z ^ l - algebraMap E F' w ^ l) := by
    rw [map_sub, map_pow]; ring
  have h3 : Q.1.valuation (algebraMap E F' (w ^ l - c)) < 1 := by
    rw [e]; exact lt_of_le_of_lt (Valuation.map_sub _ _ _) (max_lt h2 h1)
  rw [place_valuation_algebraMap_const_eq_one Q (sub_ne_zero.2 hne)] at h3
  exact lt_irrefl _ h3

end G
end PadicSections
