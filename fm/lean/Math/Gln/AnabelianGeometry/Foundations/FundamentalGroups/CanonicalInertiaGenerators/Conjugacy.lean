import Mathlib
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.CanonicalInertiaGenerators.Statements
import Gln.AnabelianGeometry.Foundations.Curves.SmallPoints.Uniqueness
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.TowerInstance.PlaceConjugacy

noncomputable section

open Pointwise

namespace PadicSections
namespace G

open B HR GenusZeroSpecialisation

private theorem valuation_eq_one_iff_mem_and_inv_mem₁₂ {T : Type} [Field T] (A : ValuationSubring T) (x : T) :
    A.valuation x = 1 ↔ x ≠ 0 ∧ x ∈ A ∧ x⁻¹ ∈ A := by
  rw [← A.valuation_le_one_iff, ← A.valuation_le_one_iff, map_inv₀]
  constructor
  · intro h
    refine ⟨fun h0 => ?_, h.le, by rw [h, inv_one]⟩
    rw [h0, map_zero] at h
    exact zero_ne_one h
  · rintro ⟨h0, h1, h2⟩
    have hp : 0 < A.valuation x := zero_lt_iff.2 ((Valuation.ne_zero_iff _).2 h0)
    exact le_antisymm h1 ((inv_le_one₀ hp).1 h2)

private theorem valuation_iff_of_mem_iff_ringEquiv {T : Type} [Field T] (A A' : ValuationSubring T) (e : T ≃+* T)
    (hm : ∀ y, y ∈ A' ↔ e y ∈ A) (x : T) :
    (A'.valuation x = 1 ↔ A.valuation (e x) = 1) ∧ (A'.valuation x < 1 ↔ A.valuation (e x) < 1) := by
  have h1 : A'.valuation x = 1 ↔ A.valuation (e x) = 1 := by
    rw [valuation_eq_one_iff_mem_and_inv_mem₁₂, valuation_eq_one_iff_mem_and_inv_mem₁₂, hm, hm, map_inv₀]
    simp only [ne_eq, map_eq_zero_iff e e.injective]
  refine ⟨h1, ?_⟩
  rw [lt_iff_le_and_ne, lt_iff_le_and_ne, A'.valuation_le_one_iff, A.valuation_le_one_iff, hm, ne_eq, ne_eq, h1]

theorem placesOverPointConjugate_holds : PlacesOverPointConjugate := by
  intro k _ l n a x _ _ _ _ W W' hW hW'
  obtain ⟨V, hV, hVe⟩ := hW
  obtain ⟨V', hV', hVe'⟩ := hW'
  have hVV : V = V' := place_over_point_unique k x V V' hV hV'
  have hc : W.1.comap (algebraMap (RatFunc k) _) = W'.1.comap (algebraMap (RatFunc k) _) := by
    rw [hVe, hVe', hVV]
  obtain ⟨d, hd⟩ := CcGFiveH.placeComap_holds k (RatFunc k) (AlgebraicClosure (RatFunc k)) l (ptS a)
    inferInstance inferInstance W W' hc
  have hm : ∀ y, y ∈ W'.1 ↔ d.symm y ∈ W.1 := fun y => by
    rw [← hd (d.symm y), AlgEquiv.apply_symm_apply]
  have hst : twStab W' = MulAut.conj d • twStab W := by
    ext g
    rw [Subgroup.mem_pointwise_smul_iff_inv_smul_mem]
    show (∀ y, g y ∈ W'.1 ↔ y ∈ W'.1) ↔ ∀ y, (d⁻¹ * g * d) y ∈ W.1 ↔ y ∈ W.1
    constructor
    · intro h y
      rw [← hd y, ← h (d y), hm]
      rfl
    · intro h y
      rw [hm, hm, ← h (d.symm y)]
      show d.symm (g y) ∈ W.1 ↔ d.symm (g (d (d.symm y))) ∈ W.1
      rw [AlgEquiv.apply_symm_apply]
  refine ⟨d, hst, fun b z si h => ⟨?_, ?_⟩⟩
  · rw [hst, Subgroup.mem_pointwise_smul_iff_inv_smul_mem]
    show d⁻¹ * (d * si * d⁻¹) * d ∈ twStab W
    rw [show d⁻¹ * (d * si * d⁻¹) * d = si by group]
    exact h.1
  · intro U hU t ht m y hy hv
    have hU0 : W.1.comap (algebraMap (RatFunc k) _) = U.1 := by rw [hc]; exact hU
    have ht1 := valuation_iff_of_mem_iff_ringEquiv W.1 W'.1 d.symm.toRingEquiv hm
    have hy0 : d.symm y ≠ 0 := by
      intro h0; apply hy; rw [← map_eq_zero_iff d.symm d.symm.injective]; exact h0
    have hv0 := (ht1 _).1.1 hv
    have key := h.2 U hU0 t ht m (d.symm y) hy0 (by
      simpa only [AlgEquiv.coe_ringEquiv, map_mul, map_pow, map_zpow₀,
        AlgEquiv.commutes] using hv0)
    refine (ht1 _).2.2 ?_
    have e1 : (d * si * d⁻¹) y = d (si (d.symm y)) := rfl
    simpa only [AlgEquiv.coe_ringEquiv, map_sub, map_div₀, map_zpow₀,
      AlgEquiv.commutes, e1, AlgEquiv.symm_apply_apply] using key

end G
end PadicSections
