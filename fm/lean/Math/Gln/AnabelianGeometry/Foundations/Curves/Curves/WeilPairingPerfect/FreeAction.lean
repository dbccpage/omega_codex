import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.Curves.WeilPairingPerfect.FreeActionLemmas

namespace PadicSections
namespace K

open B V

theorem ClPerf_free : KummerCoverActsFreelyOnPlaces := by
  intro k F F' _ _ _ _ _ _ _ _ l f D c hstd W τ τ' heq
  obtain ⟨hF, hF', hl, -, hf0, hfD⟩ := hstd
  have hB := CBaseT_base k F hF
  have hB' := CBaseT_base k F' hF'
  obtain ⟨g, -, hv⟩ := ClPerfFree_unit c D hl hfD hB.2.1 W
  have hb := isValue_unitValueAtPlace W (hB'.2.2.2.2.2.1 W) hv
  have hb0 := unitValueAtPlace_ne_zero W (c.y / algebraMap F F' g)
  have hmove : ∀ σ : F' ≃ₐ[F] F', ∃ z : k, z ≠ 0 ∧ σ c.y = algebraMap k F' z * c.y ∧
      IsValueAtPlace (HPlace.push (ConstantPreservingAut₄ (k := k) σ) W)
        (algebraMap k F' z * (c.y / algebraMap F F' g)) (UnitValueAtPlace W (c.y / algebraMap F F' g)) := by
    intro σ
    obtain ⟨z, hz0, hz⟩ := ClPerfFree_root c hl hf0 σ
    refine ⟨z, hz0, hz, ?_⟩
    have h1 := isValue_push_of_constantsAut (ConstantPreservingAut₄ (k := k) σ) (RingEquiv.refl k) (constantPreservingAut_on_constants σ) hb
    have h2 : (ConstantPreservingAut₄ (k := k) σ).σ (c.y / algebraMap F F' g) =
        algebraMap k F' z * (c.y / algebraMap F F' g) := by
      show σ (c.y / algebraMap F F' g) = _
      rw [map_div₀, hz, AlgEquiv.commutes, mul_div_assoc]
    rw [h2] at h1
    exact h1
  obtain ⟨z, hz0, hzy, hz⟩ := hmove τ
  obtain ⟨z', -, hzy', hz'⟩ := hmove τ'
  rw [heq] at hz
  have hv1 := valuation_eq_one_of_value_ne_zero₆ hz hb0
  have hvy : (HPlace.push (ConstantPreservingAut₄ (k := k) τ') W).1.valuation (c.y / algebraMap F F' g) = 1 := by
    rw [map_mul, place_valuation_nonzero_const _ hz0, one_mul] at hv1; exact hv1
  have hzz : z = z' := by
    by_contra hne
    have h3 : (HPlace.push (ConstantPreservingAut₄ (k := k) τ') W).1.valuation
        (algebraMap k F' (z - z') * (c.y / algebraMap F F' g)) < 1 := by
      have e : algebraMap k F' (z - z') * (c.y / algebraMap F F' g) =
          (algebraMap k F' z * (c.y / algebraMap F F' g) -
            algebraMap k F' (UnitValueAtPlace W (c.y / algebraMap F F' g))) -
          (algebraMap k F' z' * (c.y / algebraMap F F' g) -
            algebraMap k F' (UnitValueAtPlace W (c.y / algebraMap F F' g))) := by
        rw [map_sub]; ring
      rw [e]
      exact lt_of_le_of_lt (Valuation.map_sub _ _ _) (max_lt hz hz')
    rw [map_mul, place_valuation_nonzero_const _ (sub_ne_zero.2 hne), hvy, one_mul] at h3
    exact lt_irrefl _ h3
  have hyy : τ c.y = τ' c.y := by rw [hzy, hzy', hzz]
  have hext : (τ : F' →ₐ[F] F').comp (IntermediateField.adjoin F {c.y}).val =
      (τ' : F' →ₐ[F] F').comp (IntermediateField.adjoin F {c.y}).val := by
    apply IntermediateField.adjoin_algHom_ext F
    intro x hx
    obtain rfl : x = c.y := hx
    simpa using hyy
  ext x
  have hx : x ∈ IntermediateField.adjoin F {c.y} := by rw [c.hadj]; trivial
  exact AlgHom.congr_fun hext ⟨x, hx⟩

end K
end PadicSections
