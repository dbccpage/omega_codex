import Mathlib
import Gln.AnabelianGeometry.Foundations.Valuations.RegularPlace.TameElement

noncomputable section

namespace PadicSections
namespace G

theorem tameInertiaAtRegularPlace_holds : TameInertiaAtRegularPlace := by
  classical
  intro p hp ka K _ _ _ _ _ hK x c F0 W hW hF
  have : CharP (HE.Cl K) p := HE.charP_algClosure_of_algebra (ka := ka) p
  by_cases hxc : x - c = 0
  · exact NormalisedValuationTameInertia.triv p hp x c F0 hxc
  have hWt : W ≠ ⊤ := by
    rintro rfl
    have h1 : (⊤ : ValuationSubring (HE.Cl K)).valuation (x - c)⁻¹ ≤ 1 :=
      ((⊤ : ValuationSubring (HE.Cl K)).valuation_le_one_iff _).2 (ValuationSubring.mem_top _)
    rw [map_inv₀, inv_le_one₀ (zero_lt_iff.2 ((Valuation.ne_zero_iff _).2 hxc))] at h1
    exact lt_irrefl _ (lt_of_lt_of_le hW h1)
  have hN := tameGeneratorOverFunctionField_holds₂ p ka K (HE.Cl K) ⟨hp, inferInstance, inferInstance, hK, inferInstance⟩
  have hT : ∀ s : Finset (HE.Cl K), ∃ t : HE.Cl K, t ∈ NormalisedValuationTameInertia.adj p s ∧ W.valuation t < 1 ∧
      ∀ y ∈ NormalisedValuationTameInertia.adj p s, y ≠ 0 → ∃ n : ℤ, W.valuation y = W.valuation t ^ n :=
    fun s => hN.2 W hWt s
  obtain ⟨t0, h0, ht0, hd0⟩ := hT (insert (x - c) F0)
  obtain ⟨ht00, -⟩ := NormalisedValuationTameInertia.param_ne hd0 ht0
    (NormalisedValuationTameInertia.mem_adj p (Finset.mem_insert_self _ _)) hxc hW
  have props := NormalisedValuationTameInertia.vS_mul_and_min_le_add p hp hT h0 ht0 ht00
  exact ⟨NormalisedValuationTameInertia.vS W t0, props.1 _ hxc hW, fun f hf hf0 => props.2.1 f hf0 (hF f hf),
    props.2.2.1, props.2.2.2.1, props.2.2.2.2,
    fun F1 U hU h1 => NormalisedValuationTameInertia.tame p hp hN.1 hWt hT h0 ht0 ht00 F1 U hU h1⟩

end G
end PadicSections
