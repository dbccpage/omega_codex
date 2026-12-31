import Mathlib

noncomputable section

namespace PadicSections
namespace G
theorem CRdSixC2SecResVal_comap_ne_top {F M : Type} [Field F] [Field M] [Algebra F M] [Algebra.IsAlgebraic F M]
    (K : IntermediateField F M) (W : ValuationSubring M) (hW : W ≠ ⊤) :
    W.comap K.val.toRingHom ≠ ⊤ := by
  intro h
  apply hW
  rw [eq_top_iff]
  intro m _
  have hK : ∀ x : K, (x : M) ∈ W.valuation.valuationSubring := by
    intro x
    have : x ∈ W.comap K.val.toRingHom := h ▸ trivial
    rw [Valuation.mem_valuationSubring_iff, W.valuation_le_one_iff]
    exact this
  have hint : IsIntegral K m := (Algebra.IsAlgebraic.isAlgebraic (R := K) m).isIntegral
  obtain ⟨p, hp, hpm⟩ := hint
  let φ : K →+* W.valuation.valuationSubring :=
    K.val.toRingHom.codRestrict W.valuation.valuationSubring.toSubring (fun x => hK x)
  have hint2 : IsIntegral W.valuation.valuationSubring m := by
    refine ⟨p.map φ, hp.map φ, ?_⟩
    rw [Polynomial.eval₂_map,
      show (algebraMap W.valuation.valuationSubring M).comp φ = algebraMap K M from
        RingHom.ext fun _ => rfl]
    exact hpm
  have := (Valuation.valuationSubring.integers (v := W.valuation)).isIntegral_iff_v_le_one.1 hint2
  exact (W.valuation_le_one_iff m).1 this

theorem CRdSixC2SecResVal_isAlg {F AA : Type} [Field F] [Field AA] [Algebra F AA]
    [Algebra.IsAlgebraic F AA] (M : IntermediateField F AA) : Algebra.IsAlgebraic F M := by
  infer_instance

end G
end PadicSections

end
