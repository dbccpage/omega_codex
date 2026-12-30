import Mathlib
import Gln.AnabelianGeometry.Foundations.Valuations.ConstantResidue.ResidueOfVariable

noncomputable section

namespace PadicSections
namespace G
namespace HE

variable (p : ℕ) [Fact p.Prime]

open Polynomial

theorem noConstantResidue_poly (W : ValuationSubring (RatFuncZModClosure p)) (hX : cX p ∈ W)
    (hno : ∀ c ∈ kSet (K := RatFunc (ZMod p)) p, ¬ W.valuation (cX p - c) < 1)
    (f : (ZMod p)[X]) (hf : f ≠ 0) : W.valuation (aeval (cX p) f) = 1 := by
  classical
  haveI := charP_ratFuncZModClosure₂ p
  set g := f.map (algebraMap (ZMod p) (RatFuncZModClosure p)) with hg
  have hg0 : g ≠ 0 := (Polynomial.map_ne_zero_iff (algebraMap (ZMod p) (RatFuncZModClosure p)).injective).mpr hf
  have hprod := C_leadingCoeff_mul_prod_multiset_X_sub_C (p := g) IsAlgClosed.card_roots_eq_natDegree
  have hev : aeval (cX p) f = g.eval (cX p) := by rw [hg, eval_map_algebraMap]
  rw [hev, ← hprod, eval_mul, eval_C, eval_multiset_prod, map_mul, map_multiset_prod]
  have hlc : W.valuation g.leadingCoeff = 1 := by
    have h1 : g.leadingCoeff = algebraMap (ZMod p) (RatFuncZModClosure p) f.leadingCoeff := by
      rw [hg, leadingCoeff_map_of_injective (algebraMap (ZMod p) (RatFuncZModClosure p)).injective]
    have hne : g.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.mpr hg0
    refine valuation_of_mem_kSet p W ?_ hne
    rw [h1]; exact mem_constants_of_isIntegral_zmod p isIntegral_algebraMap
  rw [hlc, one_mul]
  apply Multiset.prod_eq_one
  intro x hx
  simp only [Multiset.map_map, Function.comp, Multiset.mem_map] at hx
  obtain ⟨r, hr, rfl⟩ := hx
  rw [eval_sub, eval_X, eval_C]
  have hroot : aeval r f = 0 := by
    have := (mem_roots hg0).mp hr
    rw [IsRoot, hg, eval_map_algebraMap] at this
    exact this
  have hint : IsIntegral (ZMod p) r := (IsAlgebraic.isIntegral ⟨f, hf, hroot⟩)
  have hk := mem_constants_of_isIntegral_zmod p hint
  have hle : W.valuation (cX p - r) ≤ 1 :=
    (W.valuation_le_one_iff _).mpr (W.sub_mem hX (mem_valuationSubring_of_mem_kSet₂ p W hk))
  exact le_antisymm hle (not_lt.mp (hno r hk))

end HE
end G
end PadicSections
