import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.PointsOverFiniteFields.ConstantExtension

noncomputable section

namespace PadicSections
namespace G
namespace ConstantExtensionComap

open B HR

variable {K : Type} [Field K]

theorem incl_eq (y th : HE.Cl K) (kQ k0 : Subfield (HE.Cl K)) (h : kQ ≤ k0) (a : ModelFunctionField (K := K) kQ y th) :
    ConstantExtensionInclusion.incl y th kQ k0 h a = ⟨a.1, ConstantExtensionInclusion.modelFunctionField_mono y th kQ k0 h a.1 a.2⟩ := rfl


theorem comap_incl (y th : HE.Cl K) (kQ k0 : Subfield (HE.Cl K)) (h : kQ ≤ k0) (u : ValuationSubring (HE.Cl K)) :
    (u.comap (ModelFunctionField (K := K) k0 y th).val.toRingHom).comap (ConstantExtensionInclusion.incl y th kQ k0 h) =
      u.comap (ModelFunctionField (K := K) kQ y th).val.toRingHom := by
  ext a
  simp only [ValuationSubring.mem_comap, incl_eq]
  exact Iff.rfl

theorem mem_of_pow {E : Type} [Field E] (W : ValuationSubring E) {z : E} {N : ℕ} (hN : 2 ≤ N)
    (hz : z ^ N = z) : z ∈ W := by
  rw [← W.valuation_le_one_iff]
  by_cases h0 : z = 0
  · rw [h0, map_zero]; exact zero_le
  have hv0 : W.valuation z ≠ 0 := (Valuation.ne_zero_iff _).2 h0
  have h1 : W.valuation z ^ (N - 1) = 1 := by
    have := congrArg W.valuation hz
    rw [map_pow] at this
    have h2 : W.valuation z ^ (N - 1) * W.valuation z = 1 * W.valuation z := by
      rw [← pow_succ, Nat.sub_add_cancel (by omega), one_mul, this]
    exact mul_right_cancel₀ hv0 h2
  rw [((pow_eq_one_iff.1 h1).resolve_right (by omega))]

theorem memQ (y th : HE.Cl K) (kQ k0 : Subfield (HE.Cl K)) [Finite kQ] (h : kQ ≤ k0)
    (w : ValuationSubring (ModelFunctionField (K := K) k0 y th)) (c : kQ) :
    ConstantExtensionInclusion.incl y th kQ k0 h (algebraMap kQ (ModelFunctionField (K := K) kQ y th) c) ∈ w := by
  have hc : c ^ Nat.card kQ = c := by
    have := Fintype.ofFinite kQ
    rw [Nat.card_eq_fintype_card]
    exact FiniteField.pow_card c
  refine mem_of_pow w (Finite.one_lt_card (α := kQ)) ?_
  rw [← map_pow, ← map_pow, hc]

end ConstantExtensionComap
end G
end PadicSections
