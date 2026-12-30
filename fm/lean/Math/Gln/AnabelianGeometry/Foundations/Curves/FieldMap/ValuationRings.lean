import Mathlib
import Gln.ForMathlib.Compatibility.MemLp
import Gln.AnabelianGeometry.Foundations.Curves.FieldMap.Statement
import Gln.AnabelianGeometry.Foundations.CurvesGoodReduction.Curves.BasicProperties

namespace PadicSections
namespace G

open PadicSections.B

private theorem zpow_le_one {K F : Type} [Field K] [Field F] [Algebra K F]
    (V : HPlace K F) {t : F} (ht : IsUnif V t) (n : ℤ) :
    V.1.valuation t ^ n ≤ 1 ↔ 0 ≤ n := by
  have h0 : V.1.valuation t ≠ 0 := Voc_unif_ne_zero V ht
  have h1 : V.1.valuation t < 1 := ht.1
  constructor
  · intro h
    by_contra hn
    replace hn := not_le.mp hn
    obtain ⟨m, hm⟩ : ∃ m : ℕ, n = -((m : ℤ) + 1) := ⟨(-n - 1).toNat, by omega⟩
    subst hm
    rw [zpow_neg] at h
    have e : V.1.valuation t ^ ((m : ℤ) + 1) = V.1.valuation t ^ (m + 1) := by
      rw [← zpow_natCast]; push_cast; rfl
    rw [e] at h
    have hp : V.1.valuation t ^ (m + 1) < 1 := pow_lt_one₀ zero_le h1 (by omega)
    have hp0 : V.1.valuation t ^ (m + 1) ≠ 0 := pow_ne_zero _ h0
    have := mul_le_mul_of_nonneg_left h (zero_le : (0 : V.1.ValueGroup) ≤ V.1.valuation t ^ (m + 1))
    rw [mul_inv_cancel₀ hp0, mul_one] at this
    exact absurd hp (not_lt.2 this)
  · intro hn
    lift n to ℕ using hn
    rw [zpow_natCast]
    exact pow_le_one₀ zero_le h1.le

theorem mem_place_iff_map_mem_of_divisorPushforward (l : ℕ) (k L k' L' : Type) [Field k] [Field L] [Algebra k L] [Field k']
    [Field L'] [Algebra k' L'] :
    ∀ (be : HPlace k L ≃ HPlace k' L') (th : L ≃+* L'), FieldMapData l be →
      (∀ (h : L) (E : HDiv k L), h ≠ 0 → IsDivOf k L h E → IsDivOf k' L' (th h) (DivisorPushforward be E)) →
        ∀ (V : HPlace k L) (f : L), f ∈ V.1 ↔ th f ∈ (be V).1 := by
  intro be th I hd V f
  by_cases hf : f = 0
  · subst hf
    simp only [map_zero]
    exact ⟨fun _ => (be V).1.zero_mem, fun _ => V.1.zero_mem⟩
  have := I.closed
  have := I.closed'
  have B := PadicSections.V.CBaseT_base k L I.fun_field
  have B' := PadicSections.V.CBaseT_base k' L' I.fun_field'
  obtain ⟨D, hD⟩ := B.2.2.1 f hf
  obtain ⟨t, ht⟩ := B.2.1 V
  obtain ⟨t', ht'⟩ := B'.2.1 (be V)
  have hD' := hd f D hf hD
  have e : DivisorPushforward be D (be V) = D V := by
    simp only [DivisorPushforward, Finsupp.mapDomain.addMonoidHom_apply]
    exact Finsupp.mapDomain_apply_of_injective be.injective D V
  rw [← ValuationSubring.valuation_le_one_iff, ← ValuationSubring.valuation_le_one_iff,
    hD V t ht, hD' (be V) t' ht', e, zpow_le_one V ht, zpow_le_one (be V) ht']

end G
end PadicSections
