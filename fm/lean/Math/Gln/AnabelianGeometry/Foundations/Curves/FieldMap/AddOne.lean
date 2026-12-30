import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.FieldMap.AddOneNonconstant

namespace PadicSections
namespace G

open PadicSections.B

section
variable {k L k' L' : Type} [Field k] [Field L] [Algebra k L] [Field k'] [Field L'] [Algebra k' L']
variable {l : ℕ} {be : HPlace k L ≃ HPlace k' L'} {th : L → L'} {si : k → k'}

theorem exists_map_one_add_eq_one_add_const_mul (I : FieldMapData l be) (exists_place_above₆ : FibrePropertyAll be) (hm : IsMultiplicativeDivisorMap be th si) {g : L}
    (hn : IsNonconstantFunction k g) : ∃ b : k', th (1 + g) = 1 + algebraMap k' L' b * th g := by
  have := I.closed; have := I.closed'
  have hg0 : g ≠ 0 := fun e => hn ⟨0, by rw [map_zero, e]⟩
  obtain ⟨E, hE⟩ := fontaineMazurCompatibleSystem₂_div I.fun_field hg0
  have hE' := hm.div g E hg0 hE
  obtain ⟨c', hc'⟩ := exists_place_above₆ g E hn hE (th g) hE' (-1)
  have e1 : g - algebraMap k L (-1) = 1 + g := by rw [map_neg, map_one]; ring
  have h10 : 1 + g ≠ 0 := fun e => hn ⟨-1, by rw [map_neg, map_one]; linear_combination -e⟩
  obtain ⟨F, hF1⟩ := fontaineMazurCompatibleSystem₂_div I.fun_field h10
  have hA := hm.div (1 + g) F h10 hF1
  have hB := hc' F (by rw [e1]; exact hF1)
  obtain ⟨b, hb⟩ := exists_eq_const_mul_of_isDivOf I.fun_field' hA hB
  obtain ⟨V, hV⟩ := fontaineMazurCompatibleSystem₂_zero I.fun_field hn
  have v0 := hm.val V g 0 (by rwa [map_zero, sub_zero])
  rw [multiplicativeDivisorMap_const_zero hm V, map_zero, sub_zero] at v0
  have v1 := hm.val V (1 + g) 1 (by rwa [map_one, add_sub_cancel_left])
  rw [multiplicativeDivisorMap_const_one hm V] at v1
  have v2 : (be V).1.valuation (th (1 + g) - algebraMap k' L' (-(b * c'))) < 1 := by
    have : th (1 + g) - algebraMap k' L' (-(b * c')) = algebraMap k' L' b * th g := by
      rw [hb, map_neg, map_mul]; ring
    rw [this, map_mul]
    exact lt_of_le_of_lt (mul_le_of_le_one_left'
      (((be V).1.valuation_le_one_iff _).2 ((be V).2.1 b))) v0
  have ha := const_unique_of_valuation_sub_lt_one (be V) v2 v1
  refine ⟨b, ?_⟩
  have e2 : algebraMap k' L' (-(b * c')) = 1 := by rw [ha, map_one]
  rw [hb, ← e2, map_neg, map_mul]; ring

theorem partner_nonconst (I : FieldMapData l be) (hm : IsMultiplicativeDivisorMap be th si) {h : L} (hn : IsNonconstantFunction k h) :
    IsNonconstantFunction k' (th h) := by
  have := I.closed; have := I.closed'
  have hh0 : h ≠ 0 := fun e => hn ⟨0, by rw [map_zero, e]⟩
  obtain ⟨E, hE⟩ := fontaineMazurCompatibleSystem₂_div I.fun_field hh0
  have hE' := hm.div h E hh0 hE
  rintro ⟨c, hc⟩
  have hc0 : c ≠ 0 := by
    rintro rfl
    rw [map_zero] at hc
    exact multiplicativeDivisorMap_ne_zero hm hh0 hc.symm
  have h0 : IsDivOf k' L' (th h) 0 := hc ▸ isDivOf_algebraMap_of_ne_zero (F := L') hc0
  have e := fontaineMazurCompatibleSystem₂_div_uniq I.fun_field' hE' h0
  have e0 : E = 0 := divisorPushforward_injective be (by rw [e, map_zero])
  rw [e0] at hE
  obtain ⟨d, hd⟩ := fontaineMazurCompatibleSystem₂_const I.fun_field hE
  exact hn ⟨d, hd.symm⟩

theorem map_one_add_of_isNonconstantFunction (I : FieldMapData l be) (exists_place_above₆ : FibrePropertyAll be) (hm : IsMultiplicativeDivisorMap be th si) {h : L}
    (hn : IsNonconstantFunction k h) : th (1 + h) = 1 + th h := by
  obtain ⟨b1, e1⟩ := exists_map_one_add_eq_one_add_const_mul I exists_place_above₆ hm hn
  have hh0 : h ≠ 0 := fun e => hn ⟨0, by rw [map_zero, e]⟩
  have hn' : IsNonconstantFunction k h⁻¹ := by
    rintro ⟨c, hc⟩
    exact hn ⟨c⁻¹, by rw [map_inv₀, hc, inv_inv]⟩
  obtain ⟨b2, e2⟩ := exists_map_one_add_eq_one_add_const_mul I exists_place_above₆ hm hn'
  have ht0 := multiplicativeDivisorMap_ne_zero hm hh0
  have tinv : th h⁻¹ = (th h)⁻¹ :=
    eq_inv_of_mul_eq_one_right (by rw [← hm.map_mul, mul_inv_cancel₀ hh0, hm.map_one])
  have e3 : th (1 + h) = th h + algebraMap k' L' b2 := by
    have : 1 + h = h * (1 + h⁻¹) := by field_simp; ring
    rw [this, hm.map_mul, e2, tinv, mul_add, mul_one, mul_left_comm, mul_inv_cancel₀ ht0, mul_one]
  by_contra hne
  have hb1 : b1 ≠ 1 := by
    rintro rfl
    apply hne
    rw [e1, map_one, one_mul]
  have q : 1 + algebraMap k' L' b1 * th h = th h + algebraMap k' L' b2 := e1.symm.trans e3
  apply partner_nonconst I hm hn
  refine ⟨(b2 - 1) / (b1 - 1), ?_⟩
  have hb1' : algebraMap k' L' b1 - 1 ≠ 0 := by
    rw [← map_one (algebraMap k' L'), ← map_sub]
    exact (map_ne_zero _).2 (sub_ne_zero.2 hb1)
  rw [map_div₀, map_sub, map_sub, map_one, div_eq_iff hb1']
  linear_combination -q

theorem fieldMap_algebraMap_const (I : FieldMapData l be) (hm : IsMultiplicativeDivisorMap be th si) (c : k) :
    th (algebraMap k L c) = algebraMap k' L' (si c) := by
  have := I.closed; have := I.closed'
  obtain ⟨V, -⟩ := fontaineMazurCompatibleSystem₂_avoid I.fun_field ∅
  by_cases hc : c = 0
  · subst hc
    rw [map_zero, hm.map_zero, multiplicativeDivisorMap_const_zero hm V, map_zero]
  have hd := hm.div _ 0 ((map_ne_zero _).2 hc) (isDivOf_algebraMap_of_ne_zero (F := L) hc)
  rw [map_zero] at hd
  obtain ⟨d, hd'⟩ := fontaineMazurCompatibleSystem₂_const I.fun_field' hd
  have v := hm.val V (algebraMap k L c) c (by simp)
  rw [hd', ← map_sub] at v
  rw [hd', sub_eq_zero.1 (const_eq_zero_of_valuation_lt_one₅ _ v)]

end

theorem fieldMap_one_add (l : ℕ) (k L k' L' : Type) [Field k] [Field L] [Algebra k L] [Field k']
    [Field L'] [Algebra k' L'] :
    ∀ (be : HPlace k L ≃ HPlace k' L') (th : L → L') (si : k → k'), FieldMapData l be →
      FibrePropertyAll be → IsMultiplicativeDivisorMap be th si →
      ∀ h : L, th (1 + h) = 1 + th h := by
  intro be th si I exists_place_above₆ hm h
  have := I.closed; have := I.closed'
  by_cases hn : IsNonconstantFunction k h
  · exact map_one_add_of_isNonconstantFunction I exists_place_above₆ hm hn
  obtain ⟨c, rfl⟩ := not_not.1 hn
  obtain ⟨t, ht⟩ := nonconst_of I.fun_field
  have htc : IsNonconstantFunction k (t - algebraMap k L c) := by
    rintro ⟨d, hd⟩
    exact ht ⟨d + c, by rw [map_add, hd]; ring⟩
  obtain ⟨V, hV⟩ := fontaineMazurCompatibleSystem₂_zero I.fun_field htc
  have v1 := hm.val V t c hV
  have v2 := hm.val V (1 + t) (1 + c) (by
    rwa [show 1 + t - algebraMap k L (1 + c) = t - algebraMap k L c by rw [map_add, map_one]; ring])
  rw [map_one_add_of_isNonconstantFunction I exists_place_above₆ hm ht] at v2
  have v3 : (be V).1.valuation ((1 + th t) - algebraMap k' L' (1 + si c)) < 1 := by
    rwa [show (1 + th t) - algebraMap k' L' (1 + si c) = th t - algebraMap k' L' (si c) by
      rw [map_add, map_one]; ring]
  have hs := const_unique_of_valuation_sub_lt_one _ v2 v3
  rw [show (1 : L) + algebraMap k L c = algebraMap k L (1 + c) by rw [map_add, map_one],
    fieldMap_algebraMap_const I hm, fieldMap_algebraMap_const I hm, hs, map_add, map_one]

end G
end PadicSections
