import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.KummerHurwitz.PositiveCharacteristic
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.TameAffineLine.RationalPlaces
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.TameAffineLine.OrderMultiplicative

noncomputable section

namespace PadicSections
namespace G

open B PadicSections.O PadicSections.V

variable {k E : Type} [Field k] [Field E] [Algebra k E] [Algebra (RatFunc k) E]
  [IsScalarTower k (RatFunc k) E]

theorem one_le_ramificationIndex_ratFunc (hUE : ∀ W : HPlace k E, ∃ t, IsUnif W t)
    (hDE : ∀ f : E, f ≠ 0 → ∃ D : HDiv k E, IsDivOf k E f D) {W : HPlace k E}
    {V : HPlace k (RatFunc k)} {e : ℕ} (hr : LiesOverWithRamificationIndex W V e) {t : RatFunc k} (ht : IsUnif V t) :
    1 ≤ e := by
  rcases Nat.eq_zero_or_pos e with h0 | h0
  · exfalso
    have hte := ord_algebraMap_unif_eq_ramificationIndex hUE hDE hr ht
    rw [h0] at hte
    have hT0 : algebraMap (RatFunc k) E t ≠ 0 := (map_ne_zero _).2 (ne_zero_of_isUnif₁₄ ht)
    have hi : PlaceOrder₂ W (algebraMap (RatFunc k) E t)⁻¹ = 0 := by
      rw [← zpow_neg_one, placeOrder_zpow hUE hDE hT0, hte]; simp
    have hm := (placeOrder_nonneg_iff_mem hUE hDE (inv_ne_zero hT0) W).1 (le_of_eq hi.symm)
    rw [← map_inv₀] at hm
    have hV : t⁻¹ ∈ V.1 := by rw [← hr.1]; exact hm
    have h1 := (V.1.valuation_le_one_iff _).2 hV
    rw [map_inv₀] at h1
    have h2 := ht.1
    have : 1 ≤ V.1.valuation t := (inv_le_one₀ (isUnif_valuation_pos₃ ht)).1 h1
    exact absurd h2 (not_lt.2 this)
  · exact h0

theorem hhpFinHurLoc_key (p : ℕ) [IsAlgClosed k] [CharP k p] (hp : p.Prime) (hE : IsFunField k E)
    {W : HPlace k E} {V : HPlace k (RatFunc k)} {e : ℕ} (hr : LiesOverWithRamificationIndex W V e) (hpe : ¬ p ∣ e)
    (hfin : V.1.valuation (RatFunc.X : RatFunc k) ≤ 1 → e = 1) {s : E} (hs : IsUnif W s) :
    ∃ h : E, h ≠ 0 ∧ dd (k := k) (algebraMap (RatFunc k) E RatFunc.X) = h • dd (k := k) s ∧
      PlaceOrder₂ W h = if 1 < V.1.valuation (RatFunc.X : RatFunc k) then -((e : ℤ) + 1) else 0 := by
  obtain ⟨-, hUE, hDE, -, -, -, -⟩ := PadicSections.V.CBaseT_base k E hE
  have hDIE : PadicSections.Z.DerivIntegralOfIntegralOn k E := PadicSections.Y.derivIntegralOfIntegral_holds p k E hp hE
  have hek : ((e : ℕ) : k) ≠ 0 := fun h => hpe ((CharP.cast_eq_zero_iff k p e).1 h)
  by_cases hinf : 1 < V.1.valuation (RatFunc.X : RatFunc k)
  · rw [if_pos hinf]
    have ht := isUnif_inv_X_of_one_lt_valuation V hinf
    have he1 := one_le_ramificationIndex_ratFunc hUE hDE hr ht
    set T := algebraMap (RatFunc k) E (RatFunc.X : RatFunc k)⁻¹ with hTdef
    have hT0 : T ≠ 0 := (map_ne_zero _).2 (inv_ne_zero RatFunc.X_ne_zero)
    have hTe := ord_algebraMap_unif_eq_ramificationIndex hUE hDE hr ht
    obtain ⟨h, hh0, hdT, hho⟩ := exists_differential_eq_smul_ord_eq hUE hDE hDIE hs hT0 he1 hTe hek
    have hz : algebraMap (RatFunc k) E RatFunc.X = T⁻¹ := by rw [hTdef, map_inv₀, inv_inv]
    have hm1 : algebraMap k E (-1) ≠ 0 := (map_ne_zero _).2 (neg_ne_zero.2 one_ne_zero)
    have hc0 : T ^ (-2 : ℤ) * h ≠ 0 := mul_ne_zero (zpow_ne_zero _ hT0) hh0
    refine ⟨algebraMap k E (-1) * (T ^ (-2 : ℤ) * h), mul_ne_zero hm1 hc0, ?_, ?_⟩
    · rw [hz]
      show KaehlerDifferential.D k E T⁻¹ = _
      rw [Derivation.leibniz_inv]
      change -(T⁻¹ ^ 2) • dd (k := k) T = _
      rw [hdT, smul_smul]
      congr 1
      rw [map_neg, map_one, zpow_neg, inv_pow]
      norm_num
    · rw [placeOrder_mul₂ hUE hDE hm1 hc0, placeOrder_algebraMap_const hUE hDE (neg_ne_zero.2 one_ne_zero),
        placeOrder_mul₂ hUE hDE (zpow_ne_zero _ hT0) hh0, placeOrder_zpow hUE hDE hT0, hTe, hho]
      ring
  · rw [if_neg hinf]
    have hle : V.1.valuation (RatFunc.X : RatFunc k) ≤ 1 := not_lt.1 hinf
    obtain ⟨a, ht⟩ := exists_isUnif_X_sub_of_valuation_le_one V hle
    have he : e = 1 := hfin hle
    subst he
    set T := algebraMap (RatFunc k) E (RatFunc.X - algebraMap k (RatFunc k) a) with hTdef
    have hT0 : T ≠ 0 := (map_ne_zero _).2 (ne_zero_of_isUnif₁₄ ht)
    have hTe := ord_algebraMap_unif_eq_ramificationIndex hUE hDE hr ht
    obtain ⟨h, hh0, hdT, hho⟩ := exists_differential_eq_smul_ord_eq hUE hDE hDIE hs hT0 le_rfl hTe (by simp)
    refine ⟨h, hh0, ?_, by rw [hho]; simp⟩
    have hdd : dd (k := k) T = dd (k := k) (algebraMap (RatFunc k) E RatFunc.X) := by
      show KaehlerDifferential.D k E T = KaehlerDifferential.D k E _
      rw [hTdef, map_sub, ← IsScalarTower.algebraMap_apply, Derivation.map_sub,
        Derivation.map_algebraMap, sub_zero]
    rw [← hdd, hdT]

end G
end PadicSections
