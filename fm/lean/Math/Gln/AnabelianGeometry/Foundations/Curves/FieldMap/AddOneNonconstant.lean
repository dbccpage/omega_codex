import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.FieldMap.CorrespondingPairs
import Gln.AnabelianGeometry.Foundations.Curves.FunctionFibres.Divisors

namespace PadicSections
namespace G

open PadicSections.B

section one
variable {k F : Type} [Field k] [Field F] [Algebra k F]

theorem const_eq_zero_of_valuation_lt_one₅ (V : HPlace k F) {c : k} (hc : V.1.valuation (algebraMap k F c) < 1) : c = 0 := by
  by_contra h
  rw [valuation_const_eq_one_of_ne_zero₂ V h] at hc
  exact lt_irrefl _ hc

theorem const_unique_of_valuation_sub_lt_one (V : HPlace k F) {x : F} {a b : k} (ha : V.1.valuation (x - algebraMap k F a) < 1)
    (hb : V.1.valuation (x - algebraMap k F b) < 1) : a = b := by
  have e : algebraMap k F (b - a) = (x - algebraMap k F a) - (x - algebraMap k F b) := by
    rw [map_sub]; ring
  have h1 : V.1.valuation (algebraMap k F (b - a)) < 1 := by
    rw [e]
    exact lt_of_le_of_lt (Valuation.map_sub _ _ _) (max_lt ha hb)
  exact (sub_eq_zero.1 (const_eq_zero_of_valuation_lt_one₅ V h1)).symm

theorem exists_eq_const_mul_of_isDivOf [IsAlgClosed k] (hF : IsFunField k F) {f g : F} {D : HDiv k F}
    (hf : IsDivOf k F f D) (hg : IsDivOf k F g D) : ∃ b : k, f = algebraMap k F b * g := by
  have hg0 : g ≠ 0 := fontaineMazurCompatibleSystem₂_ne_zero hF hg
  have h0 : IsDivOf k F (f * g⁻¹) 0 := by
    have := isDivOf_mul_of_isDivOf hf (isDivOf_inv_neg₄ hg)
    rwa [add_neg_cancel] at this
  obtain ⟨b, hb⟩ := fontaineMazurCompatibleSystem₂_const hF h0
  refine ⟨b, ?_⟩
  rw [← hb]; field_simp

theorem nonconst_of (hF : IsFunField k F) : ∃ t : F, IsNonconstantFunction k t := by
  obtain ⟨x, hx, -⟩ := hF.2.1
  refine ⟨x, ?_⟩
  rintro ⟨c, rfl⟩
  exact hx (isAlgebraic_algebraMap c)

end one

variable {k L k' L' : Type} [Field k] [Field L] [Algebra k L] [Field k'] [Field L'] [Algebra k' L']

theorem multiplicativeDivisorMap_const_zero {be : HPlace k L ≃ HPlace k' L'} {th : L → L'} {si : k → k'} (hm : IsMultiplicativeDivisorMap be th si)
    (V : HPlace k L) : si 0 = 0 := by
  have h := hm.val V 0 0 (by simp)
  rw [hm.map_zero, zero_sub, Valuation.map_neg] at h
  exact const_eq_zero_of_valuation_lt_one₅ _ h

theorem multiplicativeDivisorMap_const_one {be : HPlace k L ≃ HPlace k' L'} {th : L → L'} {si : k → k'} (hm : IsMultiplicativeDivisorMap be th si)
    (V : HPlace k L) : si 1 = 1 := by
  have h := hm.val V 1 1 (by simp)
  rw [hm.map_one, ← map_one (algebraMap k' L'), ← map_sub] at h
  exact (sub_eq_zero.1 (const_eq_zero_of_valuation_lt_one₅ _ h)).symm

theorem multiplicativeDivisorMap_ne_zero {be : HPlace k L ≃ HPlace k' L'} {th : L → L'} {si : k → k'} (hm : IsMultiplicativeDivisorMap be th si)
    {h : L} (hh : h ≠ 0) : th h ≠ 0 := by
  intro e
  rw [← hm.map_zero] at e
  exact hh (hm.bij.1 e)

end G
end PadicSections
