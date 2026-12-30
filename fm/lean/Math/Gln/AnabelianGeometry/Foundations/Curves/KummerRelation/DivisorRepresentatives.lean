import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.KummerRelation.DivisorLaws

noncomputable section

namespace PadicSections
namespace G

open PadicSections.B PadicSections.O

section
variable {k F k' F' : Type} [Field k] [IsAlgClosed k] [Field F] [Algebra k F] [Field k']
  [IsAlgClosed k'] [Field F'] [Algebra k' F']

def IsAttachedDivisor (n : ℕ) (β : HPlace k F ≃ HPlace k' F') (S : F → F' → Prop) (E D : HDiv k F)
    (D' : HDiv k' F') : Prop :=
  ∃ (f : F) (f' : F'), IsDivOf k F f (E + (n : ℤ) • D) ∧ S f f' ∧
    IsDivOf k' F' f' (divisorEquivOfPlaceEquiv β E + (n : ℤ) • D')

variable {n : ℕ} {β : HPlace k F ≃ HPlace k' F'} {S : F → F' → Prop}

theorem exists_isAttachedDivisor (hF' : IsFunField k' F') (hS : IsKummerRelation n β S) {E D : HDiv k F}
    (h : E + (n : ℤ) • D ∈ Prin k F) : ∃ D', IsAttachedDivisor n β S E D D' := by
  obtain ⟨f, hf0, hf⟩ := h
  obtain ⟨f', hff'⟩ := hS.tot f hf0
  obtain ⟨Df', hDf'⟩ := nonzeroFunctionHasDivisor_holds k' F' hF' f' (hS.ne f f' hff').2
  obtain ⟨N, hN⟩ := hS.div f f' _ _ hff' hf hDf'
  refine ⟨divisorEquivOfPlaceEquiv β D + N, f, f', hf, hff', ?_⟩
  rw [hN] at hDf'
  convert hDf' using 1
  simp only [map_add, map_zsmul, smul_add, add_assoc]

theorem exists_eq_mul_pow_of_isDivOf_eq (hF : IsFunField k F) (hn : 0 < n) (hS : IsKummerRelation n β S) {f₁ f₂ : F}
    {f₁' f₂' : F'} {D : HDiv k F} (h1 : S f₁ f₁') (h2 : S f₂ f₂') (hd1 : IsDivOf k F f₁ D)
    (hd2 : IsDivOf k F f₂ D) : ∃ c' : F', c' ≠ 0 ∧ f₁' = f₂' * c' ^ n := by
  have hf1 := (hS.ne _ _ h1).1
  have hf1' := (hS.ne _ _ h1).2
  have hf2 := (hS.ne _ _ h2).1
  have hf2' := (hS.ne _ _ h2).2
  have hx : IsDivOf k F (f₂ * f₁⁻¹) 0 := by
    have := isDivOf_mul_add₁₈ hd2 (isDivOf_inv₁₃ hd1)
    rwa [add_neg_cancel] at this
  obtain ⟨c, hc0, hc⟩ := pow_of_zero hF hn (mul_ne_zero hf2 (inv_ne_zero hf1)) hx
  have he : f₁ * c ^ n = f₂ := by rw [← hc]; field_simp
  have h3 : S f₂ f₁' := by
    have := hS.powL _ _ c hc0 h1
    rwa [he] at this
  have h4 := hS.mul _ _ _ _ h3 (hS.inv _ _ h2)
  rw [mul_inv_cancel₀ hf2] at h4
  obtain ⟨c', hc'⟩ := (hS.pow _ _ h4).1 ⟨1, one_pow n⟩
  refine ⟨c', ?_, ?_⟩
  · rintro rfl
    rw [zero_pow hn.ne'] at hc'
    exact mul_ne_zero hf1' (inv_ne_zero hf2') hc'.symm
  · rw [hc']; field_simp

theorem isAttachedDivisor_sub_mem_prin (hF : IsFunField k F) (hF' : IsFunField k' F') (hn : 0 < n)
    (hS : IsKummerRelation n β S) {E D : HDiv k F} {D₁' D₂' : HDiv k' F'} (h1 : IsAttachedDivisor n β S E D D₁')
    (h2 : IsAttachedDivisor n β S E D D₂') : D₁' - D₂' ∈ Prin k' F' := by
  obtain ⟨f₁, f₁', hd1, hs1, hd1'⟩ := h1
  obtain ⟨f₂, f₂', hd2, hs2, hd2'⟩ := h2
  obtain ⟨c', hc0, hc⟩ := exists_eq_mul_pow_of_isDivOf_eq hF hn hS hs1 hs2 hd1 hd2
  obtain ⟨Dc, hDc⟩ := nonzeroFunctionHasDivisor_holds k' F' hF' c' hc0
  have h3 := isDivOf_mul_add₁₈ hd2' (isDivOf_pow₁₀ hDc n)
  rw [← hc] at h3
  have hu := fontaineMazurCompatibleSystem₂_div_uniq hF' hd1' h3
  have hu' : divisorEquivOfPlaceEquiv β E + (n : ℤ) • D₁' = divisorEquivOfPlaceEquiv β E + (n : ℤ) • (D₂' + Dc) := by
    rw [hu, smul_add, add_assoc]
  have : D₁' = D₂' + Dc := divisor_eq_of_natCast_zsmul_eq hn (add_left_cancel hu')
  refine ⟨c', hc0, ?_⟩
  rw [this, add_sub_cancel_left]
  exact hDc

theorem isAttachedDivisor_of_sub_mem_prin (hS : IsKummerRelation n β S) {E D : HDiv k F} {D₁' D₂' : HDiv k' F'}
    (h1 : IsAttachedDivisor n β S E D D₁') (h : D₂' - D₁' ∈ Prin k' F') : IsAttachedDivisor n β S E D D₂' := by
  obtain ⟨f, f', hd, hs, hd'⟩ := h1
  obtain ⟨g, hg0, hg⟩ := h
  refine ⟨f, f' * g ^ n, hd, hS.powR _ _ g hg0 hs, ?_⟩
  have := isDivOf_mul_add₁₈ hd' (isDivOf_pow₁₀ hg n)
  convert this using 1
  rw [smul_sub]; abel

theorem isAttachedDivisor_add (hS : IsKummerRelation n β S) {E₁ D₁ E₂ D₂ : HDiv k F} {D₁' D₂' : HDiv k' F'}
    (h1 : IsAttachedDivisor n β S E₁ D₁ D₁') (h2 : IsAttachedDivisor n β S E₂ D₂ D₂') :
    IsAttachedDivisor n β S (E₁ + E₂) (D₁ + D₂) (D₁' + D₂') := by
  obtain ⟨f₁, f₁', a1, s1, b1⟩ := h1
  obtain ⟨f₂, f₂', a2, s2, b2⟩ := h2
  refine ⟨f₁ * f₂, f₁' * f₂', ?_, hS.mul _ _ _ _ s1 s2, ?_⟩
  · convert isDivOf_mul_add₁₈ a1 a2 using 1
    rw [smul_add]; abel
  · convert isDivOf_mul_add₁₈ b1 b2 using 1
    rw [map_add, smul_add]; abel

theorem isAttachedDivisor_zero (hn : 0 < n) (hS : IsKummerRelation n β S) {D : HDiv k F} (hD : D ∈ Prin k F) :
    IsAttachedDivisor n β S 0 D 0 := by
  obtain ⟨g, hg0, hg⟩ := hD
  obtain ⟨h', hh⟩ := hS.tot 1 one_ne_zero
  obtain ⟨c', hc'⟩ := (hS.pow _ _ hh).1 ⟨1, one_pow n⟩
  have hh0 := (hS.ne _ _ hh).2
  have hc0 : c' ≠ 0 := by
    rintro rfl
    rw [zero_pow hn.ne'] at hc'
    exact hh0 hc'.symm
  have h1 := hS.powR _ _ c'⁻¹ (inv_ne_zero hc0) hh
  rw [← hc', inv_pow, mul_inv_cancel₀ (pow_ne_zero n hc0)] at h1
  have h2 := hS.powL _ _ g hg0 h1
  rw [one_mul] at h2
  refine ⟨g ^ n, 1, ?_, h2, ?_⟩
  · simpa using isDivOf_pow₁₀ hg n
  · simpa using (isDivOf_one_zero₈ (k := k') (F := F'))
end

end G
end PadicSections

end
