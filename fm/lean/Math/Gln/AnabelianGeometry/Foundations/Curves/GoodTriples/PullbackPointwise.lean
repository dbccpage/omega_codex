import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.GoodTriples.SufficiencyFromPullback

noncomputable section

namespace PadicSections
namespace G

open PadicSections.B PadicSections.O

section
variable {k F : Type} [Field k] [Field F] [Algebra k F]

theorem divisor_apply_nonneg {D : HDiv k F} (h : 0 ≤ D) (V : HPlace k F) : 0 ≤ D V := by
  simpa using (Finsupp.le_def.1 h) V

theorem isReducedPair_divisorSubInf_add {A B Za Zb : HDiv k F} (hA0 : 0 ≤ A) (hB0 : 0 ≤ B) (hA1 : ∀ V, A V ≤ 1)
    (hB1 : ∀ V, B V ≤ 1) (hZ : IsReducedPair Za Zb)
    (hoff : ∀ V, (Za V ≠ 0 ∨ Zb V ≠ 0) → A V = 0 ∧ B V = 0) :
    IsReducedPair (DivisorSubInf A B + Za) (DivisorSubInf B A + Zb) := by
  obtain ⟨ha, hb, hab, hne⟩ := hZ
  refine ⟨Finsupp.le_def.2 fun V => ?_, Finsupp.le_def.2 fun V => ?_, fun V => ?_, ?_⟩
  · have := divisor_apply_nonneg hA0 V; have := divisor_apply_nonneg hB0 V; have := divisor_apply_nonneg ha V
    simp only [Finsupp.coe_zero, Pi.zero_apply, Finsupp.add_apply, divisorSubInf_apply]; omega
  · have := divisor_apply_nonneg hA0 V; have := divisor_apply_nonneg hB0 V; have := divisor_apply_nonneg hb V
    simp only [Finsupp.coe_zero, Pi.zero_apply, Finsupp.add_apply, divisorSubInf_apply]; omega
  · have := divisor_apply_nonneg hA0 V; have := divisor_apply_nonneg hB0 V; have := divisor_apply_nonneg ha V
    have := divisor_apply_nonneg hb V; have := hA1 V; have := hB1 V; have h3 := hab V
    simp only [Finsupp.add_apply] at h3
    simp only [Finsupp.add_apply, divisorSubInf_apply]
    by_cases hz : Za V ≠ 0 ∨ Zb V ≠ 0
    · have := hoff V hz; omega
    · push Not at hz; omega
  · intro h0; apply hne; ext V
    have h1 := DFunLike.congr_fun h0 V
    have := divisor_apply_nonneg hA0 V; have := divisor_apply_nonneg hB0 V; have := divisor_apply_nonneg ha V
    simp only [Finsupp.coe_zero, Pi.zero_apply, Finsupp.add_apply, divisorSubInf_apply] at *
    omega

theorem inf_apply_eq_zero_or_one {A B Za Zb : HDiv k F} (hA0 : 0 ≤ A) (hB0 : 0 ≤ B) (hA1 : ∀ V, A V ≤ 1)
    (hB1 : ∀ V, B V ≤ 1)
    (hoff : ∀ V, (Za V ≠ 0 ∨ Zb V ≠ 0) → A V = 0 ∧ B V = 0) (V : HPlace k F) :
    (A ⊓ B) V = 0 ∨ ((A ⊓ B) V = 1 ∧ (DivisorSubInf A B + Za) V = 0 ∧ (DivisorSubInf B A + Zb) V = 0) := by
  have := divisor_apply_nonneg hA0 V; have := divisor_apply_nonneg hB0 V; have := hA1 V; have := hB1 V
  simp only [Finsupp.inf_apply, Finsupp.add_apply, divisorSubInf_apply]
  by_cases hz : Za V ≠ 0 ∨ Zb V ≠ 0
  · have := hoff V hz; left; omega
  · push Not at hz; omega

theorem add_eq_divisorSubInf_add_inf_left (A B Za : HDiv k F) : A + Za = DivisorSubInf A B + Za + A ⊓ B := by
  ext V; simp only [Finsupp.add_apply, Finsupp.inf_apply, divisorSubInf_apply]; omega

theorem add_eq_divisorSubInf_add_inf_right (A B Zb : HDiv k F) : B + Zb = DivisorSubInf B A + Zb + A ⊓ B := by
  ext V; simp only [Finsupp.add_apply, Finsupp.inf_apply, divisorSubInf_apply]; omega

theorem divisorSubInf_sub_divisorSubInf (A B : HDiv k F) : DivisorSubInf A B - DivisorSubInf B A = A - B := by
  ext V; simp only [Finsupp.sub_apply, divisorSubInf_apply]; omega

end

theorem divisorEquivOfPlaceEquiv_symm_apply {k F k' F' : Type} [Field k] [Field F] [Algebra k F] [Field k']
    [Field F'] [Algebra k' F'] (β : HPlace k F ≃ HPlace k' F') (D : HDiv k' F') (V : HPlace k F) :
    (divisorEquivOfPlaceEquiv β).symm D V = D (β V) := by
  simp [divisorEquivOfPlaceEquiv, Finsupp.domCongr_apply, Finsupp.equivMapDomain_apply]

theorem isReducedPair_symm_divisorEquivOfPlaceEquiv {k F k' F' : Type} [Field k] [Field F] [Algebra k F] [Field k']
    [Field F'] [Algebra k' F'] (β : HPlace k F ≃ HPlace k' F') {Za Zb : HDiv k' F'}
    (hZ : IsReducedPair Za Zb) : IsReducedPair ((divisorEquivOfPlaceEquiv β).symm Za) ((divisorEquivOfPlaceEquiv β).symm Zb) := by
  obtain ⟨ha, hb, hab, hne⟩ := hZ
  refine ⟨Finsupp.le_def.2 fun V => ?_, Finsupp.le_def.2 fun V => ?_, fun V => ?_, ?_⟩
  · simpa [divisorEquivOfPlaceEquiv_symm_apply] using divisor_apply_nonneg ha (β V)
  · simpa [divisorEquivOfPlaceEquiv_symm_apply] using divisor_apply_nonneg hb (β V)
  · simpa [divisorEquivOfPlaceEquiv_symm_apply] using hab (β V)
  · intro h0; apply hne
    have := congrArg (divisorEquivOfPlaceEquiv β) h0
    simpa using this

end G
end PadicSections

end
