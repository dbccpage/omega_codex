import Gln.AnabelianGeometry.Foundations.Curves.FieldMap.Statement
import Gln.AnabelianGeometry.Foundations.CurvesGoodReduction.Curves.BasicProperties
import Gln.AnabelianGeometry.Foundations.CurvesGoodReduction.ConstantExtension.DescentLemmas

namespace PadicSections
namespace G

open PadicSections.B

section
variable {K F : Type} [Field K] [Field F] [Algebra K F]

theorem valuation_const_eq_one_of_ne_zero₂ (V : HPlace K F) {c : K} (hc : c ≠ 0) :
    V.1.valuation (algebraMap K F c) = 1 := by
  have h1 : V.1.valuation (algebraMap K F c) ≤ 1 := (V.1.valuation_le_one_iff _).2 (V.2.1 c)
  have h2 : V.1.valuation (algebraMap K F c⁻¹) ≤ 1 := (V.1.valuation_le_one_iff _).2 (V.2.1 _)
  rw [map_inv₀, map_inv₀] at h2
  have h0 : V.1.valuation (algebraMap K F c) ≠ 0 := by simp [hc]
  exact le_antisymm h1 ((inv_le_one₀ (zero_lt_iff.2 h0)).1 h2)

theorem isDivOf_mul_add₇ {f g : F} {D E : HDiv K F} (hf : IsDivOf K F f D) (hg : IsDivOf K F g E) :
    IsDivOf K F (f * g) (D + E) := by
  intro V t ht
  rw [map_mul, hf V t ht, hg V t ht, Finsupp.add_apply, zpow_add₀ (Voc_unif_ne_zero V ht)]

theorem isDivOf_inv₄ {f : F} {D : HDiv K F} (hf : IsDivOf K F f D) : IsDivOf K F f⁻¹ (-D) := by
  intro V t ht
  rw [map_inv₀, hf V t ht, Finsupp.neg_apply, zpow_neg]

theorem isDivOf_const_zero {c : K} (hc : c ≠ 0) : IsDivOf K F (algebraMap K F c) 0 := by
  intro V t ht
  rw [valuation_const_eq_one_of_ne_zero₂ V hc]
  simp

theorem isDivOf_const_mul {c : K} (hc : c ≠ 0) {f : F} {D : HDiv K F} (hf : IsDivOf K F f D) :
    IsDivOf K F (algebraMap K F c * f) D := by
  simpa using isDivOf_mul_add₇ (isDivOf_const_zero (F := F) hc) hf

theorem isDivOf_pow_nsmul₅ {f : F} {D : HDiv K F} (hf : IsDivOf K F f D) (n : ℕ) :
    IsDivOf K F (f ^ n) (n • D) := by
  intro V t ht
  rw [map_pow, hf V t ht, Finsupp.smul_apply, ← zpow_natCast, ← zpow_mul, nsmul_eq_mul, mul_comm]

theorem eq_of_isDivOf_of_isDivOf (hU : ∀ V : HPlace K F, ∃ t, IsUnif V t) {f : F} {D D' : HDiv K F}
    (h1 : IsDivOf K F f D) (h2 : IsDivOf K F f D') : D = D' := by
  ext V
  obtain ⟨t, ht⟩ := hU V
  exact (zpow_right_strictAnti₀ (zero_lt_iff.2 (Voc_unif_ne_zero V ht)) ht.1).injective
    ((h1 V t ht).symm.trans (h2 V t ht))

theorem ne_zero_of_isDivOf_of_nonempty (hne : Nonempty (HPlace K F)) (hU : ∀ V : HPlace K F, ∃ t, IsUnif V t)
    {f : F} {D : HDiv K F} (h : IsDivOf K F f D) : f ≠ 0 := by
  rintro rfl
  obtain ⟨V⟩ := hne
  obtain ⟨t, ht⟩ := hU V
  have h1 := h V t ht
  rw [map_zero] at h1
  exact zpow_ne_zero _ (Voc_unif_ne_zero V ht) h1.symm

end

structure FunctionFieldDivisorFacts (K F : Type) [Field K] [Field F] [Algebra K F] : Prop where
  unif : ∀ V : HPlace K F, ∃ t, IsUnif V t
  ne : Nonempty (HPlace K F)
  ex : ∀ f : F, f ≠ 0 → ∃ D, IsDivOf K F f D
  cst : ∀ f : F, IsDivOf K F f 0 → ∃ c : K, f = algebraMap K F c

theorem functionFieldDivisorFacts_of {K F : Type} [Field K] [Field F] [Algebra K F] [IsAlgClosed K]
    (hF : IsFunField K F) : FunctionFieldDivisorFacts K F := by
  obtain ⟨-, hU, hD, hL, hinf, -, -⟩ := PadicSections.V.CBaseT_base K F hF
  exact ⟨hU, @Infinite.nonempty _ hinf, hD, fun f hf => PadicSections.V.exists_eq_const_of_isDivOf_zero hL hf⟩

theorem divisorPushforward_injective {k L k' L' : Type} [Field k] [Field L] [Algebra k L] [Field k'] [Field L']
    [Algebra k' L'] (be : HPlace k L ≃ HPlace k' L') : Function.Injective (DivisorPushforward be) :=
  Finsupp.mapDomain_injective be.injective

end G
end PadicSections
