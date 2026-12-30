import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.CorrespondenceAdditivity.DivisorDescentStatement
import Gln.AnabelianGeometry.Foundations.Curves.QuadraticSectionValues.GeneratorFunction
import Gln.AnabelianGeometry.Foundations.Curves.UltraproductRiemannRoch.ValuationLemmas
import Gln.AnabelianGeometry.Foundations.FinitenessOfRationalPoints.DivisorClasses.ConstantOfTrivialDivisor

noncomputable section

open Classical

namespace PadicSections.G.Mv

open PadicSections.G.ThetaVarieties

theorem divisorRationalPlusPrincipal_holds : DivisorRationalPlusPrincipal := by
  intro p K k Ω _ _ _ _ _ _ _ hp hU C hC E X hE hX hXd hfl
  have hF := hC.1
  obtain ⟨G₀, hG₀, -, hcl⟩ := placeDivisorFifthStatement_of rationalDivisorDifference_holds p K k Ω hp hU C hC (k0 K k Ω)
  obtain ⟨y, hyP, hXy⟩ := ((hcl X hXd).1).mp hfl
  have hX₀ : X + y ∈ RationallySpannedDivisors C (k0 K k Ω) := (hG₀ _).mp hXy
  refine ⟨X + y, hX₀, ?_⟩
  obtain ⟨g₁, hg₁0, hg₁⟩ := hyP
  obtain ⟨GE, hGE, -, -⟩ := placeDivisorFifthStatement_of rationalDivisorDifference_holds p K k Ω hp hU C hC E
  have hyE : y ∈ RationallySpannedDivisors C E := by
    have h1 := GE.sub_mem ((hGE _).mpr (RationalDivisorMonotone.gl_mono hE hX₀)) ((hGE X).mpr hX)
    rw [add_sub_cancel_left] at h1
    exact (hGE _).mp h1
  have hZ : X - (X + y) = -y := by abel
  rw [hZ]
  have hdiv₀ : B.IsDivOf Ω C.F g₁⁻¹ (-y) := fun V t ht => by
    rw [map_inv₀, hg₁ V t ht, Finsupp.neg_apply, zpow_neg]
  have hf₀ : g₁⁻¹ ∈ B.LSp (-(-y)) := TensorMulRiemannRoch.mem_LSp_of_div C hdiv₀
  rw [neg_neg] at hf₀
  have hsp : B.LSp y = Submodule.span Ω ((B.LSp y : Set C.F) ∩ C.FunctionSubfieldOver E) := by
    have h0 := hyE 0
    have e : y + C.nInf 0 = y := by simp [Cv.nInf]
    rw [e] at h0
    exact h0
  obtain ⟨f, ⟨hfL, hfE⟩, hf0⟩ : ∃ f ∈ (B.LSp y : Set C.F) ∩ C.FunctionSubfieldOver E, f ≠ 0 := by
    by_contra hno
    push Not at hno
    have hle : B.LSp y ≤ ⊥ := by
      rw [hsp, Submodule.span_le]
      intro x hx
      rw [hno x hx]
      exact (⊥ : Submodule Ω C.F).zero_mem
    have := hle hf₀
    rw [Submodule.mem_bot] at this
    exact inv_ne_zero hg₁0 this
  have hInL : B.InL y f := (mem_riemannRochSpace_iff₄ y f).mp hfL
  have hreg : ∀ V : C.CurvePlace₂, f * g₁ ∈ V.1 := by
    intro V
    obtain ⟨t, ht⟩ := PadicSections.V.Sec4RUnifB_unif.{0} Ω C.F hF V
    rw [← V.1.valuation_le_one_iff, map_mul, hg₁ V t ht]
    have h1 := hInL V t ht
    have ht0 := B.Voc_unif_ne_zero V ht
    calc V.1.valuation f * V.1.valuation t ^ y V ≤ V.1.valuation t ^ (-(y V)) * V.1.valuation t ^ y V := by
          gcongr
      _ = 1 := by rw [← zpow_add₀ ht0, neg_add_cancel, zpow_zero]
  have hconst : f * g₁ ∈ Set.range (algebraMap Ω C.F) := by
    by_contra hc
    have ht : Transcendental Ω (f * g₁) := fun ha => hc (hF.2.2 _ ha)
    have ht' : Transcendental Ω (f * g₁)⁻¹ := by
      intro ha; exact ht (by simpa using ha.inv)
    obtain ⟨V, hV⟩ := B.CutNOPushK_place ht'
    have hr := hreg V
    have hne : f * g₁ ≠ 0 := mul_ne_zero hf0 hg₁0
    have h1 : V.1.valuation (f * g₁) ≤ 1 := (V.1.valuation_le_one_iff _).mpr hr
    rw [map_inv₀] at hV
    have h2 : V.1.valuation (f * g₁) ≠ 0 := (Valuation.ne_zero_iff _).2 hne
    exact absurd (mul_lt_one_of_lt_of_le hV h1) (by rw [inv_mul_cancel₀ h2]; exact lt_irrefl 1)
  obtain ⟨c, hc⟩ := hconst
  have hc0 : c ≠ 0 := by
    rintro rfl; rw [map_zero] at hc; exact mul_ne_zero hf0 hg₁0 hc.symm
  have hfeq : f = algebraMap Ω C.F c * g₁⁻¹ := by
    rw [hc]; field_simp
  refine ⟨f, hfE, hf0, fun V t ht => ?_⟩
  have hv1 : V.1.valuation (algebraMap Ω C.F c) = 1 := by
    apply le_antisymm ((V.1.valuation_le_one_iff _).mpr (V.2.1 c))
    have h1 : V.1.valuation (algebraMap Ω C.F c⁻¹) ≤ 1 := (V.1.valuation_le_one_iff _).mpr (V.2.1 _)
    by_contra hlt
    rw [not_le] at hlt
    exact absurd (mul_lt_one_of_lt_of_le hlt h1) (by
      rw [← map_mul, ← map_mul, mul_inv_cancel₀ hc0, map_one, map_one]; exact lt_irrefl 1)
  rw [hfeq, map_mul, hv1, one_mul, hdiv₀ V t ht]

end PadicSections.G.Mv
