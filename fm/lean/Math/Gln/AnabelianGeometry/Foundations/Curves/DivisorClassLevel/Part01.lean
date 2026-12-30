import Gln.AnabelianGeometry.Foundations.Curves.DivisorClassLevel.Lemmas

noncomputable section
open scoped Classical

namespace PadicSections
namespace G
namespace FunctionFieldLFunctionRoots₂

open FunctionFieldLFunctionRoots

section
variable {k L κ F : Type} [Field k] [Field L] [Algebra k L] [Field κ] [Field F] [Algebra k κ]
  [Algebra κ F] [Algebra L F]

theorem constantReductionLift_loc {w : ValuationSubring κ} {u : ValuationSubring F} {rd : u →+* L}
    {rp : B.HPlace κ F → B.HPlace k L} (hR : IsConstantReduction (k := k) (L := L) w u rd rp) (hF : B.IsFunField κ F)
    {ϖ : κ} (hϖ : w.valuation ϖ < 1) (f : B.HPlace k L → u) {G : F} (a : κ) (ha : a ≠ 0)
    (hG0 : G ≠ 0) (hdiv : ∀ x, dvF κ G x = dvF κ (1 + algebraMap κ F ϖ * f (rp x)) x)
    (c : κ) (hc : c ≠ 0) (hA : (algebraMap κ F a * G - 1) * algebraMap κ F c⁻¹ ∈ u)
    (hB : algebraMap κ F (ϖ * c⁻¹) ∈ u) (y : B.HPlace k L) :
    rd ⟨_, hA⟩ - rd ⟨_, hB⟩ * rd (f y) ∈ y.1 ∧ ∀ x, rp x = y →
      w.valuation (vl x ((algebraMap κ F a * G / (1 + algebraMap κ F ϖ * f y) - 1) *
        algebraMap κ F c⁻¹) - algebraMap k κ (vl y (rd ⟨_, hA⟩ - rd ⟨_, hB⟩ * rd (f y)))) < 1 := by
  have hϖu : algebraMap κ F ϖ ∈ u := (constantReduction_mem hR ϖ).2 ((w.valuation_le_one_iff ϖ).1 hϖ.le)
  have hϖlt : u.valuation (algebraMap κ F ϖ) < 1 := (constantReduction_vlt hR ϖ).2 hϖ
  have hgv := constantReduction_auxiliaryFunction hR hϖ (f y)
  have hgne := constantReduction_auxiliaryFunction_ne hR hϖ (f y)
  have hginv : (1 + algebraMap κ F ϖ * f y)⁻¹ ∈ u :=
    (u.valuation_le_one_iff _).1 (by rw [map_inv₀, hgv, inv_one])
  set ϖu : u := ⟨_, hϖu⟩ with hϖudef
  set gi : u := ⟨_, hginv⟩ with hgidef
  have hgig : gi * (1 + ϖu * f y) = 1 := Subtype.ext (by
    simp only [hgidef, hϖudef, MulMemClass.coe_mul, AddMemClass.coe_add, OneMemClass.coe_one]
    exact inv_mul_cancel₀ hgne)
  have hrdϖ : rd ϖu = 0 := constantReduction_rd0 hR ϖu hϖlt
  have hrdgi : rd gi = 1 := by
    have := congrArg rd hgig
    rw [map_mul, map_add, map_mul, map_one, hrdϖ, zero_mul, add_zero, mul_one] at this
    exact this
  set Au : u := ⟨_, hA⟩ with hAudef
  set Bu : u := ⟨_, hB⟩ with hBudef
  have hψ : (((Au - Bu * f y) * gi : u) : F) =
      (algebraMap κ F a * G / (1 + algebraMap κ F ϖ * f y) - 1) * algebraMap κ F c⁻¹ := by
    simp only [hAudef, hBudef, hgidef, MulMemClass.coe_mul, AddSubgroupClass.coe_sub]
    rw [map_mul, map_inv₀]
    have hc' : algebraMap κ F c ≠ 0 := (map_ne_zero _).2 hc
    field_simp
    ring
  have hdisc : ∀ x, rp x = y → (((Au - Bu * f y) * gi : u) : F) ∈ x.1 := by
    intro x hx
    rw [hψ]
    have hne' : (1 + algebraMap κ F ϖ * f (rp x)) ≠ 0 := by rw [hx]; exact hgne
    have hv0 := valuation_eq_of_functionDivisor_eq hF hG0 hne' x (hdiv x)
    rw [hx] at hv0
    have hv : x.1.valuation (algebraMap κ F a * G) = x.1.valuation (1 + algebraMap κ F ϖ * f y) := by
      rw [map_mul, valuation_place_const_eq_one x ha, one_mul, hv0]
    have hmem : algebraMap κ F a * G / (1 + algebraMap κ F ϖ * f y) ∈ x.1 :=
      (x.1.valuation_le_one_iff _).1 (by
        rw [map_div₀, hv, div_self (by rw [Ne, Valuation.zero_iff]; exact hgne)])
    exact x.1.mul_mem _ _ (x.1.sub_mem hmem x.1.one_mem) (x.2.1 _)
  obtain ⟨h1, h2⟩ := hR.2.2.2.2.2.2 _ y hdisc
  have hrd : rd ((Au - Bu * f y) * gi) = rd Au - rd Bu * rd (f y) := by
    rw [map_mul, hrdgi, mul_one, map_sub, map_mul]
  rw [hrd] at h1 h2
  refine ⟨h1, fun x hx => ?_⟩
  have := h2 x hx
  rw [hψ] at this
  exact this

end

section
variable {k L κ F : Type} [Field k] [IsAlgClosed k] [Field L] [Algebra k L] [Field κ] [IsAlgClosed κ]
  [Field F] [Algebra k κ] [Algebra κ F] [Algebra L F]

theorem divisorClassLevel_reduction_lift (hL : B.IsFunField k L) (hF : B.IsFunField κ F)
    (hcomp : ∀ a, algebraMap L F (algebraMap k L a) = algebraMap κ F (algebraMap k κ a))
    (w : ValuationSubring κ) (u : ValuationSubring F) (rd : u →+* L)
    (rp : B.HPlace κ F → B.HPlace k L) (ϖ : κ) (f : B.HPlace k L → u) (G : F)
    (hR : IsConstantReduction (k := k) (L := L) w u rd rp) (hϖ : w.valuation ϖ < 1) (hG0 : G ≠ 0)
    (hdiv : ∀ x, dvF κ G x = dvF κ (1 + algebraMap κ F ϖ * f (rp x)) x) :
    ∃ (a : κ) (h : u), algebraMap κ F a * G = 1 + algebraMap κ F ϖ * h ∧
      (ϖ ≠ 0 → ∀ y, rd (f y) - rd h ∈ y.1) := by
  obtain ⟨y₀⟩ := nonempty_place_of_isFunField hL
  obtain ⟨x₀, hx₀⟩ := constantReduction_fib hR y₀
  have hyp408 := constantReduction_auxiliaryFunction_ne hR hϖ (f y₀)
  have hd0 := hdiv x₀
  rw [hx₀] at hd0
  have hv0 := valuation_eq_of_functionDivisor_eq hF hG0 hyp408 x₀ hd0
  have hqv : x₀.1.valuation (G / (1 + algebraMap κ F ϖ * f y₀)) = 1 := by
    rw [map_div₀, hv0, div_self (by rw [Ne, Valuation.zero_iff]; exact hyp408)]
  have hq : G / (1 + algebraMap κ F ϖ * f y₀) ∈ x₀.1 := (x₀.1.valuation_le_one_iff _).1 hqv.le
  have hb := valuation_sub_vl_lt_one hF x₀ _ hq
  set b := vl x₀ (G / (1 + algebraMap κ F ϖ * f y₀)) with hbdef
  have hb0 : b ≠ 0 := by
    intro h
    rw [h, map_zero, sub_zero, hqv] at hb
    exact lt_irrefl _ hb
  have hιb : algebraMap κ F b ≠ 0 := (map_ne_zero _).2 hb0
  have ha : b⁻¹ ≠ 0 := inv_ne_zero hb0
  have hvalQuotSubOneLt : x₀.1.valuation (algebraMap κ F b⁻¹ * G / (1 + algebraMap κ F ϖ * f y₀) - 1) < 1 := by
    have he : algebraMap κ F b⁻¹ * G / (1 + algebraMap κ F ϖ * f y₀) - 1 =
        algebraMap κ F b⁻¹ * (G / (1 + algebraMap κ F ϖ * f y₀) - algebraMap κ F b) := by
      rw [map_inv₀]
      field_simp
    rw [he, map_mul, valuation_place_const_eq_one x₀ ha, one_mul]
    exact hb
  have hkey : u.valuation (algebraMap κ F b⁻¹ * G - 1) ≤ u.valuation (algebraMap κ F ϖ) := by
    by_contra hlt
    push Not at hlt
    have hH1 : algebraMap κ F b⁻¹ * G - 1 ≠ 0 := by
      intro h
      rw [h, map_zero] at hlt
      exact not_lt_zero' hlt
    obtain ⟨c, hc⟩ := hR.2.2.2.1 (algebraMap κ F b⁻¹ * G - 1)
    have hc0 : c ≠ 0 := by
      intro h
      rw [h, map_zero, map_zero, Valuation.zero_iff] at hc
      exact hH1 hc
    have hιc : u.valuation (algebraMap κ F c) ≠ 0 := by
      rw [Ne, Valuation.zero_iff]; exact (map_ne_zero _).2 hc0
    have hAv : u.valuation ((algebraMap κ F b⁻¹ * G - 1) * algebraMap κ F c⁻¹) = 1 := by
      rw [map_mul, map_inv₀ (algebraMap κ F) c, map_inv₀ u.valuation, hc, mul_inv_cancel₀ hιc]
    have hA : (algebraMap κ F b⁻¹ * G - 1) * algebraMap κ F c⁻¹ ∈ u :=
      (u.valuation_le_one_iff _).1 hAv.le
    have hBv : u.valuation (algebraMap κ F (ϖ * c⁻¹)) < 1 := by
      rw [map_mul, map_mul, map_inv₀ (algebraMap κ F) c, map_inv₀ u.valuation, ← div_eq_mul_inv, div_lt_one₀ (zero_lt_iff.2 hιc), ← hc]
      exact hlt
    have hB : algebraMap κ F (ϖ * c⁻¹) ∈ u := (u.valuation_le_one_iff _).1 hBv.le
    have hrdB : rd ⟨_, hB⟩ = 0 := constantReduction_rd0 hR _ hBv
    have hloc := fun y => constantReductionLift_loc hR hF hϖ f b⁻¹ ha hG0 hdiv c hc0 hA hB y
    have hreg : ∀ y : B.HPlace k L, rd ⟨_, hA⟩ ∈ y.1 := fun y => by
      have := (hloc y).1
      rwa [hrdB, zero_mul, sub_zero] at this
    obtain ⟨μ, hμ⟩ := exists_const_of_forall_mem_place hL _ hreg
    have h7 := (hloc y₀).2 x₀ hx₀
    rw [hrdB, zero_mul, sub_zero, hμ, vl_eq_of_isFunField_of_valuation_lt_one hL y₀ (algebraMap k L μ) μ (by simp)] at h7
    have hv00 : vl x₀ ((algebraMap κ F b⁻¹ * G / (1 + algebraMap κ F ϖ * f y₀) - 1) *
        algebraMap κ F c⁻¹) = 0 :=
      vl_eq_of_isFunField_of_valuation_lt_one hF x₀ _ 0 (by
        rw [map_zero, sub_zero, map_mul, valuation_place_const_eq_one x₀ (inv_ne_zero hc0), mul_one]
        exact hvalQuotSubOneLt)
    rw [hv00, zero_sub, Valuation.map_neg] at h7
    have hμ0 := constantReduction_k0 hR hcomp μ h7
    exact constantReduction_ne_zero hR ⟨_, hA⟩ hAv (by rw [hμ, hμ0, map_zero])
  by_cases hϖ0 : ϖ = 0
  · have h0 : algebraMap κ F b⁻¹ * G - 1 = 0 := by
      rw [hϖ0, map_zero, map_zero] at hkey
      exact (Valuation.zero_iff _).1 (le_antisymm hkey zero_le')
    refine ⟨b⁻¹, 0, ?_, fun h => absurd hϖ0 h⟩
    rw [ZeroMemClass.coe_zero, mul_zero, add_zero]
    exact sub_eq_zero.1 h0
  · have hιϖ : algebraMap κ F ϖ ≠ 0 := (map_ne_zero _).2 hϖ0
    have hvϖ : u.valuation (algebraMap κ F ϖ) ≠ 0 := by rw [Ne, Valuation.zero_iff]; exact hιϖ
    have hh : (algebraMap κ F b⁻¹ * G - 1) * algebraMap κ F ϖ⁻¹ ∈ u :=
      (u.valuation_le_one_iff _).1 (by
        rw [map_mul, map_inv₀ (algebraMap κ F) ϖ, map_inv₀ u.valuation, ← div_eq_mul_inv, div_le_one₀ (zero_lt_iff.2 hvϖ)]
        exact hkey)
    have hB1 : algebraMap κ F (ϖ * ϖ⁻¹) ∈ u := by
      rw [mul_inv_cancel₀ hϖ0, map_one]; exact u.one_mem
    refine ⟨b⁻¹, ⟨_, hh⟩, ?_, fun _ y => ?_⟩
    · change algebraMap κ F b⁻¹ * G = 1 + algebraMap κ F ϖ * ((algebraMap κ F b⁻¹ * G - 1) *
        algebraMap κ F ϖ⁻¹)
      rw [map_inv₀ (algebraMap κ F) ϖ]
      field_simp
      ring
    · have h1 := (constantReductionLift_loc hR hF hϖ f b⁻¹ ha hG0 hdiv ϖ hϖ0 hh hB1 y).1
      have hB1' : rd ⟨_, hB1⟩ = 1 := by
        have he : (⟨_, hB1⟩ : u) = 1 := Subtype.ext (by
          simp only [OneMemClass.coe_one]; rw [mul_inv_cancel₀ hϖ0, map_one])
        rw [he, map_one]
      rw [hB1', one_mul] at h1
      rw [← neg_sub]
      exact y.1.neg_mem _ h1

end

theorem divisorClassLevel_lifting_holds : ReductionLevelClassProperty := by
  intro k L κ F _ _ _ _ _ _ _ _ _ _ hL hF _ hcomp _ _ w u rd rp ϖ f G hR hϖ _ hG0 hdiv
  exact divisorClassLevel_reduction_lift hL hF hcomp w u rd rp ϖ f G hR hϖ hG0 hdiv

end FunctionFieldLFunctionRoots₂
end G
end PadicSections
