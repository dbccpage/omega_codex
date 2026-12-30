import Gln.AnabelianGeometry.Foundations.Curves.FrobeniusOnDivisors.ReductionCommutes

noncomputable section
open scoped Classical

namespace PadicSections
namespace G
namespace FunctionFieldLFunctionRoots₂

open FunctionFieldLFunctionRoots

theorem dvF_mul {κ F : Type} [Field κ] [IsAlgClosed κ] [Field F] [Algebra κ F] (hF : B.IsFunField κ F)
    {f g : F} (hf : f ≠ 0) (hg : g ≠ 0) : dvF κ (f * g) = dvF κ f + dvF κ g := by
  refine dvF_eq hF (mul_ne_zero hf hg) fun V t ht => ?_
  rw [map_mul, RiemannRochSpaceMembership.isDivOf_functionDivisor hF hf V t ht, RiemannRochSpaceMembership.isDivOf_functionDivisor hF hg V t ht, Finsupp.add_apply,
    zpow_add₀ (B.Voc_unif_ne_zero V ht)]

theorem jl_add {k L κ F : Type} [Field k] [Field L] [Algebra k L] [Field κ] [IsAlgClosed κ] [Field F]
    [Algebra k κ] [Algebra κ F] [Algebra L F] (hF : B.IsFunField κ F)
    {w : ValuationSubring κ} {u : ValuationSubring F} {rd : u →+* L} {rp : B.HPlace κ F → B.HPlace k L}
    (hR : IsConstantReduction (k := k) (L := L) w u rd rp) {ϖ : κ} (hϖ : w.valuation ϖ < 1) {E₁ E₂ : B.HDiv κ F}
    (h₁ : IsLevelDivisorClass u rp ϖ E₁) (h₂ : IsLevelDivisorClass u rp ϖ E₂) : IsLevelDivisorClass u rp ϖ (E₁ + E₂) := by
  obtain ⟨f₁, E₁', hs₁, he₁, hp₁⟩ := h₁
  obtain ⟨f₂, E₂', hs₂, he₂, hp₂⟩ := h₂
  let A : u := ⟨_, constantReduction_const_mem hR ((w.valuation_le_one_iff _).1 hϖ.le)⟩
  refine ⟨fun y => f₁ y + f₂ y + A * f₁ y * f₂ y, E₁' + E₂', ?_, fun x => ?_, ?_⟩
  · apply (hs₁.union hs₂).subset
    intro y hy
    by_contra hc
    simp only [Set.mem_union, Function.mem_support, not_or, not_not] at hc
    exact hy (by simp [hc.1, hc.2])
  · have e : (1 : F) + algebraMap κ F ϖ * ((f₁ (rp x) + f₂ (rp x) + A * f₁ (rp x) * f₂ (rp x) : u) : F) =
        (1 + algebraMap κ F ϖ * (f₁ (rp x) : F)) * (1 + algebraMap κ F ϖ * (f₂ (rp x) : F)) := by
      simp only [A]; push_cast; ring
    rw [e, dvF_mul hF (divisorPower_X_ne hR hϖ _) (divisorPower_X_ne hR hϖ _), Finsupp.add_apply, Finsupp.add_apply,
      he₁, he₂]
  · convert add_mem hp₁ hp₂ using 1; abel

theorem jl_neg {k L κ F : Type} [Field k] [Field L] [Algebra k L] [Field κ] [IsAlgClosed κ] [Field F]
    [Algebra k κ] [Algebra κ F] [Algebra L F] (hF : B.IsFunField κ F)
    {w : ValuationSubring κ} {u : ValuationSubring F} {rd : u →+* L} {rp : B.HPlace κ F → B.HPlace k L}
    (hR : IsConstantReduction (k := k) (L := L) w u rd rp) {ϖ : κ} (hϖ : w.valuation ϖ < 1) {E₁ : B.HDiv κ F}
    (h₁ : IsLevelDivisorClass u rp ϖ E₁) : IsLevelDivisorClass u rp ϖ (-E₁) := by
  have := hR.2.1
  obtain ⟨f₁, E₁', hs₁, he₁, hp₁⟩ := h₁
  let A : u := ⟨_, constantReduction_const_mem hR ((w.valuation_le_one_iff _).1 hϖ.le)⟩
  have rA : rd A = 0 := reduction_of_constant hR hϖ
  have hU : ∀ y, IsUnit (1 + A * f₁ y) := fun y =>
    isUnit_of_map_unit rd _ (by rw [map_add, map_mul, rA]; simp)
  have hUv : ∀ y, u.valuation (((1 + A * f₁ y : u)) : F) = 1 := fun y => (u.valuation_eq_one_iff _).1 (hU y)
  have hinv : ∀ y, (((1 + A * f₁ y : u)) : F)⁻¹ ∈ u := fun y => by
    rw [← u.valuation_le_one_iff, map_inv₀, hUv y, inv_one]
  let f : B.HPlace k L → u := fun y => ⟨-(f₁ y : F) * (((1 + A * f₁ y : u)) : F)⁻¹,
    u.mul_mem _ _ (u.neg_mem _ (f₁ y).2) (hinv y)⟩
  refine ⟨f, -E₁', ?_, fun x => ?_, ?_⟩
  · apply hs₁.subset
    intro y hy
    by_contra hc
    simp only [Function.mem_support, not_not] at hc
    exact hy (Subtype.ext (by simp [f, hc]))
  · have hX := divisorPower_X_ne hR hϖ (f₁ (rp x))
    have e : (1 : F) + algebraMap κ F ϖ * ((f (rp x) : u) : F) = 1 / (1 + algebraMap κ F ϖ * (f₁ (rp x) : F)) := by
      simp only [f, A]; push_cast
      field_simp
      ring
    rw [e, dvF_div hF one_ne_zero hX, constantReduction_dvF_one hF, zero_sub, Finsupp.neg_apply, Finsupp.neg_apply, he₁]
  · convert neg_mem hp₁ using 1; abel

theorem jl_zero {k L κ F : Type} [Field k] [Field L] [Algebra k L] [Field κ] [IsAlgClosed κ] [Field F]
    [Algebra κ F] [Algebra L F] (hF : B.IsFunField κ F) {u : ValuationSubring F}
    {rp : B.HPlace κ F → B.HPlace k L} (ϖ : κ) : IsLevelDivisorClass u rp ϖ (0 : B.HDiv κ F) :=
  ⟨fun _ => 0, 0, by simp, fun x => by simp [constantReduction_dvF_one hF], by simp⟩

theorem jl_nsmul {k L κ F : Type} [Field k] [Field L] [Algebra k L] [Field κ] [IsAlgClosed κ] [Field F]
    [Algebra k κ] [Algebra κ F] [Algebra L F] (hF : B.IsFunField κ F)
    {w : ValuationSubring κ} {u : ValuationSubring F} {rd : u →+* L} {rp : B.HPlace κ F → B.HPlace k L}
    (hR : IsConstantReduction (k := k) (L := L) w u rd rp) {ϖ : κ} (hϖ : w.valuation ϖ < 1) {E : B.HDiv κ F}
    (h : IsLevelDivisorClass u rp ϖ E) (n : ℕ) : IsLevelDivisorClass u rp ϖ (n • E) := by
  induction n with
  | zero => simpa using jl_zero hF (u := u) (rp := rp) ϖ
  | succ m ih => rw [succ_nsmul]; exact jl_add hF hR hϖ ih h

theorem jl_sub {k L κ F : Type} [Field k] [Field L] [Algebra k L] [Field κ] [IsAlgClosed κ] [Field F]
    [Algebra k κ] [Algebra κ F] [Algebra L F] (hF : B.IsFunField κ F)
    {w : ValuationSubring κ} {u : ValuationSubring F} {rd : u →+* L} {rp : B.HPlace κ F → B.HPlace k L}
    (hR : IsConstantReduction (k := k) (L := L) w u rd rp) {ϖ : κ} (hϖ : w.valuation ϖ < 1) {E₁ E₂ : B.HDiv κ F}
    (h₁ : IsLevelDivisorClass u rp ϖ E₁) (h₂ : IsLevelDivisorClass u rp ϖ E₂) : IsLevelDivisorClass u rp ϖ (E₁ - E₂) := by
  rw [sub_eq_add_neg]; exact jl_add hF hR hϖ h₁ (jl_neg hF hR hϖ h₂)

end FunctionFieldLFunctionRoots₂
end G
end PadicSections
