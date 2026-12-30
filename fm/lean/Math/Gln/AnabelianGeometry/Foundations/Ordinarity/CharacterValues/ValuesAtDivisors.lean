import Mathlib
import Gln.AnabelianGeometry.Foundations.Ordinarity.CharacterValues.DivisorsOfFunctions

universe u

namespace PadicSections
namespace O
open PadicSections.B PadicSections.V

variable {k F : Type u} [Field k] [Field F] [Algebra k F]

theorem divisorValue_mul [IsAlgClosed k] (hF : IsFunField k F) {f g : F} {E : HDiv k F}
    (hf : ∀ V, E V ≠ 0 → f ∈ V.1) (hg : ∀ V, E V ≠ 0 → g ∈ V.1) :
    DivisorValue (f * g) E = DivisorValue f E * DivisorValue g E := by
  unfold DivisorValue
  rw [← Finsupp.prod_mul]
  refine Finsupp.prod_congr fun V hV => ?_
  rw [Finsupp.mem_support_iff] at hV
  rw [placeValue_mul₄ hF V (hf V hV) (hg V hV), mul_zpow]

theorem divisorValue_inv [IsAlgClosed k] (hF : IsFunField k F) {f : F} {E : HDiv k F}
    (hf : ∀ V, E V ≠ 0 → V.1.valuation f = 1) : DivisorValue f⁻¹ E = (DivisorValue f E)⁻¹ := by
  unfold DivisorValue Finsupp.prod
  rw [← Finset.prod_inv_distrib]
  refine Finset.prod_congr rfl fun V hV => ?_
  rw [Finsupp.mem_support_iff] at hV
  dsimp only
  rw [placeValue_inv₂ hF V (hf V hV), inv_zpow]

theorem divisorValue_div [IsAlgClosed k] (hF : IsFunField k F) {f g : F} {E : HDiv k F}
    (hf : ∀ V, E V ≠ 0 → f ∈ V.1) (hg : ∀ V, E V ≠ 0 → V.1.valuation g = 1) :
    DivisorValue (f / g) E = DivisorValue f E / DivisorValue g E := by
  rw [div_eq_mul_inv, divisorValue_mul hF hf (fun V hV => inv_mem_place_of_valuation_eq_one (hg V hV)),
    divisorValue_inv hF hg, div_eq_mul_inv]

theorem divisorValue_pow [IsAlgClosed k] (hF : IsFunField k F) {f : F} {E : HDiv k F}
    (hf : ∀ V, E V ≠ 0 → f ∈ V.1) (n : ℕ) : DivisorValue (f ^ n) E = DivisorValue f E ^ n := by
  induction n with
  | zero =>
    unfold DivisorValue; simp only [pow_zero]
    exact Finset.prod_eq_one fun V _ => by dsimp only; rw [placeValue_one_eq_one₂, one_zpow]
  | succ n ih =>
    rw [pow_succ, divisorValue_mul hF (fun V hV => V.1.pow_mem (hf V hV) n) hf, ih, pow_succ]

theorem divisorValue_add [IsAlgClosed k] (hF : IsFunField k F) {f : F} {E₁ E₂ : HDiv k F}
    (h₁ : ∀ V, E₁ V ≠ 0 → V.1.valuation f = 1) (h₂ : ∀ V, E₂ V ≠ 0 → V.1.valuation f = 1) :
    DivisorValue f (E₁ + E₂) = DivisorValue f E₁ * DivisorValue f E₂ := by
  classical
  unfold DivisorValue
  refine Finsupp.prod_add_index (fun V _ => zpow_zero _) fun V hV n₁ n₂ => ?_
  rcases Finset.mem_union.1 hV with hV | hV <;> rw [Finsupp.mem_support_iff] at hV
  · exact zpow_add₀ (placeValue_ne_zero_of_valuation_eq_one hF V (h₁ V hV)) _ _
  · exact zpow_add₀ (placeValue_ne_zero_of_valuation_eq_one hF V (h₂ V hV)) _ _

theorem divisorValue_neg {f : F} {E : HDiv k F} : DivisorValue f (-E) = (DivisorValue f E)⁻¹ := by
  unfold DivisorValue Finsupp.prod
  rw [Finsupp.support_neg, ← Finset.prod_inv_distrib]
  refine Finset.prod_congr rfl fun V _ => ?_
  dsimp only
  rw [Finsupp.neg_apply, zpow_neg]

end O
end PadicSections
