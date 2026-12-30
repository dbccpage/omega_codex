import Mathlib
import Gln.AnabelianGeometry.Foundations.Ordinarity.CharacterValues.Reciprocity

universe u

namespace PadicSections
namespace O
open PadicSections.B PadicSections.V PadicSections.Z

variable {k F : Type u} [Field k] [Field F] [Algebra k F]

theorem exists_ne_zero_eq_algebraMap_of_isDivOf_zero {q : ℕ} [IsAlgClosed k] [CharP k q] (hq : q.Prime)
    (hEx : ExistsPrincipalDivisor.{u} q) (hD1 : PlacesHaveDegreeOne.{u}) (hDP : PrincipalDivisorDegreeZero₄.{u}) (hF : IsFunField k F)
    (hU : ∀ V : HPlace k F, ∃ t : F, IsUnif V t) (V0 : HPlace k F) {u : F} (hu : IsDivOf k F u 0) :
    ∃ c : k, c ≠ 0 ∧ u = algebraMap k F c := by
  have hv : ∀ V : HPlace k F, V.1.valuation u = 1 := fun V =>
    valuation_eq_one_of_isDivOf_eq_zero (hU V) hu (Finsupp.zero_apply)
  refine ⟨PlaceValue₂ V0 u, placeValue_ne_zero_of_valuation_eq_one hF V0 (hv V0), ?_⟩
  by_contra hne
  have hne' : u - algebraMap k F (PlaceValue₂ V0 u) ≠ 0 := sub_ne_zero.2 hne
  obtain ⟨D, hD⟩ := hEx k F hq hF _ hne'
  have hwle : ∀ V : HPlace k F, V.1.valuation (u - algebraMap k F (PlaceValue₂ V0 u)) ≤ 1 := fun V =>
    (V.1.valuation_le_one_iff _).2
      (V.1.sub_mem ((V.1.valuation_le_one_iff _).1 (hv V).le) (V.2.1 _))
  have hinv := isDivOf_inv_neg₁₀ hD
  have hprod : ∀ V : HPlace k F, V.1.valuation (u - algebraMap k F (PlaceValue₂ V0 u)) *
      V.1.valuation (u - algebraMap k F (PlaceValue₂ V0 u))⁻¹ = 1 := fun V => by
    rw [← map_mul, mul_inv_cancel₀ hne', map_one]
  have hnn : ∀ V : HPlace k F, 0 ≤ D V := fun V => by
    by_contra hlt
    have h1 := valuation_lt_one_of_isDivOf_pos (hU V) hinv (by rw [Finsupp.neg_apply]; omega)
    exact absurd (hprod V) (ne_of_lt (lt_of_le_of_lt (mul_le_of_le_one_left' (hwle V)) h1))
  have hpos : 0 < D V0 := by
    by_contra hle
    have h1 := valuation_le_one_of_isDivOf_nonneg (hU V0) hinv (by rw [Finsupp.neg_apply]; omega)
    have h2 := valuation_sub_placeValue_lt_one₃ hF V0 ((V0.1.valuation_le_one_iff _).1 (hv V0).le)
    exact absurd (hprod V0) (ne_of_lt (lt_of_le_of_lt (mul_le_of_le_one_right' h1) h2))
  have hdeg := hDP k F hF D ⟨_, hne', hD⟩
  rw [← divisor_sum_coeff_eq_deg hD1 hF] at hdeg
  have hV0 : V0 ∈ D.support := Finsupp.mem_support_iff.2 (ne_of_gt hpos)
  have h3 := Finset.single_le_sum (f := fun V => D V) (fun V _ => hnn V) hV0
  have hdeg' : ∑ x ∈ D.support, D x = 0 := hdeg
  omega

end O
end PadicSections
