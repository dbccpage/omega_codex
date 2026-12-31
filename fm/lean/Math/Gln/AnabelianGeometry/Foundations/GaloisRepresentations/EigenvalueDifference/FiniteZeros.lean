import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.PointSplitting.FiniteValuationRings
import Gln.AnabelianGeometry.Foundations.Valuations.PlacesAbove.Statement

noncomputable section

namespace PadicSections
namespace G
namespace PolynomialEvaluationMembership

open Polynomial

theorem const_mem {ka F : Type} [Field ka] [Finite ka] [Field F] [Algebra ka F]
    (v : ValuationSubring F) (c : ka) : algebraMap ka F c ∈ v := by
  have := Fintype.ofFinite ka
  have hq : 2 ≤ Fintype.card ka := by
    have := Fintype.one_lt_card (α := ka); omega
  refine KummerReductionSourceData.mem_of_pow_eq_self_of_two_le v _ (Fintype.card ka) hq ?_
  rw [← map_pow, FiniteField.pow_card]

theorem aeval_mem {ka F : Type} [Field ka] [Finite ka] [Field F] [Algebra ka F]
    (v : ValuationSubring F) (u : F) (hu : u ∈ v) (P : ka[X]) : aeval u P ∈ v := by
  induction P using Polynomial.induction_on with
  | C c => rw [aeval_C]; exact const_mem v c
  | add p q hp hq => rw [map_add]; exact v.add_mem _ _ hp hq
  | monomial n c _ =>
    rw [map_mul, map_pow, aeval_C, aeval_X]
    exact v.mul_mem _ _ (const_mem v c) (v.pow_mem hu _)

theorem fin_zero {ka F : Type} [Field ka] [Finite ka] [Field F] [Algebra ka F]
    (u : F) (hu : Transcendental ka u)
    (hfr : ∀ y : F, ∃ r s : ka[X], y = aeval u r / aeval u s) (P : ka[X]) (hP : P ≠ 0) :
    {v : ValuationSubring F | u ∈ v ∧ v.valuation (aeval u P) < 1}.Finite := by
  let f : ka[X] →+* F := (aeval u : ka[X] →ₐ[ka] F).toRingHom
  have hf : Function.Injective f := (transcendental_iff_injective).1 hu
  have hfrac : ∀ x : F, ∃ b c : ka[X], c ≠ 0 ∧ x = f b / f c := by
    intro x
    obtain ⟨r, s, hrs⟩ := hfr x
    by_cases hs : s = 0
    · refine ⟨0, 1, one_ne_zero, ?_⟩
      rw [hrs, hs]; simp
    · exact ⟨r, s, hs, hrs⟩
  refine (Hzk.finite_valuationSubring_valuation_lt_one f hf hfrac P hP).subset ?_
  rintro v ⟨hu, hv⟩
  exact ⟨fun o => aeval_mem v u hu o, hv⟩

end PolynomialEvaluationMembership
end G
end PadicSections
