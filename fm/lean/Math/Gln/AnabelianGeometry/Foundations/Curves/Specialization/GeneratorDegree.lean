import Mathlib
import Gln.AnabelianGeometry.Foundations.FieldTheory.Ultraproduct.Defs

noncomputable section

namespace PadicSections
namespace G
namespace PlaneCurveGeneratorDegree

open Polynomial

variable {k0 L0 : Type} [Field k0] [Field L0] [Algebra k0 L0]

theorem aevalAeval_eq_iterated_eval (x y : L0) (p : k0[X][X]) :
    aevalAeval x y p = p.eval₂ (Polynomial.eval₂RingHom (algebraMap k0 L0) x) y := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => simp only [map_add, hp, hq, eval₂_add]
  | monomial n f =>
    rw [← C_mul_X_pow_eq_monomial, eval₂_mul, eval₂_X_pow, eval₂_C, map_mul, map_pow,
      aevalAeval_C, aevalAeval_Y]
    simp [aeval_def]

theorem swap_coeff (G : k0[X][X]) (a b : ℕ) :
    ((Bivariate.swap G).coeff a).coeff b = (G.coeff b).coeff a := by
  induction G using Polynomial.induction_on' with
  | add p q hp hq => simp [hp, hq]
  | monomial n f =>
    rw [Bivariate.swap_monomial, coeff_mul_C, coeff_map, coeff_C_mul_X_pow, coeff_monomial]
    split_ifs with h1 h2 h2 <;> subst_vars <;> simp_all

theorem fin_le (s r : L0) (P : k0[X][X]) (hs : Transcendental k0 s) (hP : P ≠ 0)
    (hr : P.eval₂ (Polynomial.eval₂RingHom (algebraMap k0 L0) s) r = 0)
    (htop : IntermediateField.adjoin k0 ({s, r} : Set L0) = ⊤) :
    IsIntegral (IntermediateField.adjoin k0 ({s} : Set L0)) r ∧
      UltralimitFunctionField.functionDegree₂ k0 L0 s = (minpoly (IntermediateField.adjoin k0 ({s} : Set L0)) r).natDegree ∧
      1 ≤ UltralimitFunctionField.functionDegree₂ k0 L0 s ∧ UltralimitFunctionField.functionDegree₂ k0 L0 s ≤ P.natDegree := by
  set A := IntermediateField.adjoin k0 ({s} : Set L0)
  let sA : A := ⟨s, IntermediateField.mem_adjoin_simple_self k0 s⟩
  let f : k0[X] →+* A := Polynomial.eval₂RingHom (algebraMap k0 A) sA
  have hcomp : (algebraMap A L0).comp f = Polynomial.eval₂RingHom (algebraMap k0 L0) s := by
    apply Polynomial.ringHom_ext
    · intro a
      simp [f]
    · simp [f, sA]
  have hf : Function.Injective f := by
    rw [injective_iff_map_eq_zero]
    intro p hp
    have h := congrArg (algebraMap A L0) hp
    rw [← RingHom.comp_apply, hcomp, map_zero, coe_eval₂RingHom, ← aeval_def] at h
    exact (transcendental_iff_injective.1 hs) (by rw [h, map_zero])
  set PA := P.map f
  have hPA : PA ≠ 0 := by
    intro h; apply hP
    exact Polynomial.map_injective f hf (by rw [Polynomial.map_zero]; exact h)
  have hdeg : PA.natDegree = P.natDegree := natDegree_map_eq_of_injective hf P
  have hroot : aeval r PA = 0 := by
    rw [aeval_def, eval₂_map, hcomp]; exact hr
  have hint : IsIntegral A r := IsAlgebraic.isIntegral (⟨PA, hPA, hroot⟩ : IsAlgebraic A r)
  have htopA : IntermediateField.adjoin A ({r} : Set L0) = ⊤ := by
    apply IntermediateField.restrictScalars_injective k0
    rw [IntermediateField.adjoin_adjoin_left, IntermediateField.restrictScalars_top,
      Set.singleton_union]
    exact htop
  have hfr : UltralimitFunctionField.functionDegree₂ k0 L0 s = (minpoly A r).natDegree := by
    unfold UltralimitFunctionField.functionDegree₂
    rw [← IntermediateField.finrank_top', ← htopA, IntermediateField.adjoin.finrank hint]
  refine ⟨hint, hfr, ?_, ?_⟩
  · rw [hfr]; exact minpoly.natDegree_pos hint
  · rw [hfr, ← hdeg]
    exact natDegree_le_natDegree (minpoly.degree_le_of_ne_zero A r hPA hroot)

end PlaneCurveGeneratorDegree
end G
end PadicSections
