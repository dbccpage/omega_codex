import Mathlib
import Gln.AnabelianGeometry.Foundations.FieldTheory.Ultraproduct.Defs
import Gln.AnabelianGeometry.Foundations.FinitenessOfRationalPoints.MainTheorem.FunctionFieldStatement
import Gln.AnabelianGeometry.Foundations.Curves.Specialization.GeneratorDegree

noncomputable section

namespace PadicSections
namespace G
namespace PlaneCurveSecondGenerator

open Polynomial PlaneCurveGeneratorDegree

variable {k0 L0 : Type} [Field k0] [Field L0] [Algebra k0 L0]

theorem swap_natDegree_le (G : k0[X][X]) (e : ℕ) (hcoef : ∀ b, (G.coeff b).natDegree ≤ e) :
    (Bivariate.swap G).natDegree ≤ e := by
  rw [natDegree_le_iff_coeff_eq_zero]
  intro a ha
  ext b
  rw [swap_coeff, coeff_zero]
  exact coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt (hcoef b) (by exact_mod_cast ha))

theorem fdeg_second_generator_le (hk : IsAlgClosed k0) (t y : L0) (G : k0[X][X]) (e : ℕ) (hG : G ≠ 0)
    (hcoef : ∀ b, (G.coeff b).natDegree ≤ e) (ht : Transcendental k0 t)
    (hr : G.eval₂ (Polynomial.eval₂RingHom (algebraMap k0 L0) t) y = 0)
    (htop : IntermediateField.adjoin k0 ({t, y} : Set L0) = ⊤) : UltralimitFunctionField.functionDegree₂ k0 L0 y ≤ e := by
  by_cases hy : Transcendental k0 y
  · have hr' : (Bivariate.swap G).eval₂ (Polynomial.eval₂RingHom (algebraMap k0 L0) y) t = 0 := by
      rw [← aevalAeval_eq_iterated_eval, Bivariate.aevalAeval_swap, aevalAeval_eq_iterated_eval]; exact hr
    have hG' : Bivariate.swap G ≠ 0 := by
      intro h; apply hG
      have := congrArg Bivariate.swap h
      rwa [Bivariate.swap_swap_apply, map_zero] at this
    have htop' : IntermediateField.adjoin k0 ({y, t} : Set L0) = ⊤ := by
      rw [Set.pair_comm]; exact htop
    exact (fin_le y t _ hy hG' hr' htop').2.2.2.trans (swap_natDegree_le G e hcoef)
  · have halg : IsAlgebraic k0 y := not_not.1 hy
    have h1 : (minpoly k0 y).degree = 1 :=
      IsAlgClosed.degree_eq_one_of_irreducible k0 (minpoly.irreducible halg.isIntegral)
    have hbot : IntermediateField.adjoin k0 ({y} : Set L0) = ⊥ :=
      IntermediateField.adjoin_simple_eq_bot_iff.2
        (IntermediateField.mem_bot.2 (minpoly.mem_range_of_degree_eq_one k0 y h1))
    have hnf : ¬ Module.Finite k0 L0 := by
      intro hfin
      exact ht ((Algebra.IsAlgebraic.of_finite k0 L0).isAlgebraic t)
    unfold UltralimitFunctionField.functionDegree₂
    rw [hbot, IntermediateField.finrank_bot', Module.finrank_of_not_finite hnf]
    exact Nat.zero_le _

theorem funField (hk : IsAlgClosed k0) (t y : L0) (G : k0[X][X]) (hG : G ≠ 0)
    (ht : Transcendental k0 t)
    (hr : G.eval₂ (Polynomial.eval₂RingHom (algebraMap k0 L0) t) y = 0)
    (htop : IntermediateField.adjoin k0 ({t, y} : Set L0) = ⊤) : B.IsFunField k0 L0 := by
  classical
  refine ⟨⟨{t, y}, by rw [Finset.coe_insert, Finset.coe_singleton]; exact htop⟩, ⟨t, ht, ?_⟩, ?_⟩
  · have h := (fin_le t y G ht hG hr htop).2.2.1
    unfold UltralimitFunctionField.functionDegree₂ at h
    have : Module.Finite (IntermediateField.adjoin k0 ({t} : Set L0)) L0 :=
      Module.finite_of_finrank_pos h
    exact Algebra.IsAlgebraic.of_finite _ _
  · intro a ha
    exact minpoly.mem_range_of_degree_eq_one k0 a
      (IsAlgClosed.degree_eq_one_of_irreducible k0 (minpoly.irreducible ha.isIntegral))

end PlaneCurveSecondGenerator
end G
end PadicSections
