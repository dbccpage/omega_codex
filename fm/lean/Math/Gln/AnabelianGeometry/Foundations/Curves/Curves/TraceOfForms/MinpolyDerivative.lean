import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.Curves.TraceOfForms.EulerFormula

namespace PadicSections
namespace V

open Polynomial

variable {k F : Type} [Field k] [Field F] [Algebra k F]

theorem minpoly_eq_X_pow_sub_sum_of_pow_eq (K : IntermediateField k F) [FiniteDimensional K F] (θ : F)
    (hadj : IntermediateField.adjoin K {θ} = ⊤) (α : ℕ → K)
    (hα : θ ^ Module.finrank K F =
      ∑ j ∈ Finset.range (Module.finrank K F), (α j : F) * θ ^ j) :
    minpoly K θ = X ^ Module.finrank K F -
      ∑ j ∈ Finset.range (Module.finrank K F), C (α j) * X ^ j := by
  set n := Module.finrank K F
  obtain ⟨pb, hg, hd⟩ := exists_powerBasis_of_adjoin_eq_top θ hadj
  have hlt : (∑ j ∈ Finset.range n, C (α j) * X ^ j).degree < (n : WithBot ℕ) := by
    refine lt_of_le_of_lt (degree_sum_le _ _) ?_
    refine (Finset.sup_lt_iff (WithBot.bot_lt_coe n)).2 fun j hj => ?_
    exact lt_of_le_of_lt (degree_C_mul_X_pow_le j _) (WithBot.coe_lt_coe.2 (Finset.mem_range.1 hj))
  have hlt' : (∑ j ∈ Finset.range n, C (α j) * X ^ j).degree < (X ^ n : K[X]).degree := by
    rwa [degree_X_pow]
  have hmon : (X ^ n - ∑ j ∈ Finset.range n, C (α j) * X ^ j : K[X]).Monic :=
    (monic_X_pow n).sub_of_left hlt'
  have hdeg : (X ^ n - ∑ j ∈ Finset.range n, C (α j) * X ^ j : K[X]).degree = (n : WithBot ℕ) := by
    rw [degree_sub_eq_left_of_degree_lt hlt', degree_X_pow]
  have hroot : aeval θ (X ^ n - ∑ j ∈ Finset.range n, C (α j) * X ^ j : K[X]) = 0 := by
    simp only [map_sub, map_sum, map_mul, map_pow, aeval_X, aeval_C,
      IntermediateField.algebraMap_apply]
    rw [← hα, sub_self]
  refine (minpoly.unique K θ hmon hroot fun q hq hq0 => ?_).symm
  rw [hdeg]
  have h1 := minpoly.min K θ hq hq0
  have h2 : (minpoly K θ).natDegree = n := by rw [← hg, pb.natDegree_minpoly]; exact hd
  rw [degree_eq_natDegree (minpoly.ne_zero pb.isIntegral_gen |> fun h => by rwa [hg] at h), h2] at h1
  exact h1

theorem aeval_derivative_mul_derivation_eq_sum (K : IntermediateField k F) (θ : F) (n : ℕ) (α : ℕ → K)
    (hα : θ ^ n = ∑ j ∈ Finset.range n, (α j : F) * θ ^ j) (δ : Derivation k F F) :
    aeval θ (derivative (X ^ n - ∑ j ∈ Finset.range n, C (α j) * X ^ j : K[X])) * δ θ =
      ∑ j ∈ Finset.range n, θ ^ j * δ (α j : F) := by
  have e := congrArg δ hα
  simp only [map_sum, Derivation.leibniz, Derivation.leibniz_pow, smul_eq_mul, nsmul_eq_mul,
    Finset.sum_add_distrib] at e
  simp only [derivative_X_pow, derivative_C_mul_X_pow, map_sub,
    map_sum, map_mul, map_pow, aeval_C, aeval_X, map_natCast, IntermediateField.algebraMap_apply,
    sub_mul, Finset.sum_mul]
  have hs : ∑ i ∈ Finset.range n, (α i : F) * (i : F) * θ ^ (i - 1) * δ θ =
      ∑ x ∈ Finset.range n, (α x : F) * ((x : F) * (θ ^ (x - 1) * δ θ)) :=
    Finset.sum_congr rfl fun _ _ => by ring
  rw [hs, mul_assoc, e]; ring

end V
end PadicSections
