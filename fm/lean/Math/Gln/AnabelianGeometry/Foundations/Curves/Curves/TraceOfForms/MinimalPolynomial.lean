import Mathlib

namespace PadicSections
namespace V

open Polynomial

section
variable {K F : Type} [Field K] [Field F] [Algebra K F]

theorem minpoly_eq_X_pow_sub_sum_of_adjoin [FiniteDimensional K F] {θ : F}
    (hθ : IntermediateField.adjoin K {θ} = ⊤) (a : ℕ → K)
    (hrel : θ ^ Module.finrank K F =
      ∑ j ∈ Finset.range (Module.finrank K F), algebraMap K F (a j) * θ ^ j) :
    minpoly K θ = X ^ Module.finrank K F -
      ∑ j ∈ Finset.range (Module.finrank K F), C (a j) * X ^ j := by
  set n := Module.finrank K F
  have hint : IsIntegral K θ := Algebra.IsIntegral.isIntegral θ
  have hn : (minpoly K θ).natDegree = n := by
    rw [← IntermediateField.adjoin.finrank hint, hθ, IntermediateField.finrank_top']
  have hsum : (∑ j ∈ Finset.range n, C (a j) * X ^ j).degree < (n : WithBot ℕ) := by
    refine lt_of_le_of_lt (degree_sum_le _ _) ?_
    refine (Finset.sup_lt_iff (WithBot.bot_lt_coe n)).2 fun j hj => ?_
    refine lt_of_le_of_lt (degree_C_mul_X_pow_le _ _) ?_
    exact WithBot.coe_lt_coe.2 (Finset.mem_range.1 hj)
  have hmon : (X ^ n - ∑ j ∈ Finset.range n, C (a j) * X ^ j).Monic :=
    monic_X_pow_sub hsum
  have hdeg : (X ^ n - ∑ j ∈ Finset.range n, C (a j) * X ^ j).natDegree = n := by
    refine natDegree_eq_of_degree_eq_some ?_
    rw [degree_sub_eq_left_of_degree_lt (by rwa [degree_X_pow]), degree_X_pow]
  have hroot : aeval θ (X ^ n - ∑ j ∈ Finset.range n, C (a j) * X ^ j) = 0 := by
    simp only [map_sub, map_pow, aeval_X, map_sum, map_mul, aeval_C]
    rw [hrel, sub_self]
  exact (eq_of_monic_of_dvd_of_natDegree_le (minpoly.monic hint) hmon
    (minpoly.dvd K θ hroot) (by rw [hdeg, hn])).symm

theorem aeval_derivative_X_pow_sub_sum (a : ℕ → K) (n : ℕ) (θ : F) :
    aeval θ (derivative (X ^ n - ∑ j ∈ Finset.range n, C (a j) * X ^ j)) =
      (n : F) * θ ^ (n - 1) - ∑ j ∈ Finset.range n, algebraMap K F (a j) * ((j : F) * θ ^ (j - 1)) := by
  simp only [derivative_X_pow, derivative_C_mul_X_pow, map_sub,
    map_sum, map_mul, map_natCast, map_pow, aeval_X, aeval_C]
  congr 1
  refine Finset.sum_congr rfl fun j _ => ?_
  ring

end

theorem derivation_of_power_relation {k F : Type} [CommRing k] [CommRing F] [Algebra k F]
    (D : Derivation k F F) (n : ℕ) (θ : F) (a : ℕ → F)
    (hrel : θ ^ n = ∑ j ∈ Finset.range n, a j * θ ^ j) :
    ((n : F) * θ ^ (n - 1) - ∑ j ∈ Finset.range n, a j * ((j : F) * θ ^ (j - 1))) * D θ =
      ∑ j ∈ Finset.range n, D (a j) * θ ^ j := by
  have h := congrArg D hrel
  simp only [map_sum, Derivation.leibniz, Derivation.leibniz_pow, smul_eq_mul, nsmul_eq_mul] at h
  rw [sub_mul, Finset.sum_mul, mul_assoc, h, Finset.sum_add_distrib]
  have e1 : ∑ j ∈ Finset.range n, a j * ((j : F) * (θ ^ (j - 1) * D θ)) =
      ∑ j ∈ Finset.range n, a j * ((j : F) * θ ^ (j - 1)) * D θ :=
    Finset.sum_congr rfl fun j _ => by ring
  have e2 : ∑ j ∈ Finset.range n, θ ^ j * D (a j) = ∑ j ∈ Finset.range n, D (a j) * θ ^ j :=
    Finset.sum_congr rfl fun j _ => by ring
  rw [e1, e2]; ring

end V
end PadicSections
