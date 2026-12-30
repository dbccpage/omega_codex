import Mathlib

namespace PadicSections
namespace V

open Polynomial

theorem euler_trace_gen_pow_div_derivative_minpoly {K L : Type} [Field K] [Field L] [Algebra K L] [FiniteDimensional K L]
    [Algebra.IsSeparable K L] (pb : PowerBasis K L) (j : ℕ) (hj : j < pb.dim) :
    Algebra.trace K L (pb.gen ^ j / aeval pb.gen (derivative (minpoly K pb.gen))) =
      if j + 1 = pb.dim then 1 else 0 := by
  have hint : IsIntegral K pb.gen := pb.isIntegral_gen
  have hd : (minpolyDiv K pb.gen).natDegree = pb.dim - 1 := by
    rw [natDegree_minpolyDiv, pb.natDegree_minpoly]
  have hc : (minpolyDiv K pb.gen).coeff (pb.dim - 1) = 1 := by
    rw [← hd]; exact (minpolyDiv_monic hint).coeff_natDegree
  have h1 := Module.Basis.traceDual_powerBasis_eq pb ⟨pb.dim - 1, by omega⟩
  have h2 := Module.Basis.trace_traceDual_mul pb.basis ⟨pb.dim - 1, by omega⟩ ⟨j, hj⟩
  rw [h1, PowerBasis.coe_basis] at h2
  simp only [hc] at h2
  have e : pb.gen ^ j / aeval pb.gen (derivative (minpoly K pb.gen)) =
      1 / aeval pb.gen (derivative (minpoly K pb.gen)) * pb.gen ^ j := by
    rw [div_mul_eq_mul_div, one_mul]
  rw [e, h2]
  by_cases h : j + 1 = pb.dim
  · rw [if_pos h, if_pos]; ext; simp only; omega
  · rw [if_neg h, if_neg]; intro h'; apply h; have := congrArg Fin.val h'; simp only at this; omega

theorem exists_powerBasis_of_adjoin_eq_top {K L : Type} [Field K] [Field L] [Algebra K L] [FiniteDimensional K L]
    (θ : L) (h : IntermediateField.adjoin K {θ} = ⊤) :
    ∃ pb : PowerBasis K L, pb.gen = θ ∧ pb.dim = Module.finrank K L := by
  have hint : IsIntegral K θ := IsIntegral.of_finite K θ
  have ha : Algebra.adjoin K {θ} = ⊤ := by
    rw [← IntermediateField.adjoin_simple_toSubalgebra_of_isAlgebraic hint.isAlgebraic, h]; rfl
  exact ⟨PowerBasis.ofAdjoinEqTop hint ha, PowerBasis.ofAdjoinEqTop_gen _ _,
    (PowerBasis.ofAdjoinEqTop hint ha).finrank.symm⟩

theorem trace_sum_div_derivative_minpoly {K L : Type} [Field K] [Field L] [Algebra K L] [FiniteDimensional K L]
    [Algebra.IsSeparable K L] (θ : L) (h : IntermediateField.adjoin K {θ} = ⊤) (β : ℕ → K) :
    Algebra.trace K L ((∑ j ∈ Finset.range (Module.finrank K L), algebraMap K L (β j) * θ ^ j) /
      aeval θ (derivative (minpoly K θ))) = β (Module.finrank K L - 1) := by
  obtain ⟨pb, hg, hd⟩ := exists_powerBasis_of_adjoin_eq_top θ h
  subst hg
  rw [← hd, Finset.sum_div, map_sum]
  have hpos : 0 < pb.dim := pb.dim_pos
  have e : ∀ j ∈ Finset.range pb.dim, Algebra.trace K L (algebraMap K L (β j) * pb.gen ^ j /
      aeval pb.gen (derivative (minpoly K pb.gen))) = if j = pb.dim - 1 then β j else 0 := by
    intro j hj
    rw [Finset.mem_range] at hj
    rw [mul_div_assoc, ← Algebra.smul_def, map_smul, euler_trace_gen_pow_div_derivative_minpoly pb j hj, smul_eq_mul]
    by_cases h' : j = pb.dim - 1
    · rw [if_pos (by omega), if_pos h', mul_one]
    · rw [if_neg (by omega), if_neg h', mul_zero]
  rw [Finset.sum_congr rfl e, Finset.sum_ite_eq' (Finset.range pb.dim) (pb.dim - 1) β,
    if_pos (Finset.mem_range.2 (by omega))]

end V
end PadicSections
