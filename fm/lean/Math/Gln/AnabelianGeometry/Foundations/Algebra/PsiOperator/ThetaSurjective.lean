import Gln.AnabelianGeometry.Foundations.Algebra.PsiOperator.FrobeniusIteratePolynomial

noncomputable section

namespace PadicSections
namespace G
namespace Hzk
namespace PsiIterateDenominator

open FrobeniusLevelData Polynomial NilpotenceDefinitions PsiThetaBasic ThetaIterateLinear FrobeniusIteratesInSpan ThetaStableTorsionSubmodule PsiOnPowers PsiIterateUnitTerm FrobeniusIterateAeval

variable {X : FrobeniusLevelData}

local notation "ψ" => PsiSemilinearData.psi X.Dt

theorem y_unit (hX : X.IsFrobeniusLevelData) : IsUnit X.Dt.y := by
  obtain ⟨-, -, -, -, -, -, -, h, -⟩ := hX; exact h

theorem q_two (hX : X.IsFrobeniusLevelData) : 2 ≤ X.q := by
  obtain ⟨f, hf, hq⟩ := PAdicIdealPowers.q_eq hX
  rw [hq]
  calc 2 ≤ X.p := (PAdicIdealPowers.prime hX).two_le
    _ = X.p ^ 1 := (pow_one _).symm
    _ ≤ X.p ^ f := Nat.pow_le_pow_right (PAdicIdealPowers.prime hX).pos hf

theorem n0_pos (hX : X.IsFrobeniusLevelData) {n0 : ℕ} {x0 : Fin X.t → ℕ} (hG : X.Good n0 x0) : 1 ≤ n0 := by
  by_contra h
  have h0 : n0 = 0 := by omega
  have hd := hG.2.1
  rw [h0, pow_zero, Nat.dvd_one] at hd
  have h1 : X.q ^ X.κ = 1 := Nat.eq_one_of_mul_eq_one_left hd
  rw [pow_eq_one_iff] at h1
  have := q_two hX; have := PAdicIdealPowers.one_le hX; omega

theorem psi_iterate_aeval_mul_pow_eq_coeff (hX : X.IsFrobeniusLevelData) {v : X.A} (hv : X.Dt.y * v = 1) (D : Polynomial X.Wk) (M d : ℕ)
    (hdn : d ≤ D.natDegree) (hd : d < X.q ^ M) (hn : D.natDegree < X.q ^ M + d) :
    ψ^[M] (aeval X.Dt.y D * v ^ d) = algebraMap X.Wk X.A (D.coeff d) := by
  rw [aeval_eq_sum_range, Finset.sum_mul, psi_iterate_sum]
  have h : ∀ i ∈ Finset.range (D.natDegree + 1),
      ψ^[M] (D.coeff i • X.Dt.y ^ i * v ^ d) = D.coeff i • (if i = d then (1 : X.A) else 0) := by
    intro i hi
    rw [Finset.mem_range] at hi
    rw [smul_mul_assoc, psi_iterate_smul hX, psi_iterate_pow_mul_inv_pow hX hv M d i hd (by omega)]
  rw [Finset.sum_congr rfl h]
  simp only [smul_ite, smul_zero]
  rw [Finset.sum_ite_eq' (Finset.range (D.natDegree + 1)) d, if_pos (by
    rw [Finset.mem_range]; omega), Algebra.smul_def, mul_one]

theorem exists_Th_D (hX : X.IsFrobeniusLevelData) (n0 : ℕ) (hn0 : 1 ≤ n0) (x0 : Fin X.t → ℕ) (D : Polynomial X.Wk)
    (hD : X.NzP D) (a : X.A) : ∃ (N : ℕ) (x : X.A), (X.ThetaOperator₂ n0 x0 0)^[N] (X.EvalAtCoordinate D * x) = a := by
  obtain ⟨d, hdu⟩ := hD
  have hd0 : D.coeff d ≠ 0 := hdu.ne_zero
  have hdn : d ≤ D.natDegree := le_natDegree_of_ne_zero hd0
  set N := D.natDegree + d + 1 with hN
  have hM : D.natDegree + d < X.q ^ (n0 * N) := by
    have h1 : n0 * N < X.q ^ (n0 * N) := Nat.lt_pow_self (by have := q_two hX; omega)
    have h2 : N ≤ n0 * N := Nat.le_mul_of_pos_left N hn0
    omega
  obtain ⟨G, hG, hGz⟩ := exists_isUnit_theta_iterate_eq_psi_iterate_mul n0 x0 N
  obtain ⟨Gi, hGi⟩ := hG.exists_right_inv
  obtain ⟨v, hv⟩ := (y_unit hX).exists_right_inv
  obtain ⟨ci, hci⟩ := hdu.exists_right_inv
  set s := X.Dt.si^[n0 * N] (algebraMap X.Wk X.A ci * a) with hs
  refine ⟨N, Gi * v ^ d * s, ?_⟩
  rw [hGz, Dy_eq_aeval]
  have e : G * (aeval X.Dt.y D * (Gi * v ^ d * s)) = s * (aeval X.Dt.y D * v ^ d) := by
    linear_combination (s * (aeval X.Dt.y D * v ^ d)) * hGi
  rw [e, hs, psi_iterate_frobenius_iterate_mul, psi_iterate_aeval_mul_pow_eq_coeff hX hv D _ d hdn (by omega) (by omega)]
  have h1 := congrArg (algebraMap X.Wk X.A) hci
  rw [map_mul, map_one] at h1
  linear_combination a * h1

end PsiIterateDenominator
end Hzk
end G
end PadicSections
