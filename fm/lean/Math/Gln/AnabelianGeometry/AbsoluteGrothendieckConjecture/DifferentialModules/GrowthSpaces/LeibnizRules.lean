import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.DifferentialModules.Statement

namespace AbsoluteGrothendieck.DifferentialModuleFamily
open Polynomial
noncomputable section

variable {CC : Type} [NontriviallyNormedField CC] {μ0 : ℝ} {r : ℕ}

namespace Point
variable (y : Point CC μ0 r)

theorem nabla_eq_derivation_add_mulVec (w : Fin r → y.Ψ) : y.na w = (fun i => y.D (w i)) + y.A.mulVec w := rfl

theorem gr_sh_apply (x : CC) (w : Fin r → y.Ψ) : y.sh x w = y.na w - x • w := by
  simp [sh]

theorem gr_sh_zero : y.sh 0 = y.na := by
  simp [sh]

theorem point_derivation_bound_nonneg (y : Point CC μ0 r) : 0 ≤ μ0 := by
  have h := y.D_le 1
  simpa using h

theorem gr_D_iter_le (f : y.Ψ) (k : ℕ) : ‖(⇑y.D)^[k] f‖ ≤ μ0 ^ k * ‖f‖ := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply', pow_succ]
    calc ‖y.D ((⇑y.D)^[k] f)‖ ≤ μ0 * ‖(⇑y.D)^[k] f‖ := y.D_le _
      _ ≤ μ0 * (μ0 ^ k * ‖f‖) := mul_le_mul_of_nonneg_left ih y.point_derivation_bound_nonneg
      _ = μ0 ^ k * μ0 * ‖f‖ := by ring

theorem point_nabla_smul_leibniz (f : y.Ψ) (w : Fin r → y.Ψ) : y.na (f • w) = y.D f • w + f • y.na w := by
  funext i
  simp only [nabla_eq_derivation_add_mulVec, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Matrix.mulVec_smul,
    Derivation.leibniz]
  ring

theorem gr_sh_smul (x : CC) (f : y.Ψ) (w : Fin r → y.Ψ) :
    y.sh x (f • w) = y.D f • w + f • y.sh x w := by
  rw [gr_sh_apply, gr_sh_apply, point_nabla_smul_leibniz, smul_sub, smul_comm f x w]
  abel

theorem gr_sh_pow_smul (x : CC) (k : ℕ) (f : y.Ψ) (w : Fin r → y.Ψ) :
    (y.sh x ^ k) (f • w) = ∑ ij ∈ Finset.HasAntidiagonal.antidiagonal k,
      k.choose ij.1 • ((⇑y.D)^[ij.1] f • (y.sh x ^ ij.2) w) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ', Module.End.mul_apply, ih, map_sum]
    simp_rw [map_nsmul, gr_sh_smul, smul_add]
    rw [Finset.sum_add_distrib,
      Finset.sum_antidiagonal_choose_succ_nsmul (fun i j => (⇑y.D)^[i] f • (y.sh x ^ j) w)]
    rw [add_comm]
    congr 1
    · refine Finset.sum_congr rfl fun ij _ => ?_
      rw [pow_succ', Module.End.mul_apply]
    · refine Finset.sum_congr rfl fun ij hij => ?_
      rw [Finset.HasAntidiagonal.mem_antidiagonal] at hij
      rw [Nat.choose_symm_of_eq_add hij.symm, Function.iterate_succ_apply']

end Point
end
end AbsoluteGrothendieck.DifferentialModuleFamily
