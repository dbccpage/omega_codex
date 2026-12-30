import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.RiemannExistence.Basic
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.HolomorphicSplitting.ExponentialGroup.FiniteOrderLogarithm

namespace AbsoluteGrothendieck.RiemannExistenceFunctionRing.Lo
open NormedSpace Polynomial

theorem lo_log : Log_Cut := by
  intro E _ _ _ P e he hP
  have hζ := Complex.isPrimitiveRoot_exp e he.ne'
  set ζ : ℂ := Complex.exp (2 * Real.pi * Complex.I / e) with hζd
  have hv : Function.Injective fun i : Fin e => ζ ^ (i : ℕ) :=
    fun i j hij => Fin.ext (hζ.pow_inj i.2 j.2 hij)
  have hp : (∏ i : Fin e, (X - C (ζ ^ (i : ℕ))) : ℂ[X]) = X ^ e - C 1 := by
    rw [X_pow_sub_C_eq_prod hζ he (one_pow e),
      Fin.prod_univ_eq_prod_range (fun i : ℕ => (X - C (ζ ^ i) : ℂ[X])) e]
    simp only [mul_one]
  obtain ⟨φ, hφ⟩ := BanachHolomorphicSplitting.ExponentialGroup.exists_algHom_pi_of_aeval_prod_eq_zero (γ := P) hv (by rw [hp]; simp [hP])
  refine ⟨φ fun i : Fin e => ((((i : ℕ) : ℝ) / (e : ℝ) : ℝ) : ℂ), ?_, ?_⟩
  · rw [← map_smul, BanachHolomorphicSplitting.ExponentialGroup.exp_algHom_pi_apply, ← hφ]
    congr 1
    funext i
    rw [hζd, ← Complex.exp_nat_mul, Pi.smul_apply, smul_eq_mul]
    congr 1
    push_cast
    ring
  · let L : (Fin e → ℂ) →L[ℂ] E := LinearMap.toContinuousLinearMap φ.toLinearMap
    refine ⟨‖L‖, fun w => ?_⟩
    rw [← map_smul, BanachHolomorphicSplitting.ExponentialGroup.exp_algHom_pi_apply]
    refine (L.le_opNorm _).trans (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _))
    refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun i => ?_
    rw [Complex.norm_exp, Pi.smul_apply, smul_eq_mul, Complex.re_mul_ofReal]
    have h0 : (0 : ℝ) ≤ ((i : ℕ) : ℝ) / (e : ℝ) := by positivity
    have h1 : ((i : ℕ) : ℝ) / (e : ℝ) ≤ 1 :=
      div_le_one_of_le₀ (by exact_mod_cast i.2.le) (Nat.cast_nonneg _)
    have hp := Real.exp_pos w.re
    rcases le_total 0 w.re with hw | hw
    · have : Real.exp (w.re * (((i : ℕ) : ℝ) / (e : ℝ))) ≤ Real.exp w.re :=
        Real.exp_le_exp.2 (by nlinarith)
      linarith
    · have : Real.exp (w.re * (((i : ℕ) : ℝ) / (e : ℝ))) ≤ 1 :=
        Real.exp_le_one_iff.2 (by nlinarith)
      linarith

end AbsoluteGrothendieck.RiemannExistenceFunctionRing.Lo
