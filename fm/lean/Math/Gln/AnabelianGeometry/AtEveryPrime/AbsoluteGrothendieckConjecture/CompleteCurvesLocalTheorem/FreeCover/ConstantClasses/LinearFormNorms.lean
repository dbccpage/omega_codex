import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.CompleteCurvesLocalTheorem.FreeCover.ConstantClasses.LinearFormNorms
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.CompleteCurvesLocalTheorem.FreeCover.ConstantClasses.StatementNotation

section

namespace AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.Up.ConstantClassPlane.Bp
open AbsoluteGrothendieck.ClosedSurfaceClasses.Up.L0 AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.SenSplittingMarkedGroup

noncomputable section
variable {p : ℕ} [Fact p.Prime] {X : CtxAtEveryPrime p} {M : ModAtEveryPrime X} {z : PtAtEveryPrime M} (s : SrcAtEveryPrime z)

theorem norm_theta_eq_one₅_atEveryPrime (i : Fin (M.d + 1 + M.e)) : ‖s.G.θ i‖ = 1 := by
  have h := s.G.gauss (MvPolynomial.X i)
  rw [MvPolynomial.eval₂_X] at h
  rw [h]
  simp [mvPolynomialGaussNorm, MvPolynomial.support_X, MvPolynomial.coeff_X]

theorem norm_base_linear_form_eq_norm_sum_theta_atEveryPrime (v : padicRationalSpace p M.h) : ‖s.S.be (v ∘ Fin.cast s.O.hh)‖ =
    ‖∑ j, s.G.θ (Fin.castAdd M.e j) * s.G.io (s.c j v)‖ := by
  have h0 : s.G.θ (Fin.castAdd M.e 0) ≠ 0 := by
    intro h
    have := norm_theta_eq_one₅_atEveryPrime s (Fin.castAdd M.e 0)
    rw [h, norm_zero] at this
    exact zero_ne_one this
  have h1 : ∑ j, s.G.θ (Fin.castAdd M.e j) * s.G.io (s.c j v) =
      s.G.θ (Fin.castAdd M.e 0) * s.S.be (v ∘ Fin.cast s.O.hh) := by
    rw [W4Base.be, ← (Equiv.sum_comp (finCongr (congrArg (· + 1) s.O.hd).symm) _), Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [finCongr_apply]
    have hc := s.O.c_eq j v
    have ht := s.ta_eq j
    rw [s.io_eq] at hc
    rw [hc, ht]
    field_simp
  rw [h1, norm_mul, norm_theta_eq_one₅_atEveryPrime, one_mul]

theorem gauss_norm_vector_eq_mul_norm_linear_form_atEveryPrime (a : padicRationalSpace p s.S.h) : s.S.gnorm a = ‖s.S.vr‖ * ‖s.S.be a‖ := by
  refine le_antisymm (ciSup_le (f := fun i => s.S.rad i * ‖s.S.lin a i‖) fun i => ?_)
    (le_ciSup (f := fun i => s.S.rad i * ‖s.S.lin a i‖) (Set.finite_range _).bddAbove 0)
  refine Fin.cases ?_ (fun l => ?_) i
  · exact le_rfl
  · exact s.hD a l

theorem norm_gamma_le_mul_norm_beta₂_atEveryPrime (a : M.B) : ‖s.γ a‖ ≤ ‖s.S.vr‖ * ‖s.β a‖ := by
  refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (by positivity) fun l _ => ?_
  have h1 := s.hD (toV p a ∘ Fin.cast s.O.hh) (Fin.cast s.O.he.symm l)
  rw [s.O.up_eq, norm_base_linear_form_eq_norm_sum_theta_atEveryPrime, s.io_eq] at h1
  rw [norm_mul, norm_mul, norm_theta_eq_one₅_atEveryPrime, one_mul]
  exact h1

theorem pow_mul_norm_beta_ne_expConvergenceRadius_atEveryPrime (n : ℕ) (a : M.B) : (p : ℝ) ^ n * ‖s.S.vr‖ * ‖s.β a‖ ≠ expConvergenceRadius p := by
  have h1 := s.hN.ne_expConvergenceRadius (((((p ^ n : ℕ) : ℚ_[p]))⁻¹ • toV p a) ∘ Fin.cast s.O.hh)
  rw [gauss_norm_vector_eq_mul_norm_linear_form_atEveryPrime, norm_base_linear_form_eq_norm_sum_theta_atEveryPrime] at h1
  have h2 : ∑ j, s.G.θ (Fin.castAdd M.e j) * s.G.io (s.c j ((((p ^ n : ℕ) : ℚ_[p]))⁻¹ • toV p a)) =
      (((p ^ n : ℕ) : s.G.CC))⁻¹ * s.β a := by
    rw [SrcAtEveryPrime.β, beta, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [map_inv_natCast_smul (s.c j) ℚ_[p] ℂ_[p], smul_eq_mul, map_mul, map_inv₀, map_natCast]
    ring
  rw [h2, norm_mul, norm_inv, Nat.cast_pow, norm_pow, s.G.norm_p, inv_pow, inv_inv] at h1
  intro h
  exact h1 (by rw [← h]; ring)

theorem eq_zero_of_base_beta_eq_zero₂_atEveryPrime (a : M.B) (ha : s.β a = 0) : a = 0 := by
  by_contra hne
  refine s.hN.pos (toV p a ∘ Fin.cast s.O.hh) (fun h => hne ?_) ?_
  · funext i
    exact Subtype.ext (congrFun h (Fin.cast s.O.hh.symm i))
  · rw [gauss_norm_vector_eq_mul_norm_linear_form_atEveryPrime, norm_base_linear_form_eq_norm_sum_theta_atEveryPrime]
    have h : ∑ j, s.G.θ (Fin.castAdd M.e j) * s.G.io (s.c j (toV p a)) = 0 := ha
    rw [h, norm_zero, mul_zero]

end

end AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.Up.ConstantClassPlane.Bp

end
