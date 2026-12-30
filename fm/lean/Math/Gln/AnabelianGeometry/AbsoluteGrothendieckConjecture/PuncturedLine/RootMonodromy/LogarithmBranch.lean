import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.FundamentalGroupGenerators.Defs

namespace AbsoluteGrothendieck.PuncturedLineGroup.RootMonodromy
open Complex AbsoluteGrothendieck.CurveFundamentalGroupGenerators
noncomputable section

def rtL (t : ℝ) (z : ℂ) : ℂ := log (z * exp (-(t * I))) + t * I

theorem re_mul_exp_neg_mul_I (t : ℝ) (z : ℂ) : (z * exp (-(t * I))).re = z.re * Real.cos t + z.im * Real.sin t := by
  have e : -((t : ℂ) * I) = ((-t : ℝ) : ℂ) * I := by push_cast; ring
  rw [e, mul_re, exp_ofReal_mul_I_re, exp_ofReal_mul_I_im, Real.cos_neg, Real.sin_neg]
  ring

theorem exp_rotatedLog (t : ℝ) (z : ℂ) (h : 0 < z.re * Real.cos t + z.im * Real.sin t) : exp (rtL t z) = z := by
  rw [← re_mul_exp_neg_mul_I] at h
  have h0 : z * exp (-(t * I)) ≠ 0 := fun c => by rw [c] at h; simp at h
  rw [rtL, exp_add, exp_log h0, mul_assoc, ← exp_add, neg_add_cancel, exp_zero, mul_one]

theorem abs_im_rotatedLog_sub_lt (t : ℝ) (z : ℂ) (h : 0 < z.re * Real.cos t + z.im * Real.sin t) :
    |(rtL t z).im - t| < Real.pi / 2 := by
  rw [← re_mul_exp_neg_mul_I] at h
  have := abs_arg_lt_pi_div_two_iff.2 (Or.inl h)
  have e : (rtL t z).im - t = arg (z * exp (-(t * I))) := by
    rw [rtL, add_im, log_im]; simp
  rwa [e]

theorem rotatedLog_eq_of_add_pi_div_two (s t : ℝ) (z : ℂ) (hs : 0 < z.re * Real.cos s + z.im * Real.sin s)
    (ht : 0 < z.re * Real.cos t + z.im * Real.sin t) (hst : t = s + Real.pi / 2) : rtL s z = rtL t z := by
  obtain ⟨n, hn⟩ := exp_eq_exp_iff_exists_int.1 ((exp_rotatedLog s z hs).trans (exp_rotatedLog t z ht).symm)
  have h1 := abs_lt.1 (abs_im_rotatedLog_sub_lt s z hs)
  have h2 := abs_lt.1 (abs_im_rotatedLog_sub_lt t z ht)
  have h3 : (rtL s z).im = (rtL t z).im + n * (2 * Real.pi) := by
    rw [hn]; simp
  have hp := Real.pi_pos
  have a : (n : ℝ) < 1 := by
    by_contra c
    nlinarith [mul_le_mul_of_nonneg_right (not_lt.1 c) hp.le, h1.1, h1.2, h2.1, h2.2]
  have b : (-1 : ℝ) < n := by
    by_contra c
    nlinarith [mul_le_mul_of_nonneg_right (not_lt.1 c) hp.le, h1.1, h1.2, h2.1, h2.2]
  have a' : n < 1 := by exact_mod_cast a
  have b' : -1 < n := by exact_mod_cast b
  have : n = 0 := by omega
  rw [hn, this]; simp

theorem rotatedLog_two_pi (z : ℂ) : rtL (2 * Real.pi) z = rtL 0 z + 2 * Real.pi * I := by
  unfold rtL
  push_cast
  rw [exp_neg, exp_two_pi_mul_I]
  simp

theorem exists_const_mul_exp_rotatedLog {R : Type} [CommRing R] [Algebra ℂ R] (x r : R) (d κ : ℂ) (M : ℕ) (hM : M ≠ 0)
    (hr : r ^ M = κ • (x - algebraMap ℂ R d)) (t : ℝ) (B : Set ℂ) (hB : Convex ℝ B) (s : ℂ → (R →ₐ[ℂ] ℂ))
    (hs : Sec x B s) (ht : ∀ u ∈ B, 0 < (u - d).re * Real.cos t + (u - d).im * Real.sin t) :
    ∃ c : ℂ, ∀ u ∈ B, s u r = c * exp (rtL t (u - d) / M) := by
  rcases B.eq_empty_or_nonempty with rfl | ⟨u0, h0⟩
  · exact ⟨0, fun u hu => absurd hu (Set.notMem_empty u)⟩
  have hc : ContinuousOn (fun u : ℂ => s u r / exp (rtL t (u - d) / M)) B := by
    refine (hs.2 r).continuousOn.div ?_ fun u _ => exp_ne_zero _
    refine ContinuousOn.cexp (ContinuousOn.div_const (ContinuousOn.add ?_ continuousOn_const) _)
    refine ContinuousOn.clog (by fun_prop) fun u hu => Or.inl ?_
    rw [re_mul_exp_neg_mul_I]; exact ht u hu
  have hf : {w : ℂ | w ^ M = κ}.Finite := by
    refine ((Polynomial.nthRoots M κ).toFinset.finite_toSet).subset fun w hw => ?_
    simpa [Polynomial.mem_nthRoots (Nat.pos_of_ne_zero hM)] using hw
  have hm : Set.MapsTo (fun u : ℂ => s u r / exp (rtL t (u - d) / M)) B {w : ℂ | w ^ M = κ} := by
    intro u hu
    have hM' : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hM
    have e1 : exp (rtL t (u - d) / M) ^ M = u - d := by
      rw [← exp_nat_mul, mul_div_cancel₀ _ hM', exp_rotatedLog _ _ (ht u hu)]
    have e2 : u - d ≠ 0 := by rw [← e1]; exact pow_ne_zero _ (exp_ne_zero _)
    show (s u r / exp (rtL t (u - d) / M)) ^ M = κ
    rw [div_pow, e1, ← map_pow, hr, map_smul, map_sub, hs.1 u hu, AlgHom.commutes, smul_eq_mul]
    exact mul_div_cancel_right₀ _ e2
  refine ⟨s u0 r / exp (rtL t (u0 - d) / M), fun u hu => ?_⟩
  rw [← hB.isPreconnected.constant_of_mapsTo hf.isDiscrete hc hm hu h0]
  exact (div_mul_cancel₀ _ (exp_ne_zero _)).symm

end
end AbsoluteGrothendieck.PuncturedLineGroup.RootMonodromy
