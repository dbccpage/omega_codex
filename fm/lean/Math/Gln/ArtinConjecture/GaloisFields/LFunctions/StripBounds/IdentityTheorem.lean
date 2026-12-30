import Gln.ArtinConjecture.GaloisFields.LFunctions.LocalConstants.InverseLFactorPolynomial
import Mathlib.Analysis.Complex.CauchyIntegral
set_option autoImplicit false
noncomputable section
namespace ArtinGaloisProofs.StripExponentialBound

theorem cpow_neg_le (q : ℕ) (a : ℝ) (s : ℂ) (h : a ≤ s.re) :
    ‖(q : ℂ) ^ (-s)‖ ≤ max 1 ((q : ℝ) ^ (-a)) := by
  rcases Nat.eq_zero_or_pos q with hq | hq
  · subst hq
    by_cases hs : s = 0
    · subst hs; simp
    · have : -s ≠ 0 := neg_ne_zero.2 hs
      rw [Nat.cast_zero, Complex.zero_cpow this, norm_zero]; exact le_max_of_le_left zero_le_one
  · have hq' : (0 : ℝ) < q := by exact_mod_cast hq
    have e : ‖(q : ℂ) ^ (-s)‖ = (q : ℝ) ^ (-s.re) := by
      rw [show ((q : ℂ)) = ((q : ℝ) : ℂ) by simp, Complex.norm_cpow_eq_rpow_re_of_pos hq']; simp
    rw [e]
    refine le_max_of_le_right (Real.rpow_le_rpow_of_exponent_le ?_ (by linarith))
    exact_mod_cast hq
  

theorem poly_bd (P : Polynomial ℂ) (R : ℝ) : ∃ C : ℝ, ∀ z : ℂ, ‖z‖ ≤ R → ‖P.eval z‖ ≤ C := by
  obtain ⟨C, hC⟩ := (isCompact_closedBall (0 : ℂ) R).exists_bound_of_continuousOn
    (P.continuous.continuousOn)
  exact ⟨C, fun z hz => hC z (by simpa using hz)⟩

theorem norm_invLocalFactor_bdd_halfPlane {x : LocalCorrespondence.LF} {n : ℕ} (V : LocalCorrespondence.WD x n) (Φ : x.W) (a : ℝ) :
    ∃ C : ℝ, ∀ s : ℂ, a ≤ s.re → ‖V.WeilDeligneLFactorInv Φ s‖ ≤ C := by
  obtain ⟨P, -, hP⟩ := ArtinGaloisProofs.e_loc3.inverse_lFactor_eq_polynomial_eval V Φ
  obtain ⟨C, hC⟩ := poly_bd P (max 1 ((x.q : ℝ) ^ (-a)))
  refine ⟨C, fun s hs => ?_⟩
  rw [hP]
  exact hC _ (by simpa using cpow_neg_le x.q a s hs)

theorem eq_of_re_gt {F₁ F₂ : ℂ → ℂ} (h₁ : Differentiable ℂ F₁) (h₂ : Differentiable ℂ F₂)
    (h : ∀ u : ℂ, 1 < u.re → F₁ u = F₂ u) : F₁ = F₂ := by
  have hU : IsOpen {u : ℂ | 1 < u.re} := isOpen_lt continuous_const Complex.continuous_re
  have h2 : (2 : ℂ) ∈ {u : ℂ | 1 < u.re} := by norm_num
  have hev : F₁ =ᶠ[nhds (2 : ℂ)] F₂ := Filter.eventually_of_mem (hU.mem_nhds h2) fun u hu => h u hu
  funext u
  exact (Complex.analyticOnNhd_univ_iff_differentiable.2 h₁).eqOn_of_preconnected_of_eventuallyEq
    (Complex.analyticOnNhd_univ_iff_differentiable.2 h₂)
    isPreconnected_univ (Set.mem_univ _) hev (Set.mem_univ u)

end ArtinGaloisProofs.StripExponentialBound
