import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.RiemannExistence.GlobalSolution.GrowthBound

namespace AbsoluteGrothendieck.RiemannExistenceFunctionRing.GlobalSolution
open Filter Topology
noncomputable section
variable {E : Type} [NormedRing E] [NormedAlgebra ℂ E] [CompleteSpace E]

theorem glue (hA : BanachHolomorphicSplitting.BirkhoffFactorisationAnnulus) (J : ℂ → E) (hJ : ∀ u : ℂ, IsUnit (J u)) (D : Set ℂ) (R : ℝ) (hR : 0 < R)
    (hD : ∀ d ∈ D, ‖d‖ < R) (Ph Ps : ℂ → E) (l : ℕ) (C3 : ℝ)
    (hPh : ∀ u : ℂ, ‖u‖ < R + 3 → u ∉ D → SecAt (J u) Ph u ∧ IsUnit (Ph u)) (hb : ∀ d ∈ D, BdAt Ph d)
    (hPs : ∀ u : ℂ, R < ‖u‖ → SecAt (J u) Ps u ∧ IsUnit (Ps u) ∧ ‖Ps u‖ ≤ C3 * (1 + ‖u‖) ^ l) :
    ∃ (Φ : ℂ → E) (k : ℕ) (C : ℝ), (∀ u : ℂ, u ∉ D → SecAt (J u) Φ u ∧ ‖Φ u‖ ≤ C * (1 + ‖u‖) ^ k) ∧
      ∃ u : ℂ, u ∉ D ∧ IsUnit (Φ u) := by
  classical
  have nD : ∀ u : ℂ, R < ‖u‖ → u ∉ D := fun u hu hd => lt_asymm hu (hD u hd)
  have gt : ∀ (r : ℝ) (u : ℂ), r < ‖u‖ → ∀ᶠ v in 𝓝 u, r < ‖v‖ := fun r u hu =>
    continuous_norm.continuousAt.eventually (lt_mem_nhds hu)
  have lt : ∀ (r : ℝ) (u : ℂ), ‖u‖ < r → ∀ᶠ v in 𝓝 u, ‖v‖ < r := fun r u hu =>
    continuous_norm.continuousAt.eventually (gt_mem_nhds hu)
  obtain ⟨H, K, k, C2, dH, dK, bK, uK, hHK⟩ := hA E R (R + 1) (R + 2) (R + 3)
    (fun u : ℂ => Ph u * Ring.inverse (Ps u)) hR (by linarith) (by linarith) (by linarith)
    (fun u hu => ((hPh u hu.2 (nD u hu.1)).1.quo (hPs u hu.1).1 (hJ u)
      ((gt R u hu.1).mono fun v hv => (hPs v hv).2.1)).differentiableAt.differentiableWithinAt)
    (fun u hu => (hPh u hu.2 (nD u hu.1)).2.mul (hPs u hu.1).2.1.ringInverse)
  have oO : IsOpen (BanachHolomorphicSplitting.Out (R + 1)) := isOpen_lt continuous_const continuous_norm
  have aH : ∀ u : ℂ, ‖u‖ < R + 2 → AnalyticAt ℂ H u := fun u hu =>
    dH.analyticAt (Metric.isOpen_ball.mem_nhds (mem_ball_zero_iff.2 hu))
  have aK : ∀ u : ℂ, R + 1 < ‖u‖ → AnalyticAt ℂ K u := fun u hu => dK.analyticAt (oO.mem_nhds hu)
  obtain ⟨Φ, e1, e2⟩ : ∃ Φ : ℂ → E, (∀ u : ℂ, ‖u‖ < R + 2 → Φ u = H u * Ph u) ∧
      ∀ u : ℂ, R + 1 < ‖u‖ → Φ u = K u * Ps u := by
    refine ⟨fun u : ℂ => if ‖u‖ < R + 2 then H u * Ph u else K u * Ps u, fun u hu => if_pos hu, fun u hu => ?_⟩
    by_cases h : ‖u‖ < R + 2
    · have e : H u * (Ph u * Ring.inverse (Ps u)) = K u := (hHK u ⟨hu, h⟩).2
      have w : IsUnit (Ps u) := (hPs u (by linarith)).2.1
      show (if ‖u‖ < R + 2 then H u * Ph u else K u * Ps u) = _
      rw [if_pos h, ← e, mul_assoc, Ring.inverse_mul_cancel_right _ _ w]
    · exact if_neg h
  have sec : ∀ u : ℂ, u ∉ D → SecAt (J u) Φ u := by
    intro u hu
    by_cases h : ‖u‖ < R + 2
    · exact ((hPh u (by linarith) hu).1.mul_left (aH u h)).congr ((lt _ u h).mono fun v hv => (e1 v hv).symm)
    · have h' : R + 1 < ‖u‖ := by linarith
      exact ((hPs u (by linarith)).1.mul_left (aK u h')).congr ((gt _ u h').mono fun v hv => (e2 v hv).symm)
  obtain ⟨C1, h1⟩ := bd_cpt Φ D (Metric.closedBall 0 (R + 2)) (isCompact_closedBall _ _) (by
    intro x _
    by_cases hx : x ∈ D
    · have h : ‖x‖ < R + 2 := by linarith [hD x hx]
      exact bd_pt hx (hb x hx) (aH x h).continuousAt ((lt _ x h).mono e1)
    · obtain ⟨C, hC⟩ := (sec x hx).bdd (hJ x)
      exact ⟨C, hC.mono fun v hv _ => hv⟩)
  obtain ⟨C, hC⟩ := bd_all (K := K) (Ps := Ps) (C2 := C2) (C3 := C3) (k := k) (l := l) h1 (fun u hu =>
    have h' : R + 1 < ‖u‖ := by linarith
    ⟨e2 u h', bK u h', (hPs u (by linarith)).2.2⟩)
  refine ⟨Φ, k + l, C, fun u hu => ⟨sec u hu, hC u hu⟩, ((R + 2 : ℝ) : ℂ), ?_⟩
  have n : ‖((R + 2 : ℝ) : ℂ)‖ = R + 2 := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by linarith)]
  have h' : R + 1 < ‖((R + 2 : ℝ) : ℂ)‖ := by linarith
  refine ⟨nD _ (by linarith), ?_⟩
  rw [e2 _ h']
  exact (uK _ h').mul (hPs _ (by linarith)).2.1

end
end AbsoluteGrothendieck.RiemannExistenceFunctionRing.GlobalSolution
