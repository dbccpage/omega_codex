import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.FundamentalGroupGenerators.PrimitiveElementCovering.PointFromRoot
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.FundamentalGroupGenerators.PrimitiveElementCovering.PartialDerivative

namespace AbsoluteGrothendieck.CurveFundamentalGroupGenerators.PrimitiveElementCovering
open Polynomial Filter Topology
noncomputable section

variable {R : Type} [CommRing R] [Algebra ℂ R] {G : Type} [Group G] [Fintype G]
  {ρ : G →* (R ≃ₐ[ℂ] R)} {x y : R} {F : ℂ[X][X]} {Δ : ℂ[X]}

theorem ps_loc (h : Prim ρ x y F Δ) (P : R →ₐ[ℂ] ℂ) (hΔ : Δ.eval (P x) ≠ 0) :
    ∃ (ε : ℝ) (s : ℂ → (R →ₐ[ℂ] ℂ)), 0 < ε ∧ Sec x (Metric.ball (P x) ε) s ∧ s (P x) = P := by
  have cdf : ContDiffAt ℂ 1 (fun z : ℂ × ℂ => E2 z.1 z.2 F) (P x, P y) :=
    (contDiff_E2 F 1).contDiffAt
  have if₂ := isInvertible_E2 F (P x) (P y) (h.sep _ hΔ) (E2_F h P)
  set ψ := cdf.implicitFunction one_ne_zero if₂ with hψ
  have hψa : ψ (P x) = P y := cdf.implicitFunction_apply_self one_ne_zero if₂
  have h1 := cdf.eventually_apply_implicitFunction one_ne_zero if₂
  have h2 := (cdf.contDiffAt_implicitFunction one_ne_zero if₂).eventually (by simp)
  have h3 : ∀ᶠ u in 𝓝 (P x), Δ.eval u ≠ 0 := Δ.continuous.continuousAt.eventually_ne hΔ
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff_ball.mp (h1.and (h2.and h3))
  have hF : ∀ u ∈ Metric.ball (P x) ε, E2 u (ψ u) F = 0 := by
    intro u hu
    have e := (hball u hu).1
    dsimp only at e
    rw [e, E2_F h P]
  have hD : ∀ u ∈ Metric.ball (P x) ε, Δ.eval u ≠ 0 := fun u hu => (hball u hu).2.2
  let s : ℂ → (R →ₐ[ℂ] ℂ) := fun u =>
    if hu : Δ.eval u ≠ 0 ∧ E2 u (ψ u) F = 0 then pt h u (ψ u) hu.1 hu.2 else P
  have hs : ∀ u ∈ Metric.ball (P x) ε, ∀ f : R, s u f = E2 u (ψ u) (qf h f) / Δ.eval u := by
    intro u hu f
    simp only [s, dif_pos (And.intro (hD u hu) (hF u hu))]
    rfl
  refine ⟨ε, s, hε, ⟨fun u hu => ?_, fun f => ?_⟩, ?_⟩
  · simp only [s, dif_pos (And.intro (hD u hu) (hF u hu))]
    exact pt_x h u (ψ u) _ _
  · refine DifferentiableOn.congr (f := fun u => E2 u (ψ u) (qf h f) / Δ.eval u) ?_ (fun u hu => hs u hu f)
    intro u hu
    have hψd : DifferentiableAt ℂ ψ u := ((hball u hu).2.1).differentiableAt one_ne_zero
    refine DifferentiableAt.differentiableWithinAt (DifferentiableAt.div ?_ ?_ (hD u hu))
    · exact ((contDiff_E2 (qf h f) 1).differentiable one_ne_zero (u, ψ u)).comp u
        (differentiableAt_id.prodMk hψd)
    · exact Δ.differentiableAt
  · have hm := Metric.mem_ball_self hε (x := P x)
    simp only [s, dif_pos (And.intro (hD _ hm) (hF _ hm))]
    apply den_unique h
    · rw [pt_x]
    · rw [pt_y, hψa]
    · rw [pt_x]
      exact hΔ

end
end AbsoluteGrothendieck.CurveFundamentalGroupGenerators.PrimitiveElementCovering
