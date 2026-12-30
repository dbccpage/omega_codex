import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.RiemannExistence.Basic

namespace AbsoluteGrothendieck.RiemannExistenceFunctionRing.GlobalSolution
open Filter Topology
noncomputable section
variable {E : Type} [NormedRing E] [NormedAlgebra ℂ E]

theorem bd_cpt (F : ℂ → E) (D K : Set ℂ) (hK : IsCompact K)
    (h : ∀ x ∈ K, ∃ C : ℝ, ∀ᶠ u in 𝓝 x, u ∉ D → ‖F u‖ ≤ C) : ∃ C : ℝ, ∀ u ∈ K, u ∉ D → ‖F u‖ ≤ C := by
  refine hK.induction_on (p := fun S : Set ℂ => ∃ C : ℝ, ∀ u ∈ S, u ∉ D → ‖F u‖ ≤ C) ⟨0, by simp⟩ ?_ ?_ ?_
  · rintro s t hst ⟨C, hC⟩
    exact ⟨C, fun u hu => hC u (hst hu)⟩
  · rintro s t ⟨C, hC⟩ ⟨C', hC'⟩
    refine ⟨max C C', fun u hu hd => ?_⟩
    rcases hu with hu | hu
    · exact (hC u hu hd).trans (le_max_left _ _)
    · exact (hC' u hu hd).trans (le_max_right _ _)
  · intro x hx
    obtain ⟨C, hC⟩ := h x hx
    exact ⟨_, mem_nhdsWithin_of_mem_nhds hC, C, fun u hu => hu⟩

theorem bd_pt {F H Φ : ℂ → E} {D : Set ℂ} {d : ℂ} (hd : d ∈ D) (hF : BdAt F d) (hH : ContinuousAt H d)
    (e : ∀ᶠ u in 𝓝 d, Φ u = H u * F u) : ∃ C : ℝ, ∀ᶠ u in 𝓝 d, u ∉ D → ‖Φ u‖ ≤ C := by
  obtain ⟨C, hC⟩ := hF
  have hb : ∀ᶠ u in 𝓝 d, ‖H u‖ < ‖H d‖ + 1 := hH.norm.eventually (gt_mem_nhds (lt_add_one _))
  rw [eventually_nhdsWithin_iff] at hC
  refine ⟨(‖H d‖ + 1) * C, ?_⟩
  filter_upwards [hC, hb, e] with u h1 h2 h3 h4
  have hne : u ≠ d := fun h => h4 (h ▸ hd)
  rw [h3]
  exact (norm_mul_le _ _).trans (mul_le_mul h2.le (h1 hne) (norm_nonneg _) (by positivity))

theorem bd_all {Φ : ℂ → E} {D : Set ℂ} {R C1 C2 C3 : ℝ} {k l : ℕ} {K Ps : ℂ → E}
    (h1 : ∀ u ∈ Metric.closedBall (0 : ℂ) R, u ∉ D → ‖Φ u‖ ≤ C1)
    (h2 : ∀ u : ℂ, R < ‖u‖ → Φ u = K u * Ps u ∧ ‖K u‖ ≤ C2 * ‖u‖ ^ k ∧ ‖Ps u‖ ≤ C3 * (1 + ‖u‖) ^ l) :
    ∃ C : ℝ, ∀ u : ℂ, u ∉ D → ‖Φ u‖ ≤ C * (1 + ‖u‖) ^ (k + l) := by
  refine ⟨|C1| + |C2| * |C3|, fun u hu => ?_⟩
  have hn := norm_nonneg u
  have hp : 1 ≤ (1 + ‖u‖) ^ (k + l) := one_le_pow₀ (by linarith)
  have a1 := abs_nonneg C1
  have a23 : 0 ≤ |C2| * |C3| := by positivity
  rcases le_or_gt ‖u‖ R with h | h
  · have := (h1 u (mem_closedBall_zero_iff.2 h) hu).trans (le_abs_self C1)
    nlinarith
  · obtain ⟨e, b2, b3⟩ := h2 u h
    have c2 : ‖K u‖ ≤ |C2| * (1 + ‖u‖) ^ k :=
      b2.trans (mul_le_mul (le_abs_self _) (pow_le_pow_left₀ hn (by linarith) k) (by positivity) (abs_nonneg _))
    have c3 : ‖Ps u‖ ≤ |C3| * (1 + ‖u‖) ^ l :=
      b3.trans (mul_le_mul_of_nonneg_right (le_abs_self _) (by positivity))
    rw [e]
    calc _ ≤ ‖K u‖ * ‖Ps u‖ := norm_mul_le _ _
      _ ≤ (|C2| * (1 + ‖u‖) ^ k) * (|C3| * (1 + ‖u‖) ^ l) := mul_le_mul c2 c3 (norm_nonneg _) (by positivity)
      _ = (|C2| * |C3|) * (1 + ‖u‖) ^ (k + l) := by ring
      _ ≤ _ := by nlinarith

end
end AbsoluteGrothendieck.RiemannExistenceFunctionRing.GlobalSolution
