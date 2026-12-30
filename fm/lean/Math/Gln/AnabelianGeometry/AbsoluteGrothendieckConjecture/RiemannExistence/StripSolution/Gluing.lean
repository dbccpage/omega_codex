import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.RiemannExistence.Basic

namespace AbsoluteGrothendieck.RiemannExistenceFunctionRing.StripSolution
open Filter Topology AbsoluteGrothendieck.BanachHolomorphicSplitting
noncomputable section

variable {E : Type} [NormedRing E] [NormedAlgebra ℂ E]

def Near (F' F : ℂ → E) (u : ℂ) : Prop :=
  ∃ H : ℂ → E, AnalyticAt ℂ H u ∧ IsUnit (H u) ∧ (fun v : ℂ => H v * F v) =ᶠ[𝓝 u] F'

theorem Near.sec {F' F : ℂ → E} {u : ℂ} {J : E} (h : Near F' F u) (hs : SecAt J F u) : SecAt J F' u := by
  obtain ⟨H, h1, _, h3⟩ := h
  exact (hs.mul_left h1).congr h3

theorem Near.unit {F' F : ℂ → E} {u : ℂ} (h : Near F' F u) (hs : IsUnit (F u)) : IsUnit (F' u) := by
  obtain ⟨H, _, h2, h3⟩ := h
  have e : H u * F u = F' u := h3.self_of_nhds
  rw [← e]; exact h2.mul hs

theorem Near.bd {F' F : ℂ → E} {u : ℂ} (h : Near F' F u) (hs : BdAt F u) : BdAt F' u := by
  obtain ⟨H, h1, _, h3⟩ := h
  obtain ⟨C, hC⟩ := hs
  have hb : ∀ᶠ v in 𝓝 u, ‖H v‖ < ‖H u‖ + 1 := h1.continuousAt.norm.eventually (gt_mem_nhds (lt_add_one _))
  refine ⟨(‖H u‖ + 1) * C, ?_⟩
  filter_upwards [hC, nhdsWithin_le_nhds hb, nhdsWithin_le_nhds h3] with v a1 a2 a3
  have e : H v * F v = F' v := a3
  rw [← e]
  exact (norm_mul_le _ _).trans (mul_le_mul a2.le a1 (norm_nonneg _) (by positivity))

theorem st_nhds {s t : ℝ} {u : ℂ} (h1 : s < u.re) (h2 : u.re < t) : OpenVerticalStrip s t ∈ 𝓝 u := by
  have o : IsOpen (OpenVerticalStrip s t) :=
    (isOpen_lt continuous_const Complex.continuous_re).inter (isOpen_lt Complex.continuous_re continuous_const)
  exact o.mem_nhds ⟨h1, h2⟩

theorem strip_condition_congr {U : Set ℂ} {T T' : ℂ → E} (h : GG U T) (e : ∀ u ∈ U, T' u = T u) : GG U T' := by
  obtain ⟨l, h1, h2⟩ := h
  exact ⟨l, h1, fun u hu => (e u hu).trans (h2 u hu)⟩

theorem glue [CompleteSpace E] (hC : CartanOrCartierStatement) (hG : GroupProperty) {al s x be : ℝ} {Ph Ps : ℂ → E}
    (h1 : al ≤ s) (h2 : s < x) (h3 : x < be) (hPh : GG (OpenVerticalStrip s be) Ph) (hu : ∀ u : ℂ, IsUnit (Ps u))
    (hPs : ∀ s t : ℝ, al ≤ s → (t < x ∨ x < s) → GG (OpenVerticalStrip s t) Ps) :
    ∃ (F : ℂ → E) (c c' : ℝ), s < c ∧ c < c' ∧ c' < x ∧ (∀ u : ℂ, al < u.re → u.re < c' → Near F Ph u) ∧
      (∀ u : ℂ, c < u.re → u.re < be → Near F Ps u) ∧ ∀ r : ℝ, x < r → GG (OpenVerticalStrip r be) F := by
  obtain ⟨t, t1, t2⟩ := exists_between h2
  obtain ⟨c', p1, p2⟩ := exists_between t1
  obtain ⟨c, q1, q2⟩ := exists_between p1
  have g1 : GG (OpenVerticalStrip s t) Ph := (hG E _ Ph Ph hPh).2.2.2.1 _ fun u hu => ⟨hu.1, by linarith [hu.2]⟩
  have g2 := (hG E _ Ps Ps (hPs s t h1 (Or.inl t2))).2.2.1
  have g3 := (hG E _ Ph _ g1).2.2.2.2 g2
  obtain ⟨A, B, a1, a2, a3, a4⟩ := hC E al s c c' t be _ (by linarith) q1 q2 p2 (by linarith) g3
  have key : ∀ u ∈ OpenVerticalStrip c c', A u * Ph u = B u * Ps u := by
    intro u hu'
    rw [← a4 u hu', mul_assoc, mul_assoc, Ring.inverse_mul_cancel _ (hu u), mul_one]
  obtain ⟨b1, b2, -, b4, -⟩ := hG E _ B B a3
  have eB : ∀ u ∈ OpenVerticalStrip c be, B u * Ps u = if u.re < c' then A u * Ph u else B u * Ps u := by
    intro u hu'
    split_ifs with h
    · exact (key u ⟨hu'.1, h⟩).symm
    · rfl
  refine ⟨fun u : ℂ => if u.re < c' then A u * Ph u else B u * Ps u, c, c', q1, q2, by linarith, ?_, ?_, ?_⟩
  · intro u u1 u2
    refine ⟨A, a1.analyticAt (st_nhds u1 u2), a2 u ⟨u1, u2⟩, ?_⟩
    filter_upwards [st_nhds u1 u2] with v hv
    exact (if_pos hv.2).symm
  · intro u u1 u2
    refine ⟨B, b1.1.analyticAt (st_nhds u1 u2), b2 u ⟨u1, u2⟩, ?_⟩
    filter_upwards [st_nhds u1 u2] with v hv
    exact eB v hv
  · intro r hr
    have sub : OpenVerticalStrip r be ⊆ OpenVerticalStrip c be := fun u hu => ⟨by linarith [hu.1], hu.2⟩
    have g4 := (hG E _ B Ps (b4 _ sub)).2.2.2.2 (hPs r be (by linarith) (Or.inr hr))
    exact strip_condition_congr g4 fun u hu => (eB u (sub hu)).symm

end
end AbsoluteGrothendieck.RiemannExistenceFunctionRing.StripSolution
