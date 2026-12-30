import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.TorsionTranslateInvariance.SplittingComparison.EigenvectorMatrix

namespace AbsoluteGrothendieck.W72.SplittingComparison
open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.GaussPointSenTheory.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.ProcyclicUniformWeights
  AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.IwasawaAlgebraModules AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.SenSplittingMarkedGroup AbsoluteGrothendieck.L0 Filter Topology
noncomputable section

section
variable {CC : Type} [NontriviallyNormedField CC] [IsUltrametricDist CC] [CharZero CC] {p : ℕ} [Fact p.Prime]
  {h : ℕ}

theorem norm_padicInt_embedding (a : ℤ_[p]) : ‖GaussFieldAbelConverse.zc p a‖ = ‖a‖ := by
  simp [GaussFieldAbelConverse.zc]; rfl

theorem cs_add {io : ℂ_[p] →+* CC} {β : (Fin h → ℤ_[p]) → CC} (hL : Lin io β) (a b : Fin h → ℤ_[p]) :
    β (a + b) = β a + β b := by
  rw [hL (a + b), hL a, hL b, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ => by simp [add_mul]

theorem cs_sub {io : ℂ_[p] →+* CC} {β : (Fin h → ℤ_[p]) → CC} (hL : Lin io β) (a b : Fin h → ℤ_[p]) :
    β (a - b) = β a - β b := by
  rw [hL (a - b), hL a, hL b, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun i _ => by simp [sub_mul]

theorem cs_diff {io : ℂ_[p] →+* CC} (hio : ∀ a, ‖io a‖ = ‖a‖) {β0 β1 : (Fin h → ℤ_[p]) → CC}
    (h0 : Lin io β0) (h1 : Lin io β1) {η : ℝ} (hη : 0 ≤ η)
    (hb : ∀ i, ‖β1 (Pi.single i 1) - β0 (Pi.single i 1)‖ ≤ η) (a : Fin h → ℤ_[p]) : ‖β1 a - β0 a‖ ≤ η := by
  rw [h1 a, h0 a, ← Finset.sum_sub_distrib]
  refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg hη fun i _ => ?_
  rw [← mul_sub, norm_mul, hio, norm_padicInt_embedding]
  exact (mul_le_of_le_one_left (norm_nonneg _) (PadicInt.norm_le_one _)).trans (hb i)

theorem norm_add_add_le_of_le (a b c : CC) (m : ℝ) (ha : ‖a‖ ≤ m) (hb : ‖b‖ ≤ m) (hc : ‖c‖ ≤ m) : ‖a + b + c‖ ≤ m :=
  (IsUltrametricDist.norm_add_le_max _ _).trans (max_le
    ((IsUltrametricDist.norm_add_le_max _ _).trans (max_le ha hb)) hc)

theorem cs_nr {io : ℂ_[p] →+* CC} {β0 β1 : (Fin h → ℤ_[p]) → CC} (h0 : Lin io β0) {μ η : ℝ} (hημ : η ≤ μ)
    (hd : ∀ a, ‖β1 a - β0 a‖ ≤ η) (y x0 x1 : CC) (b b' : Fin h → ℤ_[p])
    (hl : ‖x0 + β0 b - (x1 + β1 b')‖ ≤ μ) : IsNearModLattice β0 μ y x0 ↔ IsNearModLattice β0 μ y x1 := by
  constructor
  · rintro ⟨a, ha⟩
    refine ⟨a + b - b', ?_⟩
    have : x1 - y - β0 (a + b - b') = -(x0 + β0 b - (x1 + β1 b')) + (x0 - y - β0 a) + -(β1 b' - β0 b') := by
      rw [cs_sub h0, cs_add h0]; ring
    rw [this]
    exact norm_add_add_le_of_le _ _ _ _ (by rw [norm_neg]; exact hl) ha (by rw [norm_neg]; exact (hd b').trans hημ)
  · rintro ⟨a, ha⟩
    refine ⟨a - b + b', ?_⟩
    have : x0 - y - β0 (a - b + b') = (x0 + β0 b - (x1 + β1 b')) + (x1 - y - β0 a) + (β1 b' - β0 b') := by
      rw [cs_add h0, cs_sub h0]; ring
    rw [this]
    exact norm_add_add_le_of_le _ _ _ _ hl ha ((hd b').trans hημ)

theorem cs_sys {β0 : (Fin h → ℤ_[p]) → CC} {r : ℝ} {n : ℕ} {ξ : Fin n → Fin h → ℤ_[p]} (hr : 0 < r)
    (hs : Sys β0 r ξ) : ∃ η : ℝ, 0 < η ∧ ∀ β1 : (Fin h → ℤ_[p]) → CC, (∀ a, ‖β1 a - β0 a‖ ≤ η) → Sys β1 r ξ := by
  have hom : 0 < expConvergenceRadius p := by
    unfold expConvergenceRadius; exact Real.rpow_pos_of_pos (Nat.cast_pos.mpr (Fact.out : p.Prime).pos) _
  have hev : ∀ᶠ η in 𝓝 (0 : ℝ), r * η < expConvergenceRadius p ∧ ∀ i j : Fin n, i ≠ j →
      expConvergenceRadius p + 2 * r * η < r * ‖β0 (ξ i) - β0 (ξ j)‖ := by
    refine Filter.Eventually.and ?_ ?_
    · have : Tendsto (fun η : ℝ => r * η) (𝓝 0) (𝓝 (r * 0)) := (continuous_const.mul continuous_id).tendsto 0
      rw [mul_zero] at this
      exact this.eventually (gt_mem_nhds hom)
    · rw [Filter.eventually_all]; intro i
      rw [Filter.eventually_all]; intro j
      by_cases hij : i = j
      · exact Filter.Eventually.of_forall fun _ h => absurd hij h
      · have : Tendsto (fun η : ℝ => expConvergenceRadius p + 2 * r * η) (𝓝 0) (𝓝 (expConvergenceRadius p + 2 * r * 0)) :=
          (continuous_const.add (continuous_const.mul continuous_id)).tendsto 0
        rw [mul_zero, add_zero] at this
        exact (this.eventually (gt_mem_nhds (hs.2 i j hij))).mono fun _ h _ => h
  obtain ⟨ε, hε, hP⟩ := Metric.eventually_nhds_iff.mp hev
  have hε2 : dist (ε / 2) 0 < ε := by rw [Real.dist_eq, sub_zero, abs_of_pos (by positivity)]; linarith
  obtain ⟨h1, h2⟩ := hP hε2
  refine ⟨ε / 2, by positivity, fun β1 hd => ⟨fun a => ?_, fun i j hij => ?_⟩⟩
  · obtain ⟨i, hi⟩ := hs.1 a
    refine ⟨i, ?_⟩
    have e : β1 a - β1 (ξ i) = (β1 a - β0 a) + (β0 a - β0 (ξ i)) + -(β1 (ξ i) - β0 (ξ i)) := by ring
    have hm := norm_add_add_le_of_le _ _ _ (max (ε / 2) ‖β0 a - β0 (ξ i)‖) ((hd a).trans (le_max_left _ _))
      (le_max_right _ _) (by rw [norm_neg]; exact (hd (ξ i)).trans (le_max_left _ _))
    rw [← e] at hm
    calc r * ‖β1 a - β1 (ξ i)‖ ≤ r * max (ε / 2) ‖β0 a - β0 (ξ i)‖ := mul_le_mul_of_nonneg_left hm hr.le
      _ = max (r * (ε / 2)) (r * ‖β0 a - β0 (ξ i)‖) := mul_max_of_nonneg _ _ hr.le
      _ < expConvergenceRadius p := max_lt h1 hi
  · have e : β0 (ξ i) - β0 (ξ j) = -(β1 (ξ i) - β0 (ξ i)) + (β1 (ξ i) - β1 (ξ j)) + (β1 (ξ j) - β0 (ξ j)) := by ring
    have t : ‖β0 (ξ i) - β0 (ξ j)‖ ≤ ε / 2 + ‖β1 (ξ i) - β1 (ξ j)‖ + ε / 2 := by
      rw [e]
      refine (norm_add₃_le).trans (add_le_add (add_le_add ?_ le_rfl) (hd _))
      rw [norm_neg]; exact hd _
    have := h2 i j hij
    have := mul_le_mul_of_nonneg_left t hr.le
    nlinarith

end
end
end AbsoluteGrothendieck.W72.SplittingComparison
