import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ConstantClasses.LevelRings.All

namespace AbsoluteGrothendieck.ConstantClassPlane.Ona
open AbsoluteGrothendieck.L0 AbsoluteGrothendieck.PadicPeriodAnalysis.Defs Filter Topology
open Classical
noncomputable section
variable {p : ℕ} [Fact p.Prime] {h : ℕ}

def coeffwiseTsum₂ {K ι : Type} [NontriviallyNormedField K] (G : ι → IteratedPowerSeries K) : IteratedPowerSeries K :=
  PowerSeries.mk fun i => PowerSeries.mk fun j => ∑' I, co (G I) i j

theorem planeCoeff_coeffwiseTsum {K ι : Type} [NontriviallyNormedField K] (G : ι → IteratedPowerSeries K) (i j : ℕ) :
    co (coeffwiseTsum₂ G) i j = ∑' I, co (G I) i j := by simp [coeffwiseTsum₂, co]

theorem hasSum_coeffwiseTsum_and_levelGaussNorm_le (D : PB p h) {n : ℕ} {ι : Type} (G : ι → IteratedPowerSeries D.K) (ε : ι → ℝ) (hP : ∀ I, D.lpP n D.F (G I))
    (hb : ∀ I, D.ga n (G I) ≤ ε I) (hε : Tendsto ε cofinite (𝓝 0)) :
    (∀ i j, HasSum (fun I => co (G I) i j) (co (coeffwiseTsum₂ G) i j)) ∧ D.lpP n D.F (coeffwiseTsum₂ G) ∧
      ∀ C : ℝ, 0 ≤ C → (∀ I, ε I ≤ C) → D.ga n (coeffwiseTsum₂ G) ≤ C := by
  have hr := D.r_pos n
  have hρ := D.ρ_pos n
  have hc : ∀ I i j, ‖co (G I) i j‖ * D.r n ^ i * D.ρ n ^ j ≤ ε I :=
    fun I i j => (g2_le hr hρ (hP I).1 i j).trans (hb I)
  have hS : ∀ i j, HasSum (fun I => co (G I) i j) (co (coeffwiseTsum₂ G) i j) := by
    intro i j
    rw [planeCoeff_coeffwiseTsum]
    refine (NonarchimedeanAddGroup.summable_of_tendsto_cofinite_zero ?_).hasSum
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have h3 := hε.div_const (D.r n ^ i * D.ρ n ^ j)
    rw [zero_div] at h3
    refine squeeze_zero (fun _ => norm_nonneg _) (fun I => ?_) h3
    rw [le_div_iff₀ (by positivity), ← mul_assoc]; exact hc I i j
  have hle : ∀ (i j : ℕ) (c : ℝ), 0 ≤ c → (∀ I, ‖co (G I) i j‖ * D.r n ^ i * D.ρ n ^ j ≤ c) →
      ‖co (coeffwiseTsum₂ G) i j‖ * D.r n ^ i * D.ρ n ^ j ≤ c := by
    intro i j c h0 hI
    rw [mul_assoc, ← le_div_iff₀ (by positivity), planeCoeff_coeffwiseTsum]
    refine IsUltrametricDist.norm_tsum_le_of_forall_le_of_nonneg (by positivity) fun I => ?_
    rw [le_div_iff₀ (by positivity), ← mul_assoc]; exact hI I
  refine ⟨hS, ⟨?_, fun i j => ?_⟩, fun C h0 hC => ?_⟩
  · unfold T2
    refine tendsto_order.2 ⟨fun a ha => Eventually.of_forall fun q => ha.trans_le (by positivity), fun a ha => ?_⟩
    have h1 : ∀ᶠ I in cofinite, ε I < a / 2 := hε.eventually_lt_const (by positivity)
    rw [Filter.eventually_cofinite] at h1
    have h2 : ∀ᶠ q : ℕ × ℕ in cofinite, ∀ I ∈ {I | ¬ ε I < a / 2},
        ‖co (G I) q.1 q.2‖ * D.r n ^ q.1 * D.ρ n ^ q.2 < a / 2 :=
      (Filter.eventually_all_finite h1).2 fun I _ =>
        Tendsto.eventually_lt_const (by positivity) (hP I).1
    refine h2.mono fun q hq => lt_of_le_of_lt (hle q.1 q.2 (a / 2) (by positivity) fun I => ?_) (by linarith)
    by_cases hI : ε I < a / 2
    · exact (hc I _ _).trans hI.le
    · exact (hq I hI).le
  · exact D.F_closed.mem_of_tendsto (hS i j) (Eventually.of_forall fun s => sum_mem fun I _ => (hP I).2 i j)
  · exact ciSup_le fun q => hle q.1 q.2 C h0 fun I => (hc I _ _).trans (hC I)

theorem mem_levelRing_and_levelNorm_le_of_hasSum (D : PB p h) {n : ℕ} {ι : Type} (u : ι → IteratedPowerSeries D.K) (g : IteratedPowerSeries D.K) (hu : ∀ I, D.A n D.F (u I))
    (hε : Tendsto (fun I => D.gn n (u I)) cofinite (𝓝 0))
    (hg : ∀ i j, HasSum (fun I => co (u I) i j) (co g i j)) :
    D.A n D.F g ∧ ∀ C : ℝ, 0 ≤ C → (∀ I, D.gn n (u I) ≤ C) → D.gn n g ≤ C := by
  obtain ⟨Ξ, hΞ⟩ := D.Xi_ex n
  choose G hG using fun I => D.A_rep le_rfl hΞ (hu I)
  have hG' := fun I => D.lp_rn_iff.1 (hG I)
  have hb : ∀ ξ ∈ Ξ, ∀ I, D.ga n (G I ξ) ≤ D.gn n (u I) := fun ξ hξ I =>
    (D.componentNorm_isLUB_of_decomposition (D.Xi_sep hΞ) (g := G I)
      (D.lp_rn_iff.2 ⟨(hG' I).1, fun a ha => D.lp_P_top ((hG' I).2 a ha).1⟩)).1 ξ hξ
  have hS := fun ξ (hξ : ξ ∈ Ξ) =>
    hasSum_coeffwiseTsum_and_levelGaussNorm_le D (fun I => G I ξ) _ (fun I => (hG' I).2 ξ hξ) (hb ξ hξ) hε
  have he : g = ∑ ξ ∈ Ξ, D.br ξ * coeffwiseTsum₂ (fun I => G I ξ) := by
    refine co_ext fun i j => (hg i j).unique ?_
    have e : (fun I => co (u I) i j) = fun I => ∑ ξ ∈ Ξ, co (D.br ξ * G I ξ) i j := by
      ext I; rw [← D.lp_co_sum, ← (hG' I).1]
    rw [e, D.lp_co_sum]
    refine hasSum_sum fun ξ hξ => ?_
    simp only [co_mul]
    exact hasSum_sum fun a _ => hasSum_sum fun b _ => ((hS ξ hξ).1 a.2 b.2).mul_left _
  refine ⟨⟨Ξ, _, D.lp_rn_iff.2 ⟨he, fun ξ hξ => (hS ξ hξ).2.1⟩⟩, fun C h0 hC => ?_⟩
  exact D.componentNorm_le_of_decomposition (D.lp_rn_iff.2 ⟨he, fun ξ hξ => D.lp_P_top (hS ξ hξ).2.1.1⟩) h0
    fun ξ hξ => (hS ξ hξ).2.2 C h0 hC

end
end AbsoluteGrothendieck.ConstantClassPlane.Ona
