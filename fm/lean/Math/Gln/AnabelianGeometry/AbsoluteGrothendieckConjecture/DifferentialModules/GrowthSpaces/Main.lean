import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.DifferentialModules.GrowthSpaces.Disjointness

namespace AbsoluteGrothendieck.DifferentialModuleFamily
open Polynomial
noncomputable section

theorem gr_K_nonneg {CC : Type} [NontriviallyNormedField CC] {μ0 : ℝ} {r : ℕ} (y : Point CC μ0 r)
    {x : CC} {w : Fin r → y.Ψ} {K s : ℝ} (h : ∀ k : ℕ, ‖(y.sh x ^ k) w‖ ≤ K * s ^ k) : 0 ≤ K := by
  have h0 := h 0
  simp only [pow_zero, Module.End.one_apply, mul_one] at h0
  exact (norm_nonneg _).trans h0

theorem gr_main (CC : Type) [NontriviallyNormedField CC] [IsUltrametricDist CC] [CompleteSpace CC]
    [IsAlgClosed CC] (μ0 : ℝ) (r : ℕ) : GradedOrGrowthStatement CC μ0 r := by
  intro y
  refine ⟨y.point_derivation_bound_nonneg, fun x lam hl => ?_, fun x x' lam lam' h0 hl hx w hw s hs => ?_,
    fun x lam w hw s hs => ?_, fun x x' lam h0 hx w hw hw' => ?_⟩
  · refine ⟨{ carrier := y.GrowthSpace₂ x lam, add_mem' := ?_, zero_mem' := ?_, smul_mem' := ?_ }, rfl⟩
    · intro a b ha hb s hs
      obtain ⟨K, hK⟩ := ha s hs
      obtain ⟨K', hK'⟩ := hb s hs
      refine ⟨K + K', fun k => ?_⟩
      rw [map_add, add_mul]
      exact (norm_add_le _ _).trans (add_le_add (hK k) (hK' k))
    · intro s _
      exact ⟨0, fun k => by simp⟩
    · intro f a ha s hs
      obtain ⟨K, hK⟩ := ha s hs
      exact ⟨‖f‖ * K, y.gr_smul_bound x f a (hl.trans hs.le) hK⟩
  · obtain ⟨K, hK⟩ := hw s (hl.trans_lt hs)
    have hK0 := gr_K_nonneg y hK
    have hs0 : 0 ≤ s := (h0.trans hl).trans hs.le
    have hxs : ‖x - x'‖ ≤ s := hx.trans hs.le
    refine ⟨K, fun k => y.gr_shift_bound x x' k w (by positivity) fun i l hil => ?_⟩
    calc ‖x - x'‖ ^ l * ‖(y.sh x ^ i) w‖ ≤ s ^ l * (K * s ^ i) := by gcongr; exact hK i
      _ = K * s ^ k := by rw [← hil]; ring
  · obtain ⟨K, hK⟩ := hw s hs
    refine ⟨K * s + ‖x‖ * K, fun k => ?_⟩
    have e : y.na w = y.sh x w + x • w := by rw [Point.gr_sh_apply]; abel
    rw [e, map_add, map_smul, ← Module.End.mul_apply, ← pow_succ]
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul]
    have h1 := hK (k + 1)
    have h2 := mul_le_mul_of_nonneg_left (hK k) (norm_nonneg x)
    rw [pow_succ s] at h1
    nlinarith
  · obtain ⟨s, hs, hsc⟩ := exists_between hx
    obtain ⟨K, hK⟩ := hw s hs
    obtain ⟨K', hK'⟩ := hw' s hs
    have hK0 := gr_K_nonneg y hK
    have hK0' := gr_K_nonneg y hK'
    have hs0 : 0 ≤ s := h0.trans hs.le
    refine gr_disj (y.sh x') (y.sh x) (x - x') ?_ w (M := K + K') (by positivity) hs0 hsc
      (fun k => (hK' k).trans ?_) (fun k => (hK k).trans ?_)
    · simp only [Point.sh, sub_smul]
      abel
    · gcongr; linarith
    · gcongr; linarith

theorem gr_act (CC : Type) [NontriviallyNormedField CC] [IsUltrametricDist CC] [CompleteSpace CC]
    [IsAlgClosed CC] (μ0 : ℝ) (r : ℕ) : ActionOnCurveDatum CC μ0 r := by
  intro y
  refine ⟨fun Γ Γ' μ μ' h0 hμ hΓ ⟨K, hK⟩ => ⟨K, fun P B w hP => hK P B w (polynomialBoundedOnDiscs_of_cover h0 hμ hΓ hP)⟩,
    fun Γ lam lam' h0 hl hsp => ?_⟩
  obtain ⟨b, hbS, hspan, hli⟩ := exists_linearIndependent y.Ψ (⋃ x ∈ Γ, y.GrowthSpace₂ x lam)
  have htop : ⊤ ≤ Submodule.span y.Ψ (Set.range ((↑) : b → Fin r → y.Ψ)) := by
    intro w _
    rw [Subtype.range_coe, hspan]
    exact hsp w
  haveI : Finite b := hli.finite
  haveI : Fintype b := Fintype.ofFinite b
  let e := Module.Basis.mk hli htop
  have hv : ∀ v : b, ∃ (x : CC) (K : ℝ), x ∈ Γ ∧ ∀ k : ℕ, ‖(y.sh x ^ k) (e v)‖ ≤ K * lam' ^ k := by
    intro v
    obtain ⟨x, hx, hvx⟩ := Set.mem_iUnion₂.1 (hbS v.2)
    obtain ⟨K, hK⟩ := hvx lam' hl
    exact ⟨x, K, hx, by simpa [e] using hK⟩
  choose x K hx hK using hv
  refine ⟨∑ v : b, ‖LinearMap.toContinuousLinearMap (e.coord v)‖ * K v, fun P B w hP => ?_⟩
  conv_lhs => rw [← e.sum_repr w]
  rw [map_sum, Finset.sum_mul, Finset.sum_mul]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun v _ => ?_)
  have h1 := y.gr_aeval_bound (x v) P lam' _ B _
    (y.gr_smul_bound (x v) (e.repr w v) (e v) (h0.trans hl.le) (hK v)) (hP _ (hx v))
  have hB : 0 ≤ B := by
    have h := hP _ (hx v) 0
    rw [pow_zero, mul_one] at h
    exact (norm_nonneg _).trans h
  have hK0 := gr_K_nonneg y (hK v)
  have h2 : ‖e.repr w v‖ ≤ ‖LinearMap.toContinuousLinearMap (e.coord v)‖ * ‖w‖ :=
    (LinearMap.toContinuousLinearMap (e.coord v)).le_opNorm w
  refine h1.trans ?_
  calc ‖e.repr w v‖ * K v * B ≤ ‖LinearMap.toContinuousLinearMap (e.coord v)‖ * ‖w‖ * K v * B := by
        gcongr
    _ = _ := by ring

end
end AbsoluteGrothendieck.DifferentialModuleFamily
