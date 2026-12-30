import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ProPTrees.InfiniteIndexFreeness.FrattiniSeries
namespace AbsoluteGrothendieck.ProPTreeDecomposition.FreeFundamentalGroup
open AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.ProcyclicUniformWeights.OrthogonalProcyclicFiniteness₂ AbsoluteGrothendieck.ProcyclicUniformWeights.MalnormalProcyclic
noncomputable section
variable (p : ℕ) [Fact p.Prime]

section
variable {F : Type} [Group F] [TopologicalSpace F] [IsTopologicalGroup F]

theorem fr_desc {W : Subgroup F} {g' : ℕ} {a' b' : Fin g' → W} (hS' : SurfSys p W g' a' b')
    {y : F} (hy : y ∈ W) {l : F → ZMod p} (hl : isLocallyConstantHomZMod p W l) (hly : l y ≠ 0) :
    y ^ p ∈ fr_fr p W ∧ ∃ l', isLocallyConstantHomZMod p (fr_fr p W) l' ∧ l' (y ^ p) ≠ 0 := by
  classical
  obtain ⟨M, hM, hMl⟩ := exists_padicHom_lift_of_homP p hS' hl
  have hp0 : (p : ℤ_[p]) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  have hdiv : ∀ x ∈ fr_fr p W, ∃ u, M x = p * u := by
    intro x hx
    have h0 : PadicInt.toZMod (M x) = 0 := by rw [hMl x hx.1]; exact hx.2 l hl
    have hm : M x ∈ Ideal.span {(p : ℤ_[p])} := by
      rw [← PadicInt.maximalIdeal_eq_span_p, ← PadicInt.ker_toZMod, RingHom.mem_ker]
      exact h0
    obtain ⟨u, hu⟩ := Ideal.mem_span_singleton'.1 hm
    exact ⟨u, by rw [← hu, mul_comm]⟩
  let μ : F → ℤ_[p] := fun x => if h : ∃ u, M x = p * u then h.choose else 0
  have hμ : ∀ x ∈ fr_fr p W, M x = p * μ x := by
    intro x hx
    have h := hdiv x hx
    simp only [μ, dif_pos h]
    exact h.choose_spec
  have hypW : y ^ p ∈ fr_fr p W := ⟨W.pow_mem hy p, fun l' hl' => by
    rw [fr_hom_pow p hl' hy p, ZMod.natCast_self, zero_mul]⟩
  refine ⟨hypW, fun x => PadicInt.toZMod (μ x), ⟨?_, fun x hx z hz => ?_⟩, ?_⟩
  · have hMc : Continuous (fun x : fr_fr p W => M x) :=
      hM.1.comp_continuous continuous_subtype_val (fun x => fr_fr_le p W x.2)
    rw [IsLocallyConstant.iff_eventually_eq]
    intro x0
    have hpos : (0 : ℝ) < (p : ℝ)⁻¹ := by
      have : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
      positivity
    filter_upwards [hMc.continuousAt.preimage_mem_nhds (Metric.ball_mem_nhds (M x0) hpos)] with x hx
    apply AbsoluteGrothendieck.SecondMomentDistributions.ReductionModP₃.mp_toZMod_eq_of_norm_lt p
    rw [Set.mem_preimage, Metric.mem_ball, dist_eq_norm, hμ x x.2, hμ x0 x0.2, ← mul_sub,
      norm_mul, PadicInt.norm_p] at hx
    exact (mul_lt_iff_lt_one_right hpos).1 hx
  · have e : μ (x * z) = μ x + μ z := mul_left_cancel₀ hp0 (by
      rw [← hμ _ (mul_mem hx hz), mul_add, ← hμ x hx, ← hμ z hz]
      exact hM.2 _ (fr_fr_le p W hx) _ (fr_fr_le p W hz))
    show PadicInt.toZMod (μ (x * z)) = PadicInt.toZMod (μ x) + PadicInt.toZMod (μ z)
    rw [e, map_add]
  · have e : μ (y ^ p) = M y := mul_left_cancel₀ hp0 (by
      rw [← hμ _ hypW]
      exact AbsoluteGrothendieck.SecondMomentDistributions.MM.isHom_map_pow₂ p hM hy p)
    show PadicInt.toZMod (μ (y ^ p)) ≠ 0
    rw [e, hMl y hy]
    exact hly

theorem fr_dens [CompactSpace F] [T2Space F] {G : Subgroup F} {l : F → ZMod p}
    (hl : isLocallyConstantHomZMod p G l) {y : F} (hyG : Cyc y ≤ G) (hy : l y = 0) : ∀ z ∈ Cyc y, l z = 0 := by
  have hD : isLocallyConstantHomZMod p ((Cyc ((MonoidHom.id F) y)).comap (MonoidHom.id F)) l := by
    refine ⟨?_, fun a ha b hb => hl.2 a (hyG ha) b (hyG hb)⟩
    let m : ((Cyc ((MonoidHom.id F) y)).comap (MonoidHom.id F)) → G :=
      fun z => ⟨z, hyG z.2⟩
    have hm : Continuous m := continuous_subtype_val.subtype_mk _
    exact hl.1.comp_continuous hm
  have hker : ∀ z, (MonoidHom.id F) z = 1 → l z = 0 := by
    intro z hz
    have hz' : z = 1 := hz
    rw [hz']
    exact homP_map_one p hl
  exact AbsoluteGrothendieck.CuspedSurfaceGroupWeights.SharpEdgeCount.hom_eq_zero_on_comap_cyc p (MonoidHom.id F) continuous_id y l hD hker hy
end
end
end AbsoluteGrothendieck.ProPTreeDecomposition.FreeFundamentalGroup
