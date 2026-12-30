import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.FundamentalGroupGenerators.Defs

namespace AbsoluteGrothendieck.CurveFundamentalGroupGenerators.In
open Polynomial Filter Topology

theorem in_cont (q : ℂ[X][X]) : Continuous fun z : ℂ × ℂ => (q.map (evalRingHom z.1)).eval z.2 := by
  have : (fun z : ℂ × ℂ => (q.map (evalRingHom z.1)).eval z.2) =
      fun z : ℂ × ℂ => ∑ i ∈ Finset.range (q.natDegree + 1), (q.coeff i).eval z.1 * z.2 ^ i := by
    funext z
    rw [eval_map, eval₂_eq_sum_range]
    rfl
  rw [this]
  refine continuous_finsetSum _ fun i _ => ?_
  exact ((q.coeff i).continuous.comp continuous_fst).mul (continuous_snd.pow i)

theorem in_bd (q : ℂ[X][X]) (hq : q.Monic) (d : ℂ) :
    ∃ c : ℝ, ∀ᶠ u in 𝓝 d, ∀ t : ℂ, (q.map (evalRingHom u)).eval t = 0 → ‖t‖ ≤ c := by
  let c : NNReal := (Finset.range q.natDegree).sup fun i : ℕ => ‖(q.coeff i).eval d‖₊ + 1
  refine ⟨((c + 1 : NNReal) : ℝ), ?_⟩
  have h : ∀ᶠ u in 𝓝 d, ∀ i ∈ Finset.range q.natDegree, ‖(q.coeff i).eval u‖₊ < ‖(q.coeff i).eval d‖₊ + 1 := by
    rw [Filter.eventually_all_finset]
    intro i _
    exact ((q.coeff i).continuous.nnnorm.tendsto d).eventually_lt_const (lt_add_one _)
  filter_upwards [h] with u hu t ht
  have hm : (q.map (evalRingHom u)).Monic := hq.map _
  have h1 := IsRoot.norm_lt_cauchyBound hm.ne_zero (a := t) ht
  have h2 : cauchyBound (q.map (evalRingHom u)) ≤ c + 1 := by
    unfold cauchyBound
    rw [hm.leadingCoeff, nnnorm_one, div_one, hq.natDegree_map]
    gcongr
    refine Finset.sup_le fun i hi => ?_
    rw [coeff_map]
    exact (hu i hi).le.trans (Finset.le_sup (f := fun i : ℕ => ‖(q.coeff i).eval d‖₊ + 1) hi)
  exact NNReal.coe_le_coe.2 (h1.le.trans h2)

theorem in_near (q : ℂ[X][X]) (hq : q.Monic) (d : ℂ) {η : ℝ} (hη : 0 < η) :
    ∀ᶠ u in 𝓝 d, ∀ t : ℂ, (q.map (evalRingHom u)).eval t = 0 →
      ∃ z : ℂ, (q.map (evalRingHom d)).eval z = 0 ∧ dist t z < η := by
  obtain ⟨c, hc⟩ := in_bd q hq d
  let U : Set ℂ := ⋃ z ∈ {z : ℂ | (q.map (evalRingHom d)).eval z = 0}, Metric.ball z η
  have hU : IsOpen U := isOpen_biUnion fun _ _ => Metric.isOpen_ball
  have hK : IsCompact (Metric.closedBall (0 : ℂ) c \ U) := (isCompact_closedBall 0 c).diff hU
  have h : ∀ᶠ u in 𝓝 d, ∀ t ∈ Metric.closedBall (0 : ℂ) c \ U, (q.map (evalRingHom u)).eval t ≠ 0 := by
    refine hK.eventually_forall_of_forall_eventually fun t ht => ?_
    refine ((in_cont q).tendsto (d, t)).eventually_ne fun h0 => ht.2 ?_
    exact Set.mem_biUnion (show t ∈ {z : ℂ | (q.map (evalRingHom d)).eval z = 0} from h0) (Metric.mem_ball_self hη)
  filter_upwards [hc, h] with u h1 h2 t ht
  by_contra hn
  refine h2 t ⟨by simpa using h1 t ht, fun hU' => hn ?_⟩ ht
  obtain ⟨z, hz, hz'⟩ := Set.mem_iUnion₂.1 hU'
  exact ⟨z, hz, hz'⟩

theorem in_lim (q : ℂ[X][X]) (hq : q.Monic) (d : ℂ) (B : Set ℂ) (hB : Convex ℝ B) (φ : ℂ → ℂ)
    (hφ : ContinuousOn φ B) (h0 : ∀ u ∈ B, (q.map (evalRingHom u)).eval (φ u) = 0) :
    ∃ z : ℂ, Tendsto φ (𝓝[B] d) (𝓝 z) := by
  have hfin : {z : ℂ | (q.map (evalRingHom d)).eval z = 0}.Finite :=
    Polynomial.finite_setOfPred_isRoot (hq.map (evalRingHom d)).ne_zero
  obtain ⟨η, hη, hsep⟩ : ∃ η : ℝ, 0 < η ∧ ∀ z z' : ℂ, (q.map (evalRingHom d)).eval z = 0 →
      (q.map (evalRingHom d)).eval z' = 0 → dist z z' < 2 * η → z = z' := by
    have h : ∀ᶠ η in 𝓝[>] (0 : ℝ), ∀ z ∈ {z : ℂ | (q.map (evalRingHom d)).eval z = 0},
        ∀ z' ∈ {z : ℂ | (q.map (evalRingHom d)).eval z = 0}, dist z z' < 2 * η → z = z' := by
      rw [Filter.eventually_all_finite hfin]
      intro z _
      rw [Filter.eventually_all_finite hfin]
      intro z' _
      by_cases hz : z = z'
      · exact Eventually.of_forall fun _ _ => hz
      · have : ∀ᶠ η in 𝓝 (0 : ℝ), η < dist z z' / 2 := eventually_lt_nhds (half_pos (dist_pos.2 hz))
        filter_upwards [this.filter_mono nhdsWithin_le_nhds] with η h1 h2
        linarith
    obtain ⟨η, h1, h2⟩ := (h.and self_mem_nhdsWithin).exists
    exact ⟨η, h2, fun z z' a b => h1 z a z' b⟩
  obtain ⟨δ, hδ, hn⟩ := Metric.eventually_nhds_iff_ball.1 (in_near q hq d hη)
  have hmem : ∀ᶠ u in 𝓝[B] d, u ∈ B ∩ Metric.ball d δ :=
    inter_mem_nhdsWithin B (Metric.ball_mem_nhds d hδ)
  rcases (B ∩ Metric.ball d δ).eq_empty_or_nonempty with he | ⟨u1, hu1⟩
  · have : 𝓝[B] d = ⊥ := by
      rw [he] at hmem
      exact eventually_false_iff_eq_bot.1 hmem
    exact ⟨0, this ▸ tendsto_bot⟩
  obtain ⟨z, hz, hz1⟩ := hn u1 hu1.2 _ (h0 u1 hu1.1)
  have hpc : IsPreconnected (φ '' (B ∩ Metric.ball d δ)) :=
    (hB.inter (convex_ball d δ)).isPreconnected.image φ (hφ.mono Set.inter_subset_left)
  have hsub : φ '' (B ∩ Metric.ball d δ) ⊆ Metric.ball z η := by
    refine hpc.subset_left_of_subset_union Metric.isOpen_ball
      (v := ⋃ z' ∈ {z' : ℂ | (q.map (evalRingHom d)).eval z' = 0 ∧ z' ≠ z}, Metric.ball z' η)
      (isOpen_biUnion fun _ _ => Metric.isOpen_ball) ?_ ?_ ⟨φ u1, ⟨u1, hu1, rfl⟩, hz1⟩
    · rw [Set.disjoint_left]
      intro t h1 h2
      obtain ⟨z', hz', h3⟩ := Set.mem_iUnion₂.1 h2
      refine hz'.2 (hsep z' z hz'.1 hz ?_)
      rw [Metric.mem_ball] at h1 h3
      linarith [dist_triangle_left z' z t]
    · rintro _ ⟨u, hu, rfl⟩
      obtain ⟨z', h1, h2⟩ := hn u hu.2 _ (h0 u hu.1)
      by_cases h3 : z' = z
      · exact Or.inl (h3 ▸ h2)
      · exact Or.inr (Set.mem_biUnion (show z' ∈ {z' : ℂ | _ ∧ z' ≠ z} from ⟨h1, h3⟩) h2)
  refine ⟨z, Metric.tendsto_nhds.2 fun ε hε => ?_⟩
  filter_upwards [hmem, (in_near q hq d (lt_min hε hη)).filter_mono nhdsWithin_le_nhds] with u hu h1
  obtain ⟨z', h2, h3⟩ := h1 _ (h0 u hu.1)
  have h4 : dist (φ u) z < η := hsub ⟨u, hu, rfl⟩
  have : z' = z := hsep z' z h2 hz (by linarith [dist_triangle_left z' z (φ u), min_le_right ε η])
  exact (this ▸ h3).trans_le (min_le_left _ _)

end AbsoluteGrothendieck.CurveFundamentalGroupGenerators.In
