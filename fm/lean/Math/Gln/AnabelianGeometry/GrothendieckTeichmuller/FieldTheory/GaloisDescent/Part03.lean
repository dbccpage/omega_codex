import Gln.AnabelianGeometry.GrothendieckTeichmuller.Statements.GaloisAction.Algebra

noncomputable section
namespace PadicSections.GrothendieckTeichmullerTheory.GaloisActionOnCovers
open Polynomial Filter Topology Set

private lemma continuous_evalEval_prod (q : ℂ[X][X]) : Continuous fun z : ℂ × ℂ => q.evalEval z.1 z.2 := by
  induction q using Polynomial.induction_on' with
  | add a b ha hb => simp only [evalEval_add]; exact ha.add hb
  | monomial n a =>
    have : ∀ z : ℂ × ℂ, (monomial n a).evalEval z.1 z.2 = a.eval z.1 * z.2 ^ n := by
      intro z; simp [evalEval]
    simp only [this]
    exact (a.continuous.comp continuous_fst).mul (continuous_snd.pow n)

private lemma exists_eventually_roots_mem_closedBall (q : ℂ[X][X]) (hq : q.Monic) (t : ℂ) :
    ∃ R : ℝ, ∀ᶠ x in 𝓝 t, ∀ z, q.evalEval x z = 0 → z ∈ Metric.closedBall (0 : ℂ) R := by
  let M : NNReal := (Finset.range q.natDegree).sup fun i => ‖(q.coeff i).eval t‖₊ + 1
  refine ⟨(M + 1 : NNReal), ?_⟩
  have h : ∀ᶠ x in 𝓝 t, ∀ i ∈ Finset.range q.natDegree,
      ‖(q.coeff i).eval x‖₊ < ‖(q.coeff i).eval t‖₊ + 1 := by
    rw [eventually_all_finset]
    intro i _
    exact ((q.coeff i).continuous.nnnorm.tendsto t).eventually
      (gt_mem_nhds (lt_add_one _))
  filter_upwards [h] with x hx z hz
  have hm : (q.map (evalRingHom x)).Monic := hq.map _
  have hr : (q.map (evalRingHom x)).IsRoot z := by
    rw [IsRoot.def, map_evalRingHom_eval]; exact hz
  have h1 := hr.norm_lt_cauchyBound hm.ne_zero
  rw [cauchyBound, hm.leadingCoeff, nnnorm_one, div_one, hq.natDegree_map] at h1
  have h2 : (Finset.range q.natDegree).sup
      (fun i => ‖(q.map (evalRingHom x)).coeff i‖₊) ≤ M := by
    refine Finset.sup_mono_fun fun i hi => ?_
    rw [coeff_map]
    exact (hx i hi).le
  rw [mem_closedBall_zero_iff]
  have h3 : ‖z‖₊ ≤ M + 1 := h1.le.trans (by gcongr)
  exact_mod_cast h3

private lemma isPreconnected_punctured_ball (t : ℂ) (r : ℝ) : IsPreconnected (Metric.ball t r ∩ {t}ᶜ) := by
  have : Metric.ball t r ∩ {t}ᶜ =
      (fun z : ℝ × ℝ => t + (z.1 : ℂ) * Complex.exp (z.2 * Complex.I)) '' (Ioo 0 r ×ˢ univ) := by
    ext x
    constructor
    · rintro ⟨h1, h2⟩
      refine ⟨(‖x - t‖, Complex.arg (x - t)), ⟨⟨?_, ?_⟩, trivial⟩, ?_⟩
      · exact norm_pos_iff.2 (sub_ne_zero.2 h2)
      · simpa [dist_eq_norm] using h1
      · simp only [Complex.norm_mul_exp_arg_mul_I]; ring
    · rintro ⟨⟨a, b⟩, ⟨⟨h1, h2⟩, -⟩, rfl⟩
      simp only at h1 h2
      refine ⟨?_, ?_⟩
      · simpa [abs_of_pos h1] using h2
      · simpa using h1.ne'
  rw [this]
  exact (isPreconnected_Ioo.prod isPreconnected_univ).image _ (by fun_prop)

private lemma exists_tendsto_of_monic_root_branch (q : ℂ[X][X]) (hq : q.Monic) (t : ℂ) (g : ℂ → ℂ)
    (hg : ∀ᶠ x in 𝓝[≠] t, ContinuousAt g x ∧ q.evalEval x (g x) = 0) :
    ∃ c, Tendsto g (𝓝[≠] t) (𝓝 c) := by
  obtain ⟨R, hR⟩ := exists_eventually_roots_mem_closedBall q hq t
  have hK := isCompact_closedBall (0 : ℂ) R
  have hb : ∀ᶠ x in 𝓝[≠] t, g x ∈ Metric.closedBall (0 : ℂ) R := by
    filter_upwards [hg, hR.filter_mono nhdsWithin_le_nhds] with x h1 h2 using h2 _ h1.2
  let Z : Set ℂ := {z | (q.map (evalRingHom t)).IsRoot z}
  have hZ : Z.Finite := finite_setOfPred_isRoot (hq.map _).ne_zero
  have hc : ∀ c, MapClusterPt c (𝓝[≠] t) g → c ∈ Z := by
    intro c h
    obtain ⟨U, hU, hU'⟩ := mapClusterPt_iff_ultrafilter.1 h
    have h1 : Tendsto (fun x => (x, g x)) U (𝓝 (t, c)) :=
      Tendsto.prodMk_nhds (hU.trans nhdsWithin_le_nhds) hU'
    have h2 := ((continuous_evalEval_prod q).tendsto _).comp h1
    have h3 : Tendsto (fun x => q.evalEval x (g x)) U (𝓝 0) :=
      tendsto_const_nhds.congr' ((hg.filter_mono hU).mono fun x hx => hx.2.symm)
    show (q.map (evalRingHom t)).IsRoot c
    rw [IsRoot.def, map_evalRingHom_eval]
    exact tendsto_nhds_unique h2 h3
  have hT := hK.tendsto_nhdsSet_of_mapClusterPt hb fun c _ h => hc c h
  obtain ⟨c, -, hcc⟩ := hK.exists_mapClusterPt_of_frequently hb.frequently
  refine ⟨c, hK.tendsto_nhds_of_unique_mapClusterPt hb fun d _ hd => ?_⟩
  by_contra hne
  obtain ⟨U, V, hU, hV, hcU, hZV, hUV⟩ := SeparatedNhds.of_isCompact_isCompact
    (isCompact_singleton (x := c)) (hZ.sdiff (t := {c})).isCompact disjoint_sdiff_right
  have h1 : U ∪ V ∈ 𝓝ˢ Z := by
    refine (hU.union hV).mem_nhdsSet.2 fun z hz => ?_
    by_cases h : z = c
    · exact Or.inl (hcU h)
    · exact Or.inr (hZV ⟨hz, h⟩)
  obtain ⟨r, hr, hs⟩ := Metric.mem_nhdsWithin_iff.1 (hg.and (hT h1))
  have hB : Metric.ball t r ∩ {t}ᶜ ∈ 𝓝[≠] t := Metric.mem_nhdsWithin_iff.2 ⟨r, hr, Subset.rfl⟩
  have h2 := (isPreconnected_punctured_ball t r).image g fun x hx => (hs hx).1.1.continuousWithinAt
  rcases h2.subset_or_subset hU hV hUV (by rintro _ ⟨x, hx, rfl⟩; exact (hs hx).2) with h | h
  · obtain ⟨x, hx, hx'⟩ :=
      ((hd.frequently (hV.mem_nhds (hZV ⟨hc d hd, hne⟩))).and_eventually hB).exists
    exact disjoint_left.1 hUV (h ⟨x, hx', rfl⟩) hx
  · obtain ⟨x, hx, hx'⟩ :=
      ((hcc.frequently (hU.mem_nhds (hcU rfl))).and_eventually hB).exists
    exact disjoint_left.1 hUV hx (h ⟨x, hx', rfl⟩)

private lemma exists_continuous_root_extension {Y : Type} [TopologicalSpace Y] (π : Y → ℂ) (hπ : IsLocalHomeomorph π)
    (T : Set ℂ) (hT : T.Finite) (q : ℂ[X][X]) (hq : q.Monic) (g : Y → ℂ)
    (hg : ContinuousOn g (π ⁻¹' Tᶜ)) (h0 : ∀ y, π y ∉ T → q.evalEval (π y) (g y) = 0) :
    ∃ F : C(Y, ℂ), (∀ y, π y ∉ T → F y = g y) ∧ ∀ y, q.evalEval (π y) (F y) = 0 := by
  have hA : Dense (π ⁻¹' Tᶜ) := (hT.countable.dense_compl ℂ).preimage hπ.isOpenMap
  have hO : IsOpen (π ⁻¹' Tᶜ) := hT.isClosed.isOpen_compl.preimage hπ.continuous
  have hl : ∀ y, ∃ c, Tendsto g (𝓝[π ⁻¹' Tᶜ] y) (𝓝 c) := by
    intro y
    by_cases hy : π y ∈ T
    swap
    · exact ⟨g y, hg y hy⟩
    obtain ⟨e, hye, rfl⟩ := hπ y
    have h1 : ∀ᶠ x in 𝓝[≠] (e y), x ∉ T := by
      have : (T \ {e y})ᶜ ∈ 𝓝 (e y) :=
        (hT.sdiff (t := {e y})).isClosed.isOpen_compl.mem_nhds fun h => h.2 rfl
      filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds this] with x h2 h3 h4
        using h3 ⟨h4, h2⟩
    have h2 : ∀ᶠ x in 𝓝[≠] (e y), x ∈ e.target :=
      mem_nhdsWithin_of_mem_nhds (e.open_target.mem_nhds (e.map_source hye))
    obtain ⟨c, hc⟩ := exists_tendsto_of_monic_root_branch q hq (e y) (g ∘ e.symm) (by
      filter_upwards [h1, h2] with x hx hx'
      have h3 : e (e.symm x) ∉ T := by rwa [e.right_inv hx']
      refine ⟨(hg.continuousAt (hO.mem_nhds h3)).comp (e.continuousAt_symm hx'), ?_⟩
      have := h0 _ h3
      rwa [e.right_inv hx'] at this)
    have h4 : Tendsto e (𝓝[e ⁻¹' Tᶜ] y) (𝓝[≠] (e y)) :=
      (e.continuousAt hye).continuousWithinAt.tendsto_nhdsWithin fun z hz h =>
        hz (by rw [mem_singleton_iff.1 h]; exact hy)
    refine ⟨c, (hc.comp h4).congr' ?_⟩
    filter_upwards [mem_nhdsWithin_of_mem_nhds (e.open_source.mem_nhds hye)] with z hz
    simp [e.left_inv hz]
  have hF := continuous_extendFrom hA hl
  have hE := extendFrom_extends hg
  refine ⟨⟨_, hF⟩, fun y hy => hE y hy, fun y => ?_⟩
  have h5 : Continuous fun y => q.evalEval (π y) (extendFrom (π ⁻¹' Tᶜ) g y) :=
    (continuous_evalEval_prod q).comp (hπ.continuous.prodMk hF)
  exact congrFun (Continuous.ext_on hA h5 continuous_const fun z hz => by
    simp only [hE z hz]; exact h0 z hz) y

theorem continuous_root_extension : ContinuousRootExtension := by
  classical
  intro S Y _ p hS hp T f q hT hq hf
  have hπ : IsLocalHomeomorph fun y => (p y).1 :=
    (hS.isClosed.isOpen_compl.isOpenEmbedding_subtypeVal.isLocalHomeomorph).comp
      hp.1.isLocalHomeomorph
  obtain ⟨F, h1, h2⟩ := exists_continuous_root_extension _ hπ T hT q hq
    (fun y => if h : (p y).1 ∉ T then f ⟨y, h⟩ else 0)
    (by
      rw [continuousOn_iff_continuous_domRestrict]
      refine f.continuous.congr fun y => Eq.symm ?_
      show (if h : (p y.1).1 ∉ T then f ⟨y.1, h⟩ else 0) = f y
      exact dif_pos y.2)
    (fun y hy => by simp only [dif_pos hy]; exact hf ⟨y, hy⟩)
  exact ⟨F, fun y => (h1 y.1 y.2).trans (dif_pos y.2), h2⟩

end PadicSections.GrothendieckTeichmullerTheory.GaloisActionOnCovers
