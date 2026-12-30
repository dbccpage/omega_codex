import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.NodalCurves.Genericity.LeastOrder

noncomputable section
namespace ProPGrothendieck.NodalCurveReduction
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.FunctionFieldAdelesRiemannRoch Filter ProPGrothendieck.SeriesGrowthTranscendence
open scoped Classical

theorem genericityStatement_of_affineModelExists : FunctionAndNormValues₂ → FlowExistence → GraphSumStatement → DualisingSheafSections → NoBasePoint → LagrangianStatement → PencilStatement → NodalLimitStatement → AffineModelExists → ReductionAuxiliaryStatement := by
  intro _ hF hS hG hN hL hP hO hA k _ _ _ X h ω hC hQ h2 hω hB γ S hγ hSf
  obtain ⟨s, v, hv, hv'⟩ : ∃ (s : ℕ) (v : Fin s → X.V), (∀ t, 0 < X.G.dp (v t)) ∧ ∀ u : X.V, 0 < X.G.dp u → ∃ t, v t = u := by
    let e := Fintype.equivFin {u : X.V // 0 < X.G.dp u}
    exact ⟨_, fun t => (e.symm t).1, fun t => (e.symm t).2, fun u hu => ⟨e ⟨u, hu⟩, by simp⟩⟩
  have hLv : ∀ t, X.G.GraphVertexCondition (v t) := fun t => ((hS X.G).1 _).mpr (hv t).le
  have hfin : ∀ u : X.V, {P : (X.C u).FunctionFieldPlace | (⟨u, P⟩ : X.Pt) ∈ S ∪ Set.range X.nd}.Finite := fun u =>
    Set.Finite.preimage (f := fun P : (X.C u).FunctionFieldPlace => (⟨u, P⟩ : X.Pt)) (fun _ _ _ _ e => eq_of_heq (Sigma.mk.inj e).2) (hSf.union (Set.finite_range _))
  choose c q S' ok sub fin _ bij pt using fun t => hA k (X.C (v t)) h (fun i => ∑ j, γ j i • ω j (v t)) _
    (hfin (v t))
    ((hO k X h ω hC hQ h2 hω (v t) (hB _ (hv t))).trans (finrank_span_le_finrank_span_combination hγ _))
  choose! l l0 hl using exists_functional_ne_zero_iff_ordw_eq_sectionLeastOrder hF hG hN hω
  have hne : ∀ u, Nonempty (X.C u).FunctionFieldPlace := fun u => have := infinite_places₂ (M := X.C u); inferInstance
  let R : Set X.Pt := {w | X.G.GraphVertexCondition w.1} ∩ ((⋃ t, (fun P => (⟨v t, P⟩ : X.Pt)) '' S' t) ∪ Set.range fun u => ⟨u, (hne u).some⟩)
  have hR : R.Finite := ((Set.finite_iUnion fun t => (fin t).image _).union (Set.finite_range _)).inter_of_right _
  let N : Finset (Ix h → k) := hR.toFinset.image fun w => cb γ (l w)
  let Q : NodalAuxiliaryType c → X.Pt := fun z => ⟨v z.1, q z.1 z.2⟩
  let F : (Ix h → k) → X.Fn := fun α => ∑ j, sy (γ j) α • ω j
  have hFW : ∀ α, F α ∈ X.W := fun α => (mem_sections_iff_exists_basis_sum hω _).mpr ⟨_, rfl⟩
  have hNα : ∀ α, (∀ n ∈ N, sy n α ≠ 0) ↔ ∀ w ∈ R, F α w.1 ≠ 0 ∧ formOrder₂ w.2 (F α w.1) = sectionLeastOrder w := by
    intro α
    simp only [N, Finset.forall_mem_image, Set.Finite.mem_toFinset, sy_cb_left_eq_sum]
    exact forall₂_congr fun w hw => hl w hw.1 _
  have hQ1 : ∀ z : NodalAuxiliaryType c, (c z.1).LiesOnAffineCurve z.2 → Q z ∉ S ∪ Set.range X.nd := fun z hz h0 => (bij z.1).1 hz (sub z.1 h0)
  have hQ2 : ∀ z : NodalAuxiliaryType c, (c z.1).LiesOnAffineCurve z.2 → sectionLeastOrder (Q z) = 0 := fun z hz =>
    if_neg fun ⟨η, e, _⟩ => hQ1 z hz (Or.inr ⟨η, e⟩)
  have hm : ∀ z : NodalAuxiliaryType c, (c z.1).LiesOnAffineCurve z.2 → ∀ e j, (dx k _)^[e] (ω j (v z.1)) ∈ (q z.1 z.2).1 := by
    intro z hz e j
    refine iterate_deriv_mem_place (pt _ _ hz).2.1 ?_ e
    rw [mem_iff_ord, ← ordw_eq_ord_of_ordw_one_eq_zero (pt _ _ hz).2.1, ← hQ2 z hz]
    exact sectionLeastOrder_le_ordw hF hG (mem_W_of_bs hω j) (Q z)
  have hj : ∀ z : NodalAuxiliaryType c, (c z.1).LiesOnAffineCurve z.2 → ∀ e, (c z.1).jt z.2 e = cb γ fun j => NodalCurve.ev (NodalCurve.d^[e] (ω j)) (Q z) := by
    intro z hz e
    funext i
    rw [((pt _ _ hz).2.2 e i).2, iterate_dx_sum_smul, eval_place_sum_smul _ _ (hm z hz e)]
    simp only [cb, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, NodalCurve.ev, iterate_deriv_apply_component, mul_comm, Q]
  have hs : ∀ z : NodalAuxiliaryType c, (c z.1).LiesOnAffineCurve z.2 → ∀ e α, sy ((c z.1).jt z.2 e) α = CoordinatisedFunctionField.ev (q z.1 z.2) ((dx k _)^[e] (F α (v z.1))) := by
    intro z hz e α
    have : F α (v z.1) = ∑ j, sy (γ j) α • ω j (v z.1) := by simp only [F, Finset.sum_apply, Pi.smul_apply]
    rw [hj z hz, sy_cb_left_eq_sum, this, iterate_dx_sum_smul, eval_place_sum_smul _ _ (hm z hz e)]
    simp only [NodalCurve.ev, iterate_deriv_apply_component, Q]
  have hT : ∀ z : NodalAuxiliaryType c, (c z.1).LiesOnAffineCurve z.2 → ∀ α, F α (v z.1) ≠ 0 →
      ((c z.1).IsTangentHyperplane z.2 α ↔ formOrder₂ (q z.1 z.2) (F α (v z.1)) ≠ 0 ∧ formOrder₂ (q z.1 z.2) (F α (v z.1)) ≠ 1) := by
    intro z hz α h0
    rw [← eval_and_deriv_eq_zero_iff_ordw_ne_zero_one (pt _ _ hz).2.1 h0, AffineCurveWithVectorField.IsTangentHyperplane, and_iff_right hz, hs z hz, hs z hz]
    rfl
  refine ⟨s, c, N, Q, ⟨ok, fun h0 => ?_, ge_mono₂ (hP k X h ω hC hQ h2 hω γ R hγ hR) ?_, fun z hz => (pt _ _ hz).1⟩,
    fun z hz => ⟨fun h0 => hQ1 z hz (Or.inl h0), hj z hz⟩, fun α hα => ?_⟩
  · obtain ⟨w, hw, e⟩ := Finset.mem_image.mp h0
    exact cb_ne_zero_of_linearIndependent hγ (l0 w (hR.mem_toFinset.mp hw).1) e
  · rintro α ⟨n, z, ⟨-, -, h3⟩, h4⟩
    refine ⟨(hNα α).mpr fun w hw => ?_, fun t y hy => ?_⟩
    · have := h3 w hw.1
      rwa [if_neg (by rintro ⟨j, rfl⟩; exact h4 j hw)] at this
    · obtain ⟨h5, h6⟩ := h3 (Q ⟨t, y⟩) (hLv t)
      have h7 := (hT ⟨t, y⟩ hy.1 α h5).mp hy
      by_cases h8 : Q ⟨t, y⟩ ∈ Set.range z
      · exact h7.2 (h6.trans (if_pos h8))
      · exact h7.1 ((h6.trans (if_neg h8)).trans (hQ2 ⟨t, y⟩ hy.1))
  have h3 := (hNα α).mp hα.1
  have h4 : ∀ u, X.G.GraphVertexCondition u → F α u ≠ 0 := fun u hu => (h3 ⟨u, (hne u).some⟩ ⟨hu, Or.inr ⟨u, rfl⟩⟩).1
  have h5 : ∀ w : X.Pt, X.G.GraphVertexCondition w.1 → formOrder₂ w.2 (F α w.1) ≠ sectionLeastOrder w → formOrder₂ w.2 (F α w.1) = 1 ∧ ∃ z : NodalAuxiliaryType c, (c z.1).LiesOnAffineCurve z.2 ∧ Q z = w := by
    rintro ⟨u, P⟩ hw h0
    obtain ⟨t, rfl⟩ := hv' u (not_le.mp fun hd => h0 (ordw_eq_sectionLeastOrder_of_dp_nonpos hF hG (hFW α) _ (h4 _ hw) hd))
    obtain ⟨y, hy, rfl⟩ := (bij t).2.2 (show P ∈ (S' t)ᶜ from fun hP =>
      h0 (h3 _ ⟨hw, Or.inl (Set.mem_iUnion.mpr ⟨t, P, hP, rfl⟩)⟩).2)
    refine ⟨by_contra fun h1 => hα.2 t y ((hT ⟨t, y⟩ hy α (h4 _ hw)).mpr ⟨fun h6 => h0 ?_, h1⟩), ⟨t, y⟩, hy, rfl⟩
    exact h6.trans (hQ2 ⟨t, y⟩ hy).symm
  let Z : Set X.Pt := {w | X.G.GraphVertexCondition w.1 ∧ formOrder₂ w.2 (F α w.1) ≠ sectionLeastOrder w}
  have hZ : Z.Finite := by
    refine (Set.finite_iUnion fun u : X.V => (finite_support_ordw (k := k) (F α u)).image fun P => (⟨u, P⟩ : X.Pt)).subset ?_
    rintro ⟨u, P⟩ hw
    refine Set.mem_iUnion.mpr ⟨u, P, fun h0 => ?_, rfl⟩
    have := (h5 _ hw.1 hw.2).1
    exact zero_ne_one (h0.symm.trans this)
  obtain ⟨n, z, hz, hz'⟩ := hZ.fin_param
  have h6 : ∀ j, z j ∈ Z := fun j => hz' ▸ ⟨j, rfl⟩
  choose y hy hy' using fun j => (h5 _ (h6 j).1 (h6 j).2).2
  obtain rfl : Q ∘ y = z := funext hy'
  have hgf : NodalCurve.HasSimpleOrdinaryZeros (F α) (Q ∘ y) := by
    refine ⟨hz, fun j => ?_, fun w hw => ⟨h4 _ hw, ?_⟩⟩
    · have h7 : Q (y j) ∉ Set.range X.nd := fun h0 => hQ1 _ (hy j) (Or.inr h0)
      refine ⟨hLv _, h7, ?_⟩
      show NodalCurve.lo 1 (Q (y j)) = 0
      unfold NodalCurve.lo
      rw [if_neg h7, add_zero]
      exact (pt _ _ (hy j)).2.1
    · by_cases h7 : w ∈ Set.range (Q ∘ y)
      · rw [if_pos h7]
        rw [hz'] at h7
        exact (h5 w hw h7.2).1
      · rw [if_neg h7]
        rw [hz'] at h7
        exact by_contra fun h8 => h7 ⟨hw, h8⟩
  obtain ⟨rfl, h7⟩ := hL k X h ω hC hQ h2 hω _ (hFW α) n _ hgf
  refine ⟨y, hz, fun j => ⟨hy j, ?_⟩, ?_⟩
  · rw [hs _ (hy j)]
    refine (eval_eq_zero_iff_ordw_ne_zero (pt _ _ (hy j)).2.1 (h4 _ (hLv _))).mpr fun h0 => (h6 j).2 ?_
    exact h0.trans (hQ2 _ (hy j)).symm
  · rw [funext fun j => hj _ (hy j) 0]
    exact lg_cb_of_linearIndependent hγ h7

end ProPGrothendieck.NodalCurveReduction
