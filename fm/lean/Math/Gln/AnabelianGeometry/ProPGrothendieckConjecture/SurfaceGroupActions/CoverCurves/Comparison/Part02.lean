import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.CoverCurves.Defs
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.SenTheory.Basic.Evaluation
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.FunctionFields.Divisors

noncomputable section
namespace ProPGrothendieck.NodalCurveReduction
open Filter ProPGrothendieck.SenTheoryCharts ProPGrothendieck.SeriesGrowthTranscendence ProPGrothendieck.PadicSimpsonCocycles ProPGrothendieck.SurfaceActionLimitTower.J AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.FunctionFieldAdelesRiemannRoch Polynomial
open scoped Pointwise IntermediateField Classical Topology
theorem uniformizer_sub_value_of_transcendental {p : ℕ} [Fact p.Prime] {X : ClosedCurveField p} {t : X.Ω} (ht : Transcendental (Qb p) t) {V : X.ValuationRings} (v : IsPlaceTrivialOnConstants ℚ_[p] V) (m : t ∈ V) : IsUniformiserIn X ((Qb p)⟮t⟯ : IntermediateField _ _) V (t - X.c (X.ev V t)) := by
  refine ⟨sub_mem (IntermediateField.mem_adjoin_simple_self _ t) (IntermediateField.algebraMap_mem _ _), valuation_sub_placeValue_lt_one v m, fun w hw l => ?_⟩
  obtain ⟨P, Q, q, c, rfl⟩ := exists_monic_coprime_aeval_div ht hw
  have n := denom_eval_ne_zero_of_mem_place ht v m q.ne_zero c ((V.valuation_le_one_iff _).1 l.le)
  have u : V.valuation (aeval t Q) = 1 := (valuation_eq_one_iff_mem_and_ev_ne_zero v).2 ⟨(aeval_mem_and_ev_aeval v m Q).1, by rwa [(aeval_mem_and_ev_aeval v m Q).2]⟩
  rw [map_div₀, u, div_one] at l ⊢
  rw [← ev_eq_zero_iff_valuation_lt_one v (aeval_mem_and_ev_aeval v m P).1, (aeval_mem_and_ev_aeval v m P).2] at l
  obtain ⟨R, rfl⟩ := dvd_iff_isRoot.2 l
  rw [map_mul, map_mul, map_sub, aeval_X, aeval_C]
  exact mul_le_of_le_one_right' ((V.valuation_le_one_iff _).2 (aeval_mem_and_ev_aeval v m R).1)
theorem sum_orbit_ncard_stabilizer_eq_card {G Y : Type} [Group G] [Fintype G] (A : G →* Equiv.Perm Y) (y : Y) (T : Finset Y) (h : ∀ w, w ∈ T ↔ ∃ γ, A γ y = w) : ∑ w ∈ T, {γ | A γ w = w}.ncard = Nat.card G := by
  rw [Nat.card_eq_fintype_card, ← Finset.card_univ, Finset.card_eq_sum_card_fiberwise (f := fun γ => A γ y) (t := T) fun γ _ => (h _).2 ⟨γ, rfl⟩]
  refine Finset.sum_congr rfl fun w m => ?_
  obtain ⟨δ, rfl⟩ := (h w).1 m
  rw [← Set.ncard_coe_finset, ← Set.ncard_image_of_injective _ (mul_left_injective δ)]
  refine congrArg _ (Set.ext fun γ => ⟨?_, fun e => ⟨γ * δ⁻¹, by simpa using e, by simp⟩⟩)
  rintro ⟨γ, e, rfl⟩
  simpa using e
theorem dc2_of_dc1_sd2 : FunctionAndNormValues₂ → EmbeddedFunctionFieldPlaces → VertexFunctionFields → RamificationIndexEqStabilizerIndex → NodalLayerPointsFunctions → CoverComponentDegrees → NodalLayerDegrees := by
  intro _ ka kb kc d1 sd p _ _ Q G _ _ _ _ _ _ _ g h r x hp ly S L
  replace kb := kb p Q G g h r x hp ly S
  replace sd := sd p Q G g h r x hp ly S L
  obtain ⟨d0, -, -, d⟩ := d1 p Q G g h r x hp ly S L
  have p1 : ∀ v, S.π v 1 = 1 := fun v => by simpa using S.mul v 1 (one_mem _) 1 (one_mem _)
  have cg : ∀ f f' v, r f = r f' → L.cm f v = L.cm f' v := fun f f' v e => (L.eq _ _ _ _).2 ⟨rfl, 1, one_mem _, by rw [p1, mul_one, e]⟩
  have hs : ∀ f v, (S.M v : Set S.X.Ω) ⊆ Set.range (L.em f v) := fun f v z m => (L.rng f v z).2 fun s hs => mem_Fx_iff_forall_apply_eq.1 hs.1 z m
  have tM : ∀ v, (Qb p)⟮S.t⟯ ≤ S.M v := fun v => IntermediateField.adjoin_simple_le_iff.2 (S.curveCondition v).1
  have pz : ∀ z : L.X.Pt, ∃ f v V P, IsPlaceTrivialOnConstants ℚ_[p] V ∧ Ovp (L.em f v) V P ∧ L.pt f v V = ⟨L.cm f v, P⟩ ∧ z = ⟨L.cm f v, P⟩ := fun z => by
    obtain ⟨f, v, V, a, rfl⟩ := d0 z
    obtain ⟨P, o, e⟩ := L.exists_place_over_layer_point a (d f v V a).1
    exact ⟨f, v, V, P, a, o, e, e⟩
  have xe : ∀ f v V P, IsPlaceTrivialOnConstants ℚ_[p] V → Ovp (L.em f v) V P → S.t ∈ V → (L.X.C _).x ∈ P.1 ∧ CoordinatisedFunctionField.ev P (L.X.C _).x = S.X.ev V S.t := fun f v V P a o m => by
    have m' := (o _).2 (L.tx f v ▸ m)
    exact ⟨m', by rw [((ka p S.X _ (L.em f v)).2.2.2.2.2.2 V P a o).2.1 _ m', L.tx]⟩
  refine ⟨⟨⟨⟨L.cm 1 0⟩, fun φ hφ w w' => ?_⟩, fun w => ?_, ?_, ?_, fun w P0 o => ?_, fun η => ?_⟩, fun n hn => ⟨?_, ?_, fun w => ?_⟩, sd⟩
  · obtain ⟨f, v, rfl⟩ := L.sur w
    obtain ⟨f', v', rfl⟩ := L.sur w'
    have k : ∀ z w, L.X.NodalPointRelation z w → φ z.1 → φ w.1 := by
      rintro _ _ ⟨η, rfl, rfl⟩
      exact hφ η
    have := S.conn (fun v f => if φ (L.cm f v) then 1 else 0) (fun v => (IsLocallyConstant.iff_eventually_eq _).2 fun a => ?_)
      (fun v f s hs => by rw [(L.eq _ _ f v).2 ⟨rfl, s, hs, rfl⟩]) (fun i f => ?_) v v' f f'
    · intro a
      by_contra n
      simp [a, n] at this
    · have : ∀ᶠ y in 𝓝 a, a⁻¹ * y ∈ (r.ker : Set Q) := (continuous_const_mul a⁻¹).continuousAt.eventually (ly.2.1.mem_nhds (by simp))
      exact this.mono fun y m => by rw [cg a y v (by simpa [inv_mul_eq_one] using m)]
    · have a := k _ _ ((L.nd _ _).2 ⟨f, i, rfl⟩)
      have b := k _ _ ((L.nd _ _).2 ⟨f, i, Sym2.eq_swap⟩)
      rw [(d _ _ _ (S.marking₂ _).1.1).1, (d _ _ _ (S.marking₂ _).1.1).1] at a b
      exact if_congr ⟨a, b⟩ rfl rfl
  · obtain ⟨f, v, rfl⟩ := L.sur w
    rw [sd]
    have := S.stb v
    exact mul_nonneg (Nat.cast_nonneg _) (by omega)
  · choose fs vx hv using L.sur
    obtain ⟨V, hV, -⟩ := PP_singleton_nonempty S.tr 0
    have ac : ∀ q v, L.A.V (r q) (L.cm 1 v) = L.cm q v := fun q v => by
      have e2 := L.A.pv (r q) (L.pt 1 v V)
      rw [(d 1 v _ hV).2.1, (d _ v _ hV).1, (d 1 v _ hV).1, mul_one] at e2
      exact e2.symm
    have e1 : L.X.G.eu = ∑ v, (Nat.card G : ℤ) * (2 * S.gv v - 2 + Nat.card {b // S.vx b = v}) := by
      rw [GenusWeightedGraph.eu, ← Finset.sum_fiberwise Finset.univ (ι := L.X.G.V) vx]
      refine Finset.sum_congr rfl fun v _ => ?_
      rw [← sum_orbit_ncard_stabilizer_eq_card L.A.V (L.cm 1 v) (Finset.univ.filter fun w : L.X.G.V => vx w = v) fun w => ?_, Nat.cast_sum, Finset.sum_mul]
      · refine Finset.sum_congr (Finset.filter_congr_decidable _ _ _) fun w m => ?_
        have := sd (fs w) (vx w)
        rwa [hv w, (Finset.mem_filter.1 m).2] at this
      · rw [Finset.mem_filter_univ]
        refine ⟨fun e => ⟨r (fs w), by rw [ac, ← e]; exact hv w⟩, fun ⟨γ, e⟩ => ?_⟩
        obtain ⟨q, rfl⟩ := ly.1 γ
        exact ((L.eq _ _ _ _).1 ((hv w).trans (e.symm.trans (ac q v)))).1
    have e2 : ∑ v, Nat.card {b // S.vx b = v} = S.k * 2 := by
      rw [← Nat.card_sigma, Nat.card_congr (Equiv.sigmaFiberEquiv S.vx)]; simp
    have e3 := ly.2.2.2.1
    have e4 := ly.2.2.2.2.2.2.2.2.1
    rw [Subgroup.index_ker, MonoidHom.range_eq_top.2 ly.1, Subgroup.card_top] at e3
    have g1 : 1 ≤ g := by
      rcases g with _ | g
      · simp [e3] at e4
      · omega
    have e5 := S.cnt
    zify [g1] at e2 e3 e5
    rw [e1, ← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, e2, e3, eq_sub_of_add_eq e5]
    simp; ring
  · exact Finset.coe_nonempty.1 (L.bb ▸ S.fin.2)
  · obtain ⟨f, v, V, P, a, o', e, e'⟩ := pz ⟨w, P0⟩
    cases e'
    have hV := (d f v V a).2.2.2.2.1.1 (e ▸ o)
    obtain ⟨-, -, c1, ⟨u, hu⟩, c2⟩ := (ka p S.X _ (L.em f v)).2.2.2.2.2.2 V P a o'
    have c3 := (kc p S.X _ (L.em f v) (Qb p)⟮S.t⟯ V _ _ (by rw [L.tx]; exact IntermediateField.mem_adjoin_simple_self _ _) (fun z m => hs f v (tM v m)) a (uniformizer_sub_value_of_transcendental S.tr a hV.2.1) ((c2 u).1.1 hu)).2
    rw [Subgroup.relIndex_eq_one.2 fun s (s1 : s ∈ S.X.PointwiseFixingSubgroup ((Qb p)⟮S.t⟯ : IntermediateField _ _) ⊓ MulAction.stabilizer _ V) => (mem_Fx_iff_forall_apply_eq (S := Set.range (L.em f v))).2 fun z hz => by
      have m := S.et v V hV s (mem_Fx_insert_Cs_iff.2 ⟨mem_Fx_iff_forall_apply_eq.1 s1.1 _ (IntermediateField.mem_adjoin_simple_self _ _), fun c => mem_Fx_iff_forall_apply_eq.1 s1.1 _ (IntermediateField.algebraMap_mem _ c)⟩) s1.2
      exact (L.rng f v z).1 hz s ⟨m, by rw [(kb v).2.2.1 V a (fun k => hV.2.2 ((kb v).2.2.2.1 V k).2.2) s m s1.2]; exact one_mem _⟩, pow_one, c_eq_algebraMap₂, ← (xe f v V P a o' hV.2.1).2,
      ← (L.em f v).commutes, ← L.tx f v, ← map_sub] at c3
    rw [CoordinatisedFunctionField.e, if_pos o.1]
    exact ord_eq_of_val P hu (by rw [zpow_one]; exact le_antisymm ((c1 _ _).2 c3.le) ((c1 _ _).2 c3.ge))
  · obtain ⟨f, v, V, P, a, o, e, e'⟩ := pz (L.X.nd η)
    have hV := (kb v).2.2.2.1 V ((d f v V a).2.2.2.1.1 ⟨η, e'.trans e.symm⟩)
    have := xe f v V P a o hV.2.1
    rw [e']
    exact ⟨_, Finset.mem_coe.1 (L.bb ▸ hV.2.2), by rw [CoordinatisedFunctionField.xp, if_pos this.1, this.2]⟩
  · have := Fintype.card_le_of_surjective (fun a : Fin (S.r + 1) × G => L.cm (Function.surjInv ly.1 a.2) a.1) fun w => by
      obtain ⟨f, v, rfl⟩ := L.sur w
      exact ⟨(v, r f), cg _ _ _ (Function.surjInv_eq _ _)⟩
    rw [Fintype.card_prod, Fintype.card_fin, ← Nat.card_eq_fintype_card (α := G)] at this
    exact this.trans (Nat.mul_le_mul_right _ (Nat.succ_le_succ hn.1))
  · have := hn.2.1
    rw [L.bb, Set.ncard_coe_finset] at this
    exact (this.trans n.le_succ).trans (Nat.le_mul_of_pos_right _ Nat.card_pos)
  · obtain ⟨f, v, rfl⟩ := L.sur w
    obtain ⟨N, e, H, -, -, r0, -, -, hH⟩ := (kb v).2.2.2.2
    have e1 : (L.em f v).fieldRange = e.fieldRange := SetLike.ext fun z => (L.rng f v z).trans (r0 z).symm
    rw [← (ka p S.X _ (L.em f v)).2.2.2.2.2.1, L.tx, ← IntermediateField.relfinrank_mul_relfinrank (tM v) (hs f v), e1, hH]
    exact Nat.mul_le_mul ((hn.2.2 v).trans n.le_succ) H.card_le_card_group
end ProPGrothendieck.NodalCurveReduction
