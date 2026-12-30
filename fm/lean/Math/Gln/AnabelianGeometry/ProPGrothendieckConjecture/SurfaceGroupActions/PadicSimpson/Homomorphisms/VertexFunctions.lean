import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.PadicSimpson.Homomorphisms.VertexCoboundary
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.PadicSimpson.FixedRing.BoundedUnramified

noncomputable section
namespace ProPGrothendieck.PadicSimpsonCocycles
open NormedSpace IntermediateField Filter ProPGrothendieck.SenTheoryCharts ProPGrothendieck.SeriesGrowthTranscendence
open scoped Pointwise
section
variable {p : ℕ} [Fact p.Prime] {Q : Type} [Group Q] [TopologicalSpace Q] [IsTopologicalGroup Q] [CompactSpace Q] [TotallyDisconnectedSpace Q] {g : ℕ} (S : NodalCurveWithGroup p Q g) (v : Fin (S.r + 1))

theorem eventually_mem_subgroup_of_projection_near_one (ev : PlaceValuesAndConjugacy) (hp : p ≠ 2) (N : Subgroup (S.X.PointwiseFixingSubgroup (S.M v))) (hN : ∃ T : Set S.X.Ω, T.Finite ∧ (S.X.PointwiseFixingSubgroup T).subgroupOf _ ≤ N) (hk : ∀ s : S.X.PointwiseFixingSubgroup (S.M v), S.π v s = 1 → s ∈ N) :
    ∀ᶠ u in nhds (1 : Q), ∀ s : S.X.PointwiseFixingSubgroup (S.M v), S.π v s = u → s ∈ N := by
  let F : IntermediateField ℚ_[p] S.X.Ω := (S.M v).restrictScalars ℚ_[p]
  have := isGalois_intermediateField_of_mem ev hp S.tr (F := F) (S.curveCondition v).1
  let i : (S.X.Ω ≃ₐ[F] S.X.Ω) ≃* S.X.PointwiseFixingSubgroup (S.M v) := galEquivFixingSubgroup F
  let φ : (S.X.Ω ≃ₐ[F] S.X.Ω) →* Q := (vertexHom S v).comp i.toMonoidHom
  have hφ : Continuous φ := by
    refine continuous_of_tendsto_nhds_one φ fun U hU => ?_
    obtain ⟨W, a1, a2, a3⟩ := mem_nhds_iff.1 hU
    obtain ⟨H, hH⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one a2 a3
    obtain ⟨T, b1, b2⟩ := S.con v H.toOpenSubgroup
    rw [Filter.mem_map]
    refine mem_of_superset ((isOpen_setOf_fixes_of_finite (F := F) b1).mem_nhds fun _ _ => rfl) fun s hs => a1 (hH (b2 (i s).1 ?_))
    rw [Fx_union_eq_inf]
    exact ⟨mem_pointwiseFixer_iff.2 hs, (i s).2⟩
  obtain ⟨T, b1, b2⟩ := hN
  have ho : IsOpen (N.comap i.toMonoidHom : Set (S.X.Ω ≃ₐ[F] S.X.Ω)) :=
    Subgroup.isOpen_of_mem_nhds _ (g := 1) (mem_of_superset ((isOpen_setOf_fixes_of_finite (F := F) b1).mem_nhds fun _ _ => rfl) fun s hs => b2 (mem_pointwiseFixer_iff.2 hs))
  have hc := (ho.isClosed_compl.isCompact.image hφ).isClosed.isOpen_compl
  refine mem_of_superset (hc.mem_nhds ?_) fun u hu s hs => by_contra fun h => hu ⟨i.symm s, ?_, ?_⟩
  · rintro ⟨s, h1, h2⟩
    exact h1 (hk _ h2)
  · simpa using h
  · rw [← hs]; exact congrArg (vertexHom S v) (i.apply_symm_apply s)

theorem eventually_norm_le_of_projection_near_one (ev : PlaceValuesAndConjugacy) (hp : p ≠ 2) (hq : ∀ U : OpenSubgroup Q, ∃ e, U.toSubgroup.index = p ^ e) (O : OpenNormalSubgroup Q) (l : Q → S.X.Au → ℂ_[p]) (η : ℝ)
    (h : ∀ f, (∀ δ > 0, AutomorphismCondition S.X fun s => ‖l f s‖ ≤ δ) ∧ ∀ s ∈ S.J O.toSubgroup v, ‖l f s‖ ≤ η ∧ (∀ s' ∈ S.J O.toSubgroup v, l f (s * s') = l f s + l f s') ∧
      (∀ o ∈ O.toSubgroup, l (o * f) s = l f s) ∧ (∀ a ∈ S.X.PointwiseFixingSubgroup (S.M v), l (f * S.π v a) s = l f (a * s * a⁻¹)) ∧ ∀ V, IsPlaceTrivialOnConstants ℚ_[p] V → s • V = V → S.IsMarkedPlaceAtVertex v V ∨ l f s = 0) (δ : ℝ) (hδ : 0 < δ) :
    ∀ᶠ u in nhds (1 : Q), ∀ s ∈ S.X.PointwiseFixingSubgroup (S.M v), S.π v s = u → ∀ f, ‖l f s‖ ≤ δ := by
  let J : Subgroup (S.X.PointwiseFixingSubgroup (S.M v)) := O.toSubgroup.comap (vertexHom S v)
  have hJ : ∀ s ∈ J, s.1 ∈ S.J O.toSubgroup v := fun s hs => ⟨s.2, hs⟩
  let L : Q → J →* Multiplicative ℂ_[p] := fun f => MonoidHom.mk' (fun s => .ofAdd (l f s.1.1)) fun s s' => congrArg Multiplicative.ofAdd (((h f).2 _ (hJ _ s.2)).2.1 _ (hJ _ s'.2))
  let N : Subgroup (S.X.PointwiseFixingSubgroup (S.M v)) :=
    { carrier := {s | s ∈ J ∧ ∀ f, ‖l f s‖ ≤ δ}
      one_mem' := ⟨one_mem _, fun f => by
        have : l f 1 = 0 := congrArg Multiplicative.toAdd (map_one (L f))
        simp [this, hδ.le]⟩
      mul_mem' := fun {a b} ha hb => ⟨mul_mem ha.1 hb.1, fun f => by
        rw [Subgroup.coe_mul, ((h f).2 _ (hJ _ ha.1)).2.1 _ (hJ _ hb.1)]
        exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le (ha.2 f) (hb.2 f))⟩
      inv_mem' := fun {a} ha => ⟨inv_mem ha.1, fun f => by
        have : l f a⁻¹.1 = -l f a := congrArg Multiplicative.toAdd (map_inv (L f) ⟨a, ha.1⟩)
        rw [this, norm_neg]; exact ha.2 f⟩ }
  have nJ : J.Normal := O.isNormal'.comap _
  have nN : N.Normal := ⟨fun a ha b => ⟨nJ.conj_mem a ha.1 b, fun f => by
    have := ((h f).2 _ (hJ _ ha.1)).2.2.2.1 b b.2
    exact (congrArg norm this).symm.trans_le (ha.2 _)⟩⟩
  have hN : ∃ T : Set S.X.Ω, T.Finite ∧ (S.X.PointwiseFixingSubgroup T).subgroupOf _ ≤ N := by
    obtain ⟨T, b1, b2⟩ := S.con v O.toOpenSubgroup
    choose U c1 c2 using fun f => (h f).1 δ hδ
    have : Finite (Q ⧸ O.toSubgroup) := Subgroup.quotient_finite_of_isOpen _ O.toOpenSubgroup.isOpen
    refine ⟨T ∪ ⋃ q : Q ⧸ O.toSubgroup, U q.out, b1.union (Set.finite_iUnion fun _ => c1 _), fun s hs => ?_⟩
    rw [Subgroup.mem_subgroupOf, Fx_union_eq_inf, Fx_iUnion_eq_iInf] at hs
    have m1 : s ∈ J := b2 s.1 (by rw [Fx_union_eq_inf]; exact ⟨hs.1, s.2⟩)
    refine ⟨m1, fun f => ?_⟩
    obtain ⟨o, ho⟩ := QuotientGroup.mk_out_eq_mul O.toSubgroup f
    have := c2 _ s.1 (by
      rw [Fx_union_eq_inf]
      exact ⟨Subgroup.mem_iInf.1 hs.2 (f : Q ⧸ O.toSubgroup), mem_Fx_Cs_iff.2 fun a => mem_pointwiseFixer_iff.1 s.2 _ ((S.M v).algebraMap_mem a)⟩)
    rwa [ho, show f * o = f * o * f⁻¹ * f by group, ((h f).2 _ (hJ _ m1)).2.2.1 _ (O.isNormal'.conj_mem _ o.2 f)] at this
  have hi : ∃ j, N.index = p ^ j := by
    obtain ⟨T, b1, b2⟩ := hN
    have := finiteIndex_Fx_subgroupOf ev hp S.tr (J := S.X.PointwiseFixingSubgroup (S.M v)) (pointwiseFixer_antitone (Set.singleton_subset_iff.2 (S.curveCondition v).1)) b1
    have : N.FiniteIndex := Subgroup.finiteIndex_of_le b2
    refine IsPGroup.exists_card_eq (G := _ ⧸ N) fun q => ?_
    obtain ⟨s, rfl⟩ := QuotientGroup.mk_surjective q
    obtain ⟨e, he⟩ := hq O.toOpenSubgroup
    have := O.isNormal'
    have m1 : s ^ p ^ e ∈ J := by
      change vertexHom S v _ ∈ O.toSubgroup
      rw [map_pow, ← he]; exact Subgroup.pow_index_mem _ _
    have p1 : (1 : ℝ) < p := Nat.one_lt_cast.2 (Fact.out : p.Prime).one_lt
    obtain ⟨k, hk⟩ := pow_unbounded_of_one_lt (η / δ) p1
    refine ⟨e + k, ?_⟩
    rw [← QuotientGroup.mk_pow, QuotientGroup.eq_one_iff, pow_add, pow_mul]
    refine ⟨pow_mem m1 _, fun f => ?_⟩
    have e1 : l f ((s ^ p ^ e) ^ p ^ k).1 = p ^ k • l f (s ^ p ^ e).1 := congrArg Multiplicative.toAdd (map_pow (L f) ⟨_, m1⟩ (p ^ k))
    have e2 : ∀ (k : ℕ) (a : ℂ_[p]), ‖p ^ k • a‖ * p ^ k = ‖a‖ := fun k a => by
      induction k with
      | zero => simp
      | succ k ih => rw [pow_succ', mul_smul, pow_succ', ← mul_assoc, norm_prime_nsmul_mul_prime, ih]
    have e3 := ((h f).2 _ (hJ _ m1)).1
    rw [← e2 k, ← e1] at e3
    rw [div_lt_iff₀ hδ, mul_comm] at hk
    exact le_of_mul_le_mul_right (e3.trans hk.le) (by positivity)
  refine (eventually_mem_subgroup_of_projection_near_one S v ev hp N hN fun s hs => (S.ker v s).1 hs N nN hN hi fun V hV hm s hs => ?_).mono fun u hu s hs e => (hu ⟨s, hs⟩ e).2
  have m1 : s ∈ J := by
    change S.π v s ∈ O.toSubgroup
    rw [(S.ker v s).2 fun _ _ _ _ k => k V hV hm s hs]; exact one_mem _
  refine ⟨m1, fun f => ?_⟩
  obtain ⟨b, hb, a, ha, e⟩ | k := ((h f).2 _ (hJ _ m1)).2.2.2.2 V hV hs
  · exact (hm b hb a ha e).elim
  · simp [k, hδ.le]
end

theorem secondAuxiliaryReduction_of_graphClassSubspace (ev : PlaceValuesAndConjugacy) (mg : SurfaceActionWeightCriterion.LayerMayerVietoris) (iy : InertiaAtMarkedPoints) (hm : HomomorphismsWithGivenValues) (hw : LayerGenusFormula₂) (kb : GraphClassSubspace) : SecondAuxiliaryReduction := by
  intro p _ _ hp
  obtain ⟨_, iy⟩ := iy p hp
  obtain ⟨_, hm⟩ := hm p hp
  obtain ⟨_, hw⟩ := hw p hp
  obtain ⟨_, kb⟩ := kb p hp
  refine ⟨0, fun Q _ _ _ _ _ g h S O x hq hs hh => ⟨fun l η hη h1 h2 => ?_, ?_⟩⟩
  swap
  · obtain ⟨n, m, f, v, f', e, γ, L, a1, a2, a3, a4⟩ := hw Q g h S O x hq hs hh
    obtain ⟨K, b1, b2⟩ := kb Q g h S O x hq hs hh n m f v f' e a1 a2
    exact ⟨n, f, v, γ, L, K, a3, a1, b1, by omega⟩
  replace iy := iy Q g h S O x hq hs hh
  obtain ⟨m1, m2, -⟩ := hm Q g h S O x hq hs hh
  have sm := fun v => eventually_norm_le_of_projection_near_one S v ev hp hq O (fun f => l f v) η fun f => h1 f v
  have inv : ∀ v, ∀ s ∈ S.X.PointwiseFixingSubgroup (S.M v), S.π v s⁻¹ = (S.π v s)⁻¹ := fun v s hs => map_inv (vertexHom S v) ⟨s, hs⟩
  have sub : ∀ f v, ∀ s ∈ S.J O.toSubgroup v, ∀ s' ∈ S.J O.toSubgroup v, S.π v (s⁻¹ * s') = (S.π v s)⁻¹ * S.π v s' ∧ l f v (s⁻¹ * s') = l f v s' - l f v s := fun f v s a s' b => by
    have e : S.π v (s⁻¹ * s') = (S.π v s)⁻¹ * S.π v s' := by rw [S.mul v _ (inv_mem a.1) _ b.1, inv v s a.1]
    have := ((h1 f v).2 s a).2.1 (s⁻¹ * s') ⟨mul_mem (inv_mem a.1) b.1, e ▸ mul_mem (inv_mem a.2) b.2⟩
    rw [mul_inv_cancel_left] at this
    exact ⟨e, by rw [this]; ring⟩
  have ds : ∀ f v, ∃ k : Q → ℂ_[p], ∀ s ∈ S.J O.toSubgroup v, k (S.π v s) = l f v s := fun f v => by
    refine ⟨fun u => l f v (Function.invFunOn (S.π v) (S.J O.toSubgroup v) u), fun s hs => ?_⟩
    obtain ⟨a, b⟩ := Function.invFunOn_pos (f := S.π v) ⟨s, hs, rfl⟩
    obtain ⟨c, d⟩ := sub f v s hs _ a
    rw [b, inv_mul_cancel] at c
    rw [← sub_eq_zero, ← d, ← norm_le_zero_iff]
    exact le_of_forall_pos_le_add fun δ hδ => by simpa using (sm v δ hδ).self_of_nhds _ (mul_mem (inv_mem hs.1) a.1) c f
  choose k hk using ds
  refine Exists.elim (mg p Q g S ℂ_[p] η hp hq (fun a => (norm_prime_nsmul_mul_prime p a).le) hη O k _ (fun _ => rfl) (fun f v => ⟨?_, ?_⟩) (fun f i a ha => ?_)) fun μ ⟨c1, c2, c3⟩ => ?_
  rotate_right
  · refine ⟨μ ∘ fun i => x i, (pi_norm_le_iff_of_nonneg hη).2 fun i => (c2 _ (x i).2).1, fun f v s hs => ?_⟩
    rw [(m2 1 _ 1 μ (m1 _).1 (zc_one_iff_continuousOn_additive.2 ⟨c1, fun a ha => (c2 a ha).2⟩) rfl (m1 _).2.1 _ ((conj_mem_subgroup_iff O f).2 hs.2)).2, c3 f v _ ⟨⟨s, hs.1, rfl⟩, hs.2⟩, hk f v s hs]
  · rintro _ ⟨⟨s, a, rfl⟩, b⟩
    refine Metric.nhds_basis_closedBall.tendsto_right_iff.2 fun δ hδ => eventually_nhdsWithin_iff.2 ?_
    have t : Tendsto (fun u => (S.π v s)⁻¹ * u) (nhds (S.π v s)) (nhds 1) := (continuous_const_mul _).tendsto' _ _ (inv_mul_cancel _)
    refine (t.eventually (sm v δ hδ)).mono ?_
    rintro _ hu ⟨⟨s', a', rfl⟩, b'⟩
    obtain ⟨c, d⟩ := sub f v s ⟨a, b⟩ s' ⟨a', b'⟩
    rw [mem_closedBall_iff_norm, hk f v s ⟨a, b⟩, hk f v s' ⟨a', b'⟩, ← d]
    exact hu _ (mul_mem (inv_mem a) a') c f
  · rintro _ ⟨⟨s, a, rfl⟩, b⟩
    obtain ⟨d1, d2, -, -⟩ := (h1 f v).2 s ⟨a, b⟩
    refine ⟨by rwa [hk f v s ⟨a, b⟩], ?_, ?_⟩
    · rintro _ ⟨⟨s', a', rfl⟩, b'⟩
      have e := S.mul v s a s' a'
      rw [← e, hk f v s ⟨a, b⟩, hk f v s' ⟨a', b'⟩, hk f v _ ⟨mul_mem a a', e ▸ mul_mem b b'⟩, d2 _ ⟨a', b'⟩]
    · rintro o ho _ ⟨s', a', rfl⟩
      have e : S.π v (s' * s * s'⁻¹) = S.π v s' * S.π v s * (S.π v s')⁻¹ := by rw [S.mul v _ (mul_mem a' a) _ (inv_mem a'), S.mul v _ a' _ a, inv v _ a']
      rw [← e, hk _ v s ⟨a, b⟩, hk f v _ ⟨mul_mem (mul_mem a' a) (inv_mem a'), e ▸ (conj_mem_subgroup_iff O _).2 b⟩, mul_assoc o, ((h1 _ v).2 s ⟨a, b⟩).2.2.1 o ho, ((h1 _ v).2 s ⟨a, b⟩).2.2.2.1 s' a']
  · obtain ⟨s', a1, a2, a3⟩ := (iy (i, true)).2.1 a
    obtain ⟨s, b1, b2, b3⟩ := (iy (i, false)).2.1 a
    have e := eq_inv_of_mul_eq_one_left (S.edge i a)
    have n1 : s' ∈ S.J O.toSubgroup _ := ⟨a1, a3 ▸ ha⟩
    have n2 : s ∈ S.J O.toSubgroup _ := ⟨b1, b3 ▸ (conj_mem_subgroup_iff O (S.τ i)).1 (e ▸ inv_mem ha)⟩
    have n0 : (1 : S.X.Au) ∈ S.J O.toSubgroup (S.vx (i, true)) := ⟨one_mem _, (show S.π _ 1 = 1 from map_one (vertexHom S _)) ▸ one_mem _⟩
    have l1 := (sub f _ 1 n0 1 n0).2
    have l2 := (sub f _ s' n1 1 n0).2
    simp only [inv_one, mul_one, sub_self] at l1 l2
    rw [← a3, ← b3, hk _ _ s n2, hk _ _ s' n1, h2 f i s n2 s'⁻¹ ⟨inv_mem a1, inv _ _ a1 ▸ inv_mem n1.2⟩ b2 (by rw [inv _ _ a1, a3, b3, e]) (inv_smul_eq_iff.2 a2.symm), l2, l1]
    ring

theorem lp_mv' : W0 → SurfaceActionWeightCriterion.LayerMayerVietoris → InertiaAtMarkedPoints → HomomorphismsWithGivenValues → LayerRepresentations → LayerGenusFormula₂ → GraphClassSubspace → SecondAuxiliaryReduction := fun w a b c _ => secondAuxiliaryReduction_of_graphClassSubspace w.ev a b c
end ProPGrothendieck.PadicSimpsonCocycles
