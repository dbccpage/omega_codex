import Gln.AnabelianGeometry.ProPGrothendieckConjecture.MarkedGroups.CoreDefs
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.GenusZero.CocycleLifting

noncomputable section
namespace ProPGrothendieck.SurfaceGroupOuterActions.K.Y
open AbsoluteGrothendieck AbsoluteGrothendieck.SecondMomentDistributions Filter
open ProPGrothendieck.MarkedSurfaceGroups (ClosedSurfaceCharacters HasOpenSymplecticImage₂)
open scoped Classical
variable {p : ℕ} [Fact p.Prime] {X : Fr p} (M : FramedMarkedGroup X)
theorem totallyDisconnectedSpace_quotient_of_isClosed {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [TotallyDisconnectedSpace G] (N : Subgroup G) [N.Normal] (c : IsClosed (N : Set G)) :
    TotallyDisconnectedSpace (G ⧸ N) := by
  rw [totallyDisconnectedSpace_iff_connectedComponent_one]
  refine Set.eq_singleton_iff_unique_mem.2 ⟨mem_connectedComponent, fun x hx => ?_⟩
  obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective x
  by_contra h
  obtain ⟨U, hU⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one
    (c.isOpen_compl.preimage (continuous_id.inv.mul (continuous_const (y := g)))) (by simpa using h)
  have ho : IsOpen (U.toSubgroup.map (QuotientGroup.mk' N) : Set (G ⧸ N)) := QuotientGroup.isOpenMap_coe _ U.isOpen
  obtain ⟨u, hu, e⟩ := IsClopen.connectedComponent_subset ⟨Subgroup.isClosed_of_isOpen _ ho, ho⟩ (one_mem _) hx
  exact hU hu (QuotientGroup.eq.1 e)
theorem frame_map_injective₂ : Function.Injective M.f := (injective_iff_map_eq_one _).2 fun y h => by_contra fun n => by
  obtain ⟨N, hN⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one (U := ({y}ᶜ : Set M.B.Q)) isOpen_compl_singleton (Ne.symm n)
  have := Subgroup.quotient_finite_of_isOpen N.toSubgroup N.isOpen
  obtain ⟨m, e⟩ := M.B.pro N.toSubgroup N.isOpen inferInstance
  obtain ⟨t, ⟨t1, t2⟩, -⟩ := X.fr (M.B.Q ⧸ N.toSubgroup) (.of_card e) (Sum.elim (fun c => (M.B.z c : M.B.Q ⧸ N.toSubgroup)) 1 ∘ M.e.symm)
  have a : t (M.f y) = y := DFunLike.congr_fun ((M.B.fr _ (.of_card e) _).unique (y₁ := t.comp M.f) (y₂ := QuotientGroup.mk' N.toSubgroup)
    ⟨t1.comp_continuous M.con.2.1, funext fun c => by
      have := congrFun M.gen.1 c
      simp only [Function.comp] at this
      simpa [this] using congrFun t2 (M.e (.inl c))⟩ ⟨ProSigmaSurfaceGroups.isLocallyConstant_quotient_mk_of_isOpen₈ _ N.isOpen, rfl⟩) y
  exact hN ((QuotientGroup.eq_one_iff y).1 (by rw [← a, h, map_one])) rfl
theorem action_first_loop_eq_character_mul (a s) : M.B.κ (M.φ a) (M.N.v 0 (.ofAdd s)) = M.N.v 0 (.ofAdd (X.χ a * s)) := frame_map_injective₂ M (by
  have h : ∀ s, M.f (M.N.v 0 s) = M.u 0 s := fun s => by simpa [M.gen.2.1] using (M.gen.2.2.1 0 s).symm
  rw [M.auxiliaryFullCondition.1, h, h, (M.lop a 0).1])
section
variable {B : Fr p} (N : FrameMarks B)
instance capKernel_normal : (CapKernel N.x 0).Normal := Subgroup.is_normal_topologicalClosure _
theorem isClosed_capKernel : IsClosed (CapKernel N.x 0 : Set B.Q) := Subgroup.isClosed_topologicalClosure _
theorem mark_succ_mem_capKernel (c : Fin N.n) : N.x c.succ ∈ CapKernel N.x 0 := Subgroup.le_topologicalClosure _ (Subgroup.subset_normalClosure ⟨_, c.succ_ne_zero, rfl⟩)
theorem capKernel_le_of_marks_mem (H : Subgroup B.Q) [H.Normal] (o : IsClosed (H : Set B.Q)) (h : ∀ c : Fin N.n, N.x c.succ ∈ H) : CapKernel N.x 0 ≤ H :=
  Subgroup.topologicalClosure_minimal _ (Subgroup.normalClosure_le_normal (by
    rintro _ ⟨c, hc, rfl⟩
    obtain ⟨c, rfl⟩ := Fin.exists_succ_eq.2 hc
    exact h c)) o
theorem loop_succ_mem_capKernel (c : Fin N.n) (s : ℤ_[p]) : N.v c.succ (.ofAdd s) ∈ CapKernel N.x 0 := by
  refine PadicInt.denseRange_natCast.induction_on s ((isClosed_capKernel N).preimage ((N.con _).comp continuous_ofAdd)) fun m => ?_
  rw [← nsmul_one, ofAdd_nsmul, map_pow]
  exact pow_mem (mark_succ_mem_capKernel N c) m
theorem capKernel_le_comap_action (b : B.E) : CapKernel N.x 0 ≤ (CapKernel N.x 0).comap (B.κ b).toMonoidHom :=
  capKernel_le_of_marks_mem N _ ((isClosed_capKernel N).preimage (B.con.2.2.comp (Continuous.prodMk_right b))) fun c => by
    obtain ⟨q, h⟩ := N.sm b
    obtain ⟨τ, -, h⟩ := h c.succ
    change B.κ b (N.v _ _) ∈ CapKernel N.x 0
    rw [h]
    exact (capKernel_normal N).conj_mem _ (loop_succ_mem_capKernel N c _) _
def cappedGroupAction : B.E →* MulAut (B.Q ⧸ CapKernel N.x 0) := MonoidHom.mk' (fun b => MonoidHom.toMulEquiv (QuotientGroup.map _ _ _ (capKernel_le_comap_action N b)) (QuotientGroup.map _ _ _ (capKernel_le_comap_action N b⁻¹))
  (by ext y; simp) (by ext y; simp)) fun a b => by
    ext y
    obtain ⟨y, rfl⟩ := QuotientGroup.mk_surjective y
    simp
theorem cappedAction_coe (b y) : cappedGroupAction N b (y : B.Q) = (B.κ b y : B.Q) := rfl
theorem capped_commutator_prod_eq_inv_first_mark : rel (fun i => (B.z (N.e (.inl (.inl i))) : B.Q ⧸ CapKernel N.x 0)) (fun i => (B.z (N.e (.inl (.inr i))) : B.Q ⧸ CapKernel N.x 0)) = (N.x 0 : B.Q ⧸ CapKernel N.x 0)⁻¹ := by
  have h := congrArg (QuotientGroup.mk' (CapKernel N.x 0)) N.ms.2.2.1
  have e : ∀ c : Fin N.n, ((N.v c.succ (.ofAdd 1) : B.Q) : B.Q ⧸ CapKernel N.x 0) = 1 := fun c => (QuotientGroup.eq_one_iff _).2 (mark_succ_mem_capKernel N c)
  rw [CuspedSurfaceGroupWeights.rel, map_mul, map_list_prod, map_list_prod, List.map_ofFn, List.map_ofFn, List.ofFn_succ, List.prod_cons] at h
  simp only [Function.comp_def, QuotientGroup.mk'_apply, e, List.ofFn_const, List.prod_replicate, one_pow, mul_one] at h
  exact eq_inv_of_mul_eq_one_left h
end
theorem exists_lift_capKernel_quotient {B : Fr p} (N : FrameMarks B) {P : Type} [Group P] [TopologicalSpace P] [T1Space P] (t : B.Q →* P) (o : Continuous t) (h : ∀ c : Fin N.n, t (N.x c.succ) = 1) :
    ∃ s : B.Q ⧸ CapKernel N.x 0 →* P, Continuous s ∧ ∀ y : B.Q, s y = t y :=
  ⟨QuotientGroup.lift _ t (capKernel_le_of_marks_mem N t.ker (isClosed_singleton.preimage o) h), (QuotientGroup.isQuotientMap_mk _).continuous_iff.2 o, fun _ => rfl⟩
abbrev cappedFrame (hg : 1 ≤ M.N.g) : Fr p :=
  haveI := isClosed_capKernel M.N
  { Q := M.B.Q ⧸ CapKernel M.N.x 0, E := X.E, J := Unit, I := HandleIndex M.N.g, q6 := totallyDisconnectedSpace_quotient_of_isClosed _ (isClosed_capKernel M.N), j3 := {}, i3 := ⟨.inl ⟨0, hg⟩, .inr ⟨0, hg⟩, Sum.inl_ne_inr⟩
    z := fun j => (M.B.z (M.N.e (.inl j)) : M.B.Q), j := 1, κ := (cappedGroupAction M.N).comp M.φ, G := X.G, χ := X.χ, odd := X.odd, geo := X.geo
    pro := fun H o n => by
      rw [← H.index_comap_of_surjective (QuotientGroup.mk'_surjective _)]
      exact M.B.pro _ (o.preimage continuous_quot_mk) inferInstance
    fr := fun P _ _ o α => by
      let : TopologicalSpace P := ⊥
      have : DiscreteTopology P := ⟨rfl⟩
      obtain ⟨t, ⟨t1, t2⟩, t3⟩ := M.B.fr P o (Sum.elim α 1 ∘ M.N.e.symm)
      obtain ⟨s, s1, s2⟩ := exists_lift_capKernel_quotient M.N t t1.continuous fun c => by
        rw [FrameMarks.x, M.N.gen]; simpa using congrFun t2 (M.N.e (.inr c))
      refine ⟨s, ⟨(IsLocallyConstant.iff_continuous _).2 s1, funext fun j => by simpa [s2] using congrFun t2 (M.N.e (.inl j))⟩, fun r ⟨r1, r2⟩ => MonoidHom.ext fun y => ?_⟩
      obtain ⟨y, rfl⟩ := QuotientGroup.mk_surjective y
      rw [s2, ← t3 (r.comp (QuotientGroup.mk' _)) ⟨r1.comp_continuous continuous_quot_mk, funext fun i => ?_⟩]; · rfl
      obtain ⟨j | c, rfl⟩ := M.N.e.surjective i
      · simpa using congrFun r2 j
      · simp [← M.N.gen, (QuotientGroup.eq_one_iff _).2 (mark_succ_mem_capKernel M.N c)]
    con := ⟨continuous_const, X.con.2.1, (IsOpenQuotientMap.id.prodMap QuotientGroup.isOpenQuotientMap_mk).continuous_comp_iff.1
      (continuous_quot_mk.comp (M.B.con.2.2.comp (M.con.2.2.1.prodMap continuous_id)))⟩
    inn := by rw [MonoidHom.range_one]; exact ⟨inferInstance, bot_le⟩
    sm := fun e l o q => by
      obtain ⟨q, rfl⟩ := QuotientGroup.mk_surjective q
      exact M.B.sm (M.φ e) (l.comp (QuotientGroup.mk' _)) (o.comp continuous_quot_mk) q }
theorem cappedFrame_open_image (hg : 1 ≤ M.N.g) : HasOpenSymplecticImage₂ p ((cappedFrame M hg).z ∘ Sum.inl) ((cappedFrame M hg).z ∘ Sum.inr) (fun _ : Fin 1 => 1) (((cappedFrame M hg).κ ·) '' (cappedFrame M hg).G) := by
  obtain ⟨h, -⟩ | ⟨-, ⟨n, h⟩, -⟩ := M.N.mo
  · omega
  refine ⟨n, fun v w h1 h2 => ?_⟩
  obtain ⟨v, rfl⟩ := (QuotientGroup.mk_surjective (s := CapKernel M.N.x 0)).comp_left v
  obtain ⟨w, rfl⟩ := (QuotientGroup.mk_surjective (s := CapKernel M.N.x 0)).comp_left w
  have lf : ∀ l ∈ ClosedSurfaceCharacters p M.N.x, ∃ s ∈ ClosedSurfaceCharacters (Q := M.B.Q ⧸ CapKernel M.N.x 0) p (fun _ : Fin 1 => 1), l = s.comp (QuotientGroup.mk' _) := fun l o =>
    let ⟨s, s1, s2⟩ := exists_lift_capKernel_quotient M.N l o.1 fun c => o.2 _
    ⟨s, ⟨s1, fun _ => map_one s⟩, MonoidHom.ext fun y => (s2 y).symm⟩
  obtain ⟨_, ⟨b, hb, rfl⟩, k⟩ := h v w (fun l o m o' => by
    obtain ⟨s, a, rfl⟩ := lf l o
    obtain ⟨s', a', rfl⟩ := lf m o'
    exact h1 s a s' a') fun l o => by
    obtain ⟨s, a, rfl⟩ := lf l o
    exact h2 s a
  have := M.B.inn.1
  obtain ⟨_, ⟨a, rfl⟩, _, ⟨y, rfl⟩, rfl⟩ := Subgroup.mem_sup_of_normal_right.1 (M.auxiliaryFullCondition.2.2.2.2.1.ge (Subgroup.mem_top b))
  obtain ⟨q, rfl⟩ := M.N.fu.2.1 y
  refine ⟨_, ⟨a, M.auxiliaryFullCondition.2.2.1.ge ((M.B.G.mul_mem_cancel_right (M.B.inn.2 ⟨_, rfl⟩)).1 hb), rfl⟩, fun (l : M.B.Q ⧸ CapKernel M.N.x 0 →* _) o i => ?_⟩
  have k := k (l.comp (QuotientGroup.mk' _)) ⟨o.1.comp continuous_quot_mk, fun c => by
    refine c.cases ?_ fun c => (congrArg l ((QuotientGroup.eq_one_iff _).2 (mark_succ_mem_capKernel M.N c))).trans (map_one l)
    have r := congrArg l (capped_commutator_prod_eq_inv_first_mark M.N)
    rw [rel, map_list_prod, List.map_ofFn, map_inv, List.prod_ofFn, Finset.prod_eq_one fun i _ => by simp [mul_assoc]] at r
    exact inv_eq_one.1 r.symm⟩ i
  simp only [map_mul, MulAut.mul_apply, (M.N.fu.2.2 1 _).2, MulAut.conj_apply, map_inv, mul_inv_cancel_comm] at k
  exact k
theorem cappedGroupAction_holds : CappedFrameExists := fun p _ X M hg =>
  ⟨cappedFrame M hg, ⟨.refl _, ((QuotientGroup.mk' _).comp (M.N.v 0)).comp invMonoidHom,
    ⟨continuous_quot_mk.comp ((M.N.con 0).comp continuous_inv), (map_inv ((QuotientGroup.mk' (CapKernel M.N.x 0)).comp (M.N.v 0)) _).trans (capped_commutator_prod_eq_inv_first_mark M.N).symm, fun a s =>
      congrArg (QuotientGroup.mk (s := CapKernel M.N.x 0)) ((action_first_loop_eq_character_mul M a (-s)).trans (by rw [mul_neg]; rfl))⟩, fun _ _ _ => .one_left _, cappedFrame_open_image M hg⟩,
    .refl _, QuotientGroup.mk' _, continuous_id, continuous_quot_mk, rfl, QuotientGroup.ker_mk' _, fun _ => rfl, fun _ _ => rfl⟩
end ProPGrothendieck.SurfaceGroupOuterActions.K.Y
