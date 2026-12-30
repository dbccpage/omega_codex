import Gln.AnabelianGeometry.TeichmullerForms.LGroup.Basic

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.Forms.HyperbolicCurveLGroup
open Function SurfaceGroup

variable {G H P : Type} [Group G] [Group H] [Group P] [TopologicalSpace P]

instance instT2SpaceAutCompletion : T2Space (Aut (Completion G)) := (DFunLike.coe_injective.isEmbedding_induced).t2Space

instance instTotallyDisconnectedSpaceAutCompletion : TotallyDisconnectedSpace (Aut (Completion G)) :=
  ⟨(DFunLike.coe_injective.isEmbedding_induced).isTotallyDisconnected
    (isTotallyDisconnected_of_totallyDisconnectedSpace _)⟩

variable [CompactSpace P]

theorem Aut.exists_quotient {Q : Type} [Group Q] [TopologicalSpace Q] [T2Space Q] (q : P →ₜ* Q)
    (hq : Surjective q) (β : Aut P) (h : ∀ x, q (β x) = 1 ↔ q x = 1) :
    ∃ α : Aut Q, ∀ x, q (β x) = α (q x) := by
  have : CompactSpace Q := hq.compactSpace (map_continuous q)
  obtain ⟨f, hf⟩ : ∃ f : Q →* Q, ∀ x, f (q x) = q (β x) :=
    ⟨q.1.liftOfSurjective hq ⟨q.1.comp β.hom.1, fun x => (h x).2⟩,
      fun x => q.1.liftOfRightInverse_comp_apply ..⟩
  have hc : Continuous f :=
    ((map_continuous q).isClosedMap.isQuotientMap (map_continuous q) hq).continuous_iff.2
      (by simp only [comp_def, hf]; fun_prop)
  refine ⟨.ofBijective ⟨f, hc⟩ (show Bijective f from ⟨?_, ?_⟩), fun x => (hf x).symm⟩
  · exact (injective_iff_map_eq_one f).2 (hq.forall.2 fun x => by simp [hf, h])
  · exact hq.forall.2 fun x => ⟨q (β⁻¹ x), by simp [hf]⟩

variable [IsTopologicalGroup P] [TotallyDisconnectedSpace P]

theorem exists_finite_quotient {U : Set P} (hU : IsOpen U) {x : P} (hx : x ∈ U) :
    ∃ (Q : Type) (_ : Group Q) (_ : Finite Q) (_ : TopologicalSpace Q) (_ : DiscreteTopology Q)
      (q : P →ₜ* Q), Surjective q ∧ ∀ y, q y = q x → y ∈ U := by
  obtain ⟨V, hV⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one
    (hU.preimage (f := (x * ·)) (by fun_prop)) (by simpa using hx)
  exact ⟨P ⧸ V.toSubgroup, inferInstance, inferInstance, inferInstance,
    QuotientGroup.discreteTopology V.isOpen, ⟨QuotientGroup.mk' _, QuotientGroup.continuous_mk⟩,
    QuotientGroup.mk'_surjective _, fun y hy => by simpa using hV (QuotientGroup.eq.1 hy.symm)⟩

theorem mem_of_finite_quotients {S : Set P} (hS : IsClosed S) {x : P}
    (h : ∀ (Q : Type) [Group Q] [Finite Q] [TopologicalSpace Q] [DiscreteTopology Q] (q : P →ₜ* Q),
      Surjective q → q x ∈ q '' S) : x ∈ S := by
  by_contra hx
  obtain ⟨Q, _, _, _, _, q, hq, hU⟩ := exists_finite_quotient hS.isOpen_compl hx
  obtain ⟨y, hy, e⟩ := h Q q hq
  exact hU y e hy

theorem eq_of_finite_quotients {x y : P}
    (h : ∀ (Q : Type) [Group Q] [Finite Q] [TopologicalSpace Q] [DiscreteTopology Q] (q : P →ₜ* Q),
      Surjective q → q x = q y) : x = y :=
  mem_of_finite_quotients (S := {y}) isClosed_singleton fun Q _ _ _ _ q hq => ⟨y, rfl, (h Q q hq).symm⟩

theorem range_lift (f : G →* P) : Set.range (Completion.lift f) = closure (Set.range f) := by
  rw [← Set.image_univ, ← denseRange_η.closure_range,
    ← (map_continuous (Completion.lift f)).isClosedMap.closure_image_eq_of_continuous (map_continuous _),
    ← Set.range_comp]
  simp [comp_def]

theorem mem_closure_zpowers {u x : P} :
    x ∈ (Subgroup.zpowers u).topologicalClosure ↔ ∃ m, power u m = x :=
  (Set.ext_iff.1 (range_lift (zpowersHom P u)) x).symm

theorem totallyDisconnected_quotient (S : Subgroup P) [S.Normal] (hS : IsClosed (S : Set P)) :
    TotallyDisconnectedSpace (P ⧸ S) := by
  suffices TotallySeparatedSpace (P ⧸ S) from inferInstance
  refine totallySeparatedSpace_iff_exists_isClopen.2 (QuotientGroup.mk_surjective.forall.2 fun x y h => ?_)
  obtain ⟨V, hV, hx, hy⟩ := compact_exists_isClopen_in_isOpen
    ((isOpen_ne (x := y)).preimage QuotientGroup.continuous_mk) h
  exact ⟨QuotientGroup.mk '' V, ⟨QuotientGroup.continuous_mk.isClosedMap _ hV.1,
    QuotientGroup.isOpenMap_coe _ hV.2⟩, ⟨x, hx, rfl⟩, fun ⟨z, hz, e⟩ => hy hz e⟩

theorem hat_eq_one_iff {f : G →* H} (hf : Surjective f) {x : Completion G} :
    hat f x = 1 ↔ x ∈ (f.ker.map η).topologicalClosure := by
  refine ⟨fun h => mem_of_finite_quotients (Subgroup.isClosed_topologicalClosure _) fun Q _ _ _ _ q hq => ?_,
    fun h => (f.ker.map η).topologicalClosure_minimal (t := (hat f).ker) ?_
      (isClosed_eq (map_continuous (hat f)) continuous_const) h⟩
  · let r : G →* Q := q.1.comp η
    have := f.normal_ker.map r (denseRange_discrete.1 (hq.denseRange.comp denseRange_η (map_continuous q)))
    have := QuotientGroup.discreteTopology (isOpen_discrete (f.ker.map r : Set Q))
    obtain ⟨s, hs⟩ : ∃ s : H →* Q ⧸ f.ker.map r, ∀ y, s (f y) = q (η y) :=
      ⟨f.liftOfSurjective hf ⟨(QuotientGroup.mk' _).comp r,
        fun y hy => (QuotientGroup.eq_one_iff _).2 ⟨y, hy, rfl⟩⟩, fun y => f.liftOfRightInverse_comp_apply ..⟩
    have e : ∀ y, (q y : Q ⧸ f.ker.map r) = Completion.lift s (hat f y) := Completion.ext (by simp [hs])
    obtain ⟨y, hy, e⟩ := (QuotientGroup.eq_one_iff _).1 ((e x).trans (by rw [h, map_one]))
    exact ⟨η y, subset_closure ⟨y, hy, rfl⟩, e⟩
  · rintro _ ⟨y, hy : f y = 1, rfl⟩
    exact (hat_η f y).trans (by rw [hy, map_one])

variable [Group.FG G]

variable (G) in
theorem Completion.exists_generators (Q : Type) [Group Q] [TopologicalSpace Q] [T2Space Q] :
    ∃ S : Finset G, ∀ f f' : Completion G →ₜ* Q, (∀ x ∈ S, f (η x) = f' (η x)) → ∀ x, f x = f' x := by
  obtain ⟨_, S, -, hS⟩ := Group.fg_iff'.1 ‹Group.FG G›
  exact ⟨S, fun f f' h => Completion.ext fun x =>
    congr($(MonoidHom.eq_of_eqOn_dense hS (f := f.1.comp η) (g := f'.1.comp η) h) x)⟩

theorem Completion.injective_of_surjective (f : Completion G →ₜ* Completion G) (hf : Surjective f) :
    Injective f := fun x y h => eq_of_finite_quotients fun Q _ _ _ _ q _ => by
  obtain ⟨S, hS⟩ := exists_generators G Q
  have : Finite (Completion G →ₜ* Q) := .of_injective (fun f (x : S) => f (η x.1))
    fun f f' e => DFunLike.ext _ _ (hS f f' fun x hx => congrFun e ⟨x, hx⟩)
  obtain ⟨q, rfl⟩ := Finite.surjective_of_injective (f := fun q : Completion G →ₜ* Q => q.comp f)
    (fun q q' e => DFunLike.ext _ _ (hf.forall.2 fun x => DFunLike.congr_fun e x)) q
  exact congrArg q h

theorem Completion.continuous_family {X : Type} [TopologicalSpace X] (f : X → Completion G →ₜ* P)
    (h : ∀ x, Continuous fun s => f s (η x)) : Continuous fun p : X × Completion G => f p.1 p.2 := by
  refine ⟨fun U hU => isOpen_iff_mem_nhds.2 fun p hp => ?_⟩
  obtain ⟨Q, _, _, _, _, q, -, hq⟩ := exists_finite_quotient hU hp
  obtain ⟨S, hS⟩ := exists_generators G Q
  have near {u : X × Completion G → P} (hu : Continuous u) : ∀ᶠ r in nhds p, q (u r) = q (u p) :=
    ((IsLocallyConstant.iff_continuous _).2 ((map_continuous q).comp hu)).eventually_eq p
  filter_upwards [near (map_continuous (f p.1)).snd', S.eventually_all.2 fun x _ => near (h x).fst']
    with r h₁ h₂
  exact hq _ ((hS (q.comp (f r.1)) (q.comp (f p.1)) h₂ r.2).trans h₁)

instance instContinuousEvalAutCompletion : ContinuousEval (Aut (Completion G)) (Completion G) (Completion G) :=
  ⟨Completion.continuous_family Aut.hom fun x => Aut.continuous_apply (η x)⟩

instance instCompactSpaceAutCompletion : CompactSpace (Aut (Completion G)) := by
  let E := {f : G → Completion G | ∀ x y, f (x * y) = f x * f y}
  have : CompactSpace E := isCompact_iff_compactSpace.1 (isClosed_setOfPred_map_mul G (Completion G)).isCompact
  obtain ⟨L, hη⟩ : ∃ L : E → Completion G →ₜ* Completion G, ∀ f x, L f (η x) = f.1 x :=
    ⟨fun f => Completion.lift (.mk' f.1 f.2), fun _ => Completion.lift_η _⟩
  have hL := Completion.continuous_family L fun x =>
    ((continuous_apply x).comp continuous_subtype_val).congr fun f => (hη f x).symm
  let A := ⋂ y, Prod.fst '' {p : E × Completion G | L p.1 p.2 = y}
  have hA (f : E) : f ∈ A ↔ Surjective (L f) := Set.mem_iInter.trans <| forall_congr' fun y =>
    ⟨fun ⟨p, hp, e⟩ => ⟨p.2, e ▸ hp⟩, fun ⟨x, hx⟩ => ⟨(f, x), hx, rfl⟩⟩
  have : CompactSpace A := isCompact_iff_compactSpace.1 (isClosed_iInter fun y =>
    continuous_fst.isClosedMap _ (isClosed_eq hL continuous_const)).isCompact
  refine Surjective.compactSpace (f := fun f : A => Aut.ofBijective (L f)
    ⟨Completion.injective_of_surjective _ ((hA f).1 f.2), (hA f).1 f.2⟩)
    (Aut.continuous_iff.2 fun x => ?_) fun α => ?_
  · change Continuous fun f : A => L f x
    exact (hL.comp₂ continuous_subtype_val (continuous_const (X := A) (y := x)) :)
  let f : E := ⟨fun x => α (η x), fun x y => by simp⟩
  have hf : ∀ x, L f x = α x := Completion.ext (hη f)
  exact ⟨⟨f, (hA f).2 fun y => ⟨α⁻¹ y, by simp [hf]⟩⟩, Aut.ext hf⟩

instance instContinuousMulAutCompletion : ContinuousMul (Aut (Completion G)) :=
  ⟨Aut.continuous_iff.2 fun x => continuous_fst.eval (Aut.continuous_apply x).snd'⟩

instance instIsTopologicalGroupAutCompletion : IsTopologicalGroup (Aut (Completion G)) where
  continuous_inv := continuous_of_isClosed_graph <| by
    simp only [Function.graph, inv_eq_iff_mul_eq_one]
    exact isClosed_eq continuous_mul continuous_const

instance instTotallyDisconnectedSpaceOutCompletion : TotallyDisconnectedSpace (Out (Completion G)) :=
  totallyDisconnected_quotient _ (isCompact_range continuous_innerAut).isClosed

instance instT2SpaceOutCompletion : T2Space (Out (Completion G)) := inferInstance

end MainClauses.AnabelianReciprocity.Forms.HyperbolicCurveLGroup
