import Gln.AnabelianGeometry.ReciprocityLaw.Degeneration.DualGraphs.Defs
import Gln.AnabelianGeometry.ReciprocityLaw.Layers.Existence

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.AnabelianReciprocityLaw.Degeneration.Levels
open NumberField Filter Topology Matrix Layers.Classes Layers.Existence

section groups
variable {G B : Type} [Group G] {U U' D H : Subgroup G} {S S' : Set G} {g x : G} {n : ℕ}

theorem conj_mem_conjugates {I : B → Subgroup G} (hg : g ∈ D) (hx : x ∈ conjugates D I) :
    g * x * g⁻¹ ∈ conjugates D I := by
  obtain ⟨b, d, hd, h⟩ := hx
  exact ⟨b, g * d, mul_mem hg hd, by simpa [mul_assoc] using h⟩

theorem conj_mem_iff (hU : U.Normal) : g * x * g⁻¹ ∈ U ↔ x ∈ U := by
  rw [hU.mem_comm_iff, inv_mul_cancel_left]

variable [TopologicalSpace G]

section homs
variable {A : Type} [CommRing A] [TopologicalSpace A] [IsTopologicalRing A] {f : G → A}

theorem homs_antitone (h : S ⊆ S') : homs A U S' ≤ homs A U S :=
  fun _ hf => ⟨hf.1, hf.2.1, hf.2.2.1, fun x hx => hf.2.2.2 x (h hx)⟩

theorem apply_one (hf : f ∈ homs A U S) : f 1 = 0 := by
  simpa using hf.2.1 1 U.one_mem 1 U.one_mem

theorem apply_inv (hf : f ∈ homs A U S) (hx : x ∈ U) : f x⁻¹ = -f x := by
  rw [eq_neg_iff_add_eq_zero, ← hf.2.1 _ (inv_mem hx) _ hx, inv_mul_cancel, apply_one hf]

theorem apply_pow (hf : f ∈ homs A U S) (hx : x ∈ U) (n : ℕ) : f (x ^ n) = n * f x := by
  induction n with
  | zero => simpa using apply_one hf
  | succ n h => rw [pow_succ, hf.2.1 _ (pow_mem hx n) _ hx, h, Nat.cast_succ, add_one_mul]

theorem indicator_mem_homs (hf : f ∈ homs A U S) (h : U' ≤ U) :
    (U' : Set G).indicator f ∈ homs A U' S :=
  ⟨(hf.1.mono h).congr Set.eqOn_indicator,
    fun x hx y hy => by simp [hx, hy, mul_mem hx hy, hf.2.1 x (h hx) y (h hy)],
    fun x hx => by simp [hx], fun x hx => by simp [hf.2.2.2 x hx]⟩

theorem comp_conj_mem_homs [IsTopologicalGroup G] (hU : U.Normal) (hf : f ∈ homs A U S)
    (hS : ∀ x ∈ S, g * x * g⁻¹ ∈ S) : f ∘ MulAut.conj g ∈ homs A U S :=
  ⟨hf.1.comp (IsTopologicalGroup.continuous_conj g).continuousOn fun x hx => hU.conj_mem x hx g,
    fun x hx y hy => (congrArg f (map_mul _ x y)).trans
      (hf.2.1 _ (hU.conj_mem x hx g) _ (hU.conj_mem y hy g)),
    fun _ hx => hf.2.2.1 _ (mt (conj_mem_iff hU).1 hx), fun x hx => hf.2.2.2 _ (hS x hx)⟩

end homs

theorem isOpenIn_refl (D : Subgroup G) : IsOpenIn D D := ⟨le_rfl, by simp⟩

variable [IsTopologicalGroup G]

theorem isOpenIn_iff : IsOpenIn U D ↔ U ≤ D ∧ ∀ᶠ x in 𝓝 1, x ∈ D → x ∈ U := by
  have key : (U.subgroupOf D : Set D) ∈ 𝓝 1 ↔ ∀ᶠ x in 𝓝 1, x ∈ D → x ∈ U :=
    (eventually_nhds_subtype_iff (D : Set G) (1 : D) (· ∈ U)).trans eventually_nhdsWithin_iff
  exact ⟨fun h => ⟨h.le, key.1 (h.isOpen.mem_nhds (one_mem _))⟩,
    fun h => ⟨h.1, Subgroup.isOpen_of_mem_nhds _ (key.2 h.2)⟩⟩

theorem isOpenIn_trans (h' : IsOpenIn U' U) (h : IsOpenIn U D) : IsOpenIn U' D := by
  rw [isOpenIn_iff] at *
  exact ⟨h'.1.trans h.1, (h'.2.and h.2).mono fun _ hx => hx.1 ∘ hx.2⟩

theorem isClosed_of_isOpenIn (h : IsOpenIn U D) (hD : IsClosed (D : Set G)) :
    IsClosed (U : Set G) := by
  rw [← Subgroup.map_subgroupOf_eq_of_le h.le]
  exact hD.isClosedMap_subtype_val _ ((U.subgroupOf D).isClosed_of_isOpen h.isOpen)

theorem relIndex_ne_zero [CompactSpace G] (h : IsOpenIn U D) (hD : IsClosed (D : Set G)) :
    U.relIndex D ≠ 0 :=
  have : CompactSpace D := isCompact_iff_compactSpace.1 hD.isCompact
  have := Subgroup.quotient_finite_of_isOpen _ h.isOpen
  Subgroup.index_ne_zero_of_finite

def homologyKernel (n : ℕ) (U : Subgroup G) : Subgroup G :=
  (Subgroup.closure ((· ^ n) '' (U : Set G)) ⊔ ⁅U, U⁆).topologicalClosure

theorem isClosed_homologyKernel : IsClosed (homologyKernel n U : Set G) := isClosed_closure

theorem homologyKernel_le_iff (hH : IsClosed (H : Set G)) : homologyKernel n U ≤ H ↔
    (∀ x ∈ U, x ^ n ∈ H) ∧ ∀ x ∈ U, ∀ y ∈ U, x * y * x⁻¹ * y⁻¹ ∈ H :=
  hH.closure_subset_iff.trans <| SetLike.coe_subset_coe.trans <| sup_le_iff.trans <|
    and_congr ((Subgroup.closure_le _).trans Set.image_subset_iff) Subgroup.commutator_le

theorem pow_mem_homologyKernel (hx : x ∈ U) : x ^ n ∈ homologyKernel n U :=
  ((homologyKernel_le_iff isClosed_homologyKernel).1 le_rfl).1 x hx

theorem commutator_mem_homologyKernel (hg : g ∈ U) (hx : x ∈ U) :
    g * x * g⁻¹ * x⁻¹ ∈ homologyKernel n U :=
  ((homologyKernel_le_iff isClosed_homologyKernel).1 le_rfl).2 g hg x hx

theorem homologyKernel_le (hU : IsClosed (U : Set G)) : homologyKernel n U ≤ U :=
  (homologyKernel_le_iff hU).2 ⟨fun _ hx => pow_mem hx n,
    fun _ hx _ hy => mul_mem (mul_mem (mul_mem hx hy) (inv_mem hx)) (inv_mem hy)⟩

theorem homologyKernel_le_comap {α : G →* G} (hα : Continuous α) (h : U ≤ U.comap α) :
    homologyKernel n U ≤ (homologyKernel n U).comap α :=
  (homologyKernel_le_iff (H := (homologyKernel n U).comap α)
    (isClosed_homologyKernel.preimage hα)).2
    ⟨fun x hx => by simpa using pow_mem_homologyKernel (U := U) (h hx),
      fun x hx y hy => by simpa using commutator_mem_homologyKernel (U := U) (h hx) (h hy)⟩

instance normal_homologyKernel [hU : U.Normal] : (homologyKernel n U).Normal :=
  ⟨fun _ hx g => homologyKernel_le_comap (α := (MulAut.conj g).toMonoidHom)
    (IsTopologicalGroup.continuous_conj g) (fun y hy => hU.conj_mem y hy g) hx⟩

theorem squares_eq (U : Subgroup G) : squares U = homologyKernel 2 U := by
  rw [squares, homologyKernel, sup_of_le_left]
  refine Subgroup.commutator_le.2 fun x hx y hy => ?_
  have h (z) (hz : z ∈ U) : z ^ 2 ∈ Subgroup.closure ((· ^ 2) '' (U : Set G)) :=
    Subgroup.subset_closure ⟨z, hz, rfl⟩
  convert mul_mem (mul_mem (h x hx) (h _ (mul_mem (inv_mem hx) hy))) (h _ (inv_mem hy)) using 1
  simp [commutatorElement_def, pow_two, mul_assoc]

instance normal_squares [U.Normal] : (squares U).Normal := squares_eq U ▸ inferInstance

theorem finiteIndex_of_pow_mem (hS : S.Finite) (hd : Dense (Subgroup.closure S : Set G))
    (hH : IsClosed (H : Set G)) (hn : n ≠ 0) (hp : ∀ x, x ^ n ∈ H)
    (hc : ∀ x y, x * y * x⁻¹ * y⁻¹ ∈ H) : H.FiniteIndex := by
  have : H.Normal := ⟨fun x hx g => by simpa using mul_mem (hc g x) hx⟩
  let _ : CommGroup (G ⧸ H) := .mk <| by
    rintro ⟨x⟩ ⟨y⟩
    exact QuotientGroup.eq.2 (by simpa [mul_assoc] using hc y⁻¹ x⁻¹)
  let Q := Subgroup.closure (QuotientGroup.mk' H '' S)
  have := (hS.image (QuotientGroup.mk' H)).to_subtype
  have hQ : (Q : Set (G ⧸ H)).Finite := CommGroup.finite_of_fg_isMulTorsion Q <| by
    rintro ⟨⟨x⟩, _⟩
    exact isOfFinOrder_iff_pow_eq_one.2
      ⟨n, hn.bot_lt, Subtype.ext ((QuotientGroup.eq_one_iff _).2 (hp x))⟩
  have : Finite (G ⧸ H) := Set.finite_univ_iff.1 <| hQ.subset <| by
    rintro ⟨x⟩ -
    exact closure_minimal ((Subgroup.closure_le (Q.comap (QuotientGroup.mk' H))).2
      fun y hy => Subgroup.subset_closure ⟨y, hy, rfl⟩)
      (hQ.isClosed.preimage QuotientGroup.continuous_mk) (hd x)
  exact Subgroup.finiteIndex_of_finite_quotient

end groups

variable {K : Type} [Field K] {X : Extension K} {U : Subgroup X.E}

theorem isOpenIn_geom (Y : X.Level) : IsOpenIn Y.geom X.Δ :=
  isOpenIn_iff.2 ⟨inf_le_right, Eventually.mono Y.R.mem_nhds_one fun _ => And.intro⟩

theorem exists_generators (hX : X.IsHyperbolic) (hU : IsOpenIn U X.Δ) :
    ∃ T : Set U, T.Finite ∧ Dense (Subgroup.closure T : Set U) :=
  let ⟨S, hS⟩ := hX.exists_finset_generating
  exists_finite_dense_of_isOpenEmbedding (Subgroup.inclusion hU.le) (.inclusion hU.le hU.isOpen) S
    (dense_iff_closure_eq.2 (congrArg SetLike.coe hS))

theorem finite_homs (hX : X.IsHyperbolic) (hU : IsOpenIn U X.Δ) (A : Type) [CommRing A]
    [IsNoetherianRing A] [TopologicalSpace A] [IsTopologicalRing A] [T1Space A] (S : Set X.E) :
    Module.Finite A (homs A U S) := by
  obtain ⟨T, hT, hd⟩ := exists_generators hX hU
  have := hT.to_subtype
  refine .of_injective (LinearMap.funLeft A A (fun t : T => t.1.1) ∘ₗ (homs A U S).subtype)
    ((injective_iff_map_eq_zero _).2 fun f h => Subtype.ext (funext fun x => ?_))
  by_cases hx : x ∈ U
  · exact mem_of_dense_closure hd (f := fun y : U => f.1 y)
      (f.2.1.comp_continuous continuous_subtype_val fun y => y.2)
      (fun y z => f.2.2.1 _ y.2 _ z.2) ⊥ isClosed_singleton (fun t ht => congrFun h ⟨t, ht⟩) ⟨x, hx⟩
  · exact f.2.2.2.1 x hx

theorem isOpenIn_homologyKernel (hX : X.IsHyperbolic) (hU : IsOpenIn U X.Δ) {n : ℕ} (hn : n ≠ 0) :
    IsOpenIn (homologyKernel n U) U := by
  obtain ⟨T, hT, hd⟩ := exists_generators hX hU
  have hc : IsClosed ((homologyKernel n U).subgroupOf U : Set U) :=
    isClosed_homologyKernel.preimage continuous_subtype_val
  have := finiteIndex_of_pow_mem hT hd hc hn (fun x => pow_mem_homologyKernel x.2)
    fun x y => commutator_mem_homologyKernel x.2 y.2
  exact ⟨homologyKernel_le (isClosed_of_isOpenIn hU X.isClosed_Δ),
    Subgroup.isOpen_of_isClosed_of_finiteIndex _ hc⟩

theorem exists_relIndex_homologyKernel (hX : X.IsHyperbolic) (hU : IsOpenIn U X.Δ) (p j : ℕ)
    [hp : Fact p.Prime] : ∃ k, (homologyKernel (p ^ j) U).relIndex U = p ^ k := by
  let H := (homologyKernel (p ^ j) U).subgroupOf U
  have : H.Normal := ⟨fun x hx g => by
    simpa using H.mul_mem (x := g * x * g⁻¹ * x⁻¹) (commutator_mem_homologyKernel g.2 x.2) hx⟩
  have : H.FiniteIndex := ⟨relIndex_ne_zero
    (isOpenIn_homologyKernel hX hU (pow_ne_zero j hp.out.ne_zero))
    (isClosed_of_isOpenIn hU X.isClosed_Δ)⟩
  refine (IsPGroup.iff_card (G := U ⧸ H)).1 ?_
  rintro ⟨x⟩
  exact ⟨j, (QuotientGroup.eq_one_iff (x ^ p ^ j)).2 (pow_mem_homologyKernel x.2)⟩

theorem isOpenIn_squares (hX : X.IsHyperbolic) : IsOpenIn (squares X.Δ) X.Δ :=
  squares_eq X.Δ ▸ isOpenIn_homologyKernel hX (isOpenIn_refl _) two_ne_zero

section dual
variable {Y : X.Level} {ℓ : ℕ} [Fact ℓ.Prime] (V : Y.Layer ℓ)

def dualClass : (Fin V.N → ℚ_[ℓ]) →ₗ[ℚ_[ℓ]] X.E → ℚ_[ℓ] where
  toFun c x := c ⬝ᵥ V.cls x
  map_add' _ _ := funext fun _ => add_dotProduct ..
  map_smul' _ _ := funext fun _ => smul_dotProduct ..

theorem dualClass_apply (c) (x : X.E) : dualClass V c x = c ⬝ᵥ V.cls x := rfl

theorem dualClass_mem (c) : dualClass V c ∈ homs ℚ_[ℓ] Y.geom X.cuspidal :=
  ⟨(continuous_const.dotProduct continuous_id).comp_continuousOn V.continuousOn_cls,
    fun x hx y hy => by simp [dualClass_apply, V.cls_mul hx hy],
    fun x hx => by simp [dualClass_apply, cls_of_notMem V hx],
    fun x hx => by simp [dualClass_apply, V.cls_of_cuspidal hx]⟩

theorem dualClass_injective : Function.Injective (dualClass V) := fun _ _ h =>
  (dotProductEquiv _ _).injective (linearMap_ext_cls V fun x _ => congrFun h x)

theorem range_dualClass : LinearMap.range (dualClass V) = homs ℚ_[ℓ] Y.geom X.cuspidal := by
  refine le_antisymm (by rintro _ ⟨c, rfl⟩; exact dualClass_mem V c) fun f hf => ?_
  obtain ⟨c, hc⟩ := V.exists_dotProduct_cls f hf.1 hf.2.1 fun x _ => hf.2.2.2 x
  refine ⟨c, funext fun x => ?_⟩
  by_cases hx : x ∈ Y.geom
  · exact (hc x hx).symm
  · rw [hf.2.2.1 x hx, (dualClass_mem V c).2.2.1 x hx]

def dualEquiv : (Fin V.N → ℚ_[ℓ]) ≃ₗ[ℚ_[ℓ]] homs ℚ_[ℓ] Y.geom X.cuspidal :=
  (LinearEquiv.ofInjective _ (dualClass_injective V)).trans (.ofEq _ _ (range_dualClass V))

theorem coe_dualEquiv (c) : (dualEquiv V c).1 = dualClass V c := rfl

theorem finrank_homs : Module.finrank ℚ_[ℓ] (homs ℚ_[ℓ] Y.geom X.cuspidal) = V.N := by
  simpa using (dualEquiv V).symm.finrank_eq

theorem dualClass_conj (r : Y.R) (c) :
    dualClass V c ∘ MulAut.conj r.1 = dualClass V ((V.ρ (Y.proj r)).valᵀ *ᵥ c) := by
  ext x
  simp [dualClass_apply, V.cls_conj, dotProduct_mulVec, mulVec_transpose]

variable {V} in
theorem dualClass_conj_of_extendsTo {ρ} (h : V.ExtendsTo ρ) (hY : Y.geom.Normal) (e : X.E) (c) :
    dualClass V c ∘ MulAut.conj e = dualClass V ((ρ e).valᵀ *ᵥ c) := by
  ext x
  by_cases hx : x ∈ Y.geom
  · simp [dualClass_apply, h e x hx, dotProduct_mulVec, mulVec_transpose]
  · simp [dualClass_apply, cls_of_notMem V hx, cls_of_notMem V (mt (conj_mem_iff hY).1 hx)]

end dual

variable [NumberField K]

theorem exists_geom_eq (hU : IsOpenIn U X.Δ) : ∃ Y : X.Level, Y.geom = U :=
  let ⟨Y, h⟩ := X.exists_level_geom ⟨_, hU.isOpen⟩
  ⟨Y, le_antisymm (fun x hx => (h ⟨x, hx.2⟩).1 hx.1)
    fun x hx => ⟨(h ⟨x, hU.le hx⟩).2 hx, hU.le hx⟩⟩

theorem exists_normal_level {S : Set X.E} (hS : S ∈ 𝓝 1) :
    ∃ Y : X.Level, Y.R.toSubgroup.Normal ∧ Y.geom.Normal ∧ (Y.R : Set X.E) ⊆ S := by
  obtain ⟨N, hN⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one isOpen_interior
    (mem_interior_iff_mem_nhds.2 hS)
  obtain ⟨Y, hY⟩ := X.exists_level N.toOpenSubgroup
  have : Y.R.toSubgroup.Normal := hY ▸ N.isNormal'
  exact ⟨Y, this, Subgroup.normal_inf_normal _ _, fun _ hx => interior_subset (hN (hY.le hx))⟩

theorem exists_normal_geom_le (hU : IsOpenIn U X.Δ) : ∃ Y : X.Level, Y.geom.Normal ∧ Y.geom ≤ U :=
  let ⟨Y, _, hY, h⟩ := exists_normal_level (isOpenIn_iff.1 hU).2
  ⟨Y, hY, fun _ hx => h hx.1 hx.2⟩

theorem eventually_natCast_notMem {n : ℕ} (hn : n ≠ 0) :
    ∀ᶠ u : Place K in cofinite, (n : 𝓞 K) ∉ u.asIdeal := by
  simpa using Ideal.finite_factors (I := Ideal.span {(n : 𝓞 K)}) (by simpa using hn)

theorem eventually_isTame (hU : IsOpenIn U X.Δ) (hN : U.Normal) (ℓ : ℕ) [hℓ : Fact ℓ.Prime] :
    ∀ᶠ u in cofinite, IsTame X u U ℓ := by
  filter_upwards [eventually_natCast_notMem (relIndex_ne_zero hU X.isClosed_Δ),
    eventually_natCast_notMem hℓ.out.ne_zero] with u h h' using ⟨hU, hN, h, h'⟩

theorem isTame_squares (hX : X.IsHyperbolic) {u : Place K} {ℓ : ℕ} (h : (2 : 𝓞 K) ∉ u.asIdeal)
    (hℓ : (ℓ : 𝓞 K) ∉ u.asIdeal) : IsTame X u (squares X.Δ) ℓ := by
  obtain ⟨k, hk⟩ := exists_relIndex_homologyKernel hX (isOpenIn_refl _) 2 1
  rw [pow_one, ← squares_eq] at hk
  exact ⟨isOpenIn_squares hX, inferInstance,
    fun h' => h (u.isPrime.mem_of_pow_mem k (by simpa [hk] using h')), hℓ⟩

end MainClauses.AnabelianReciprocity.AnabelianReciprocityLaw.Degeneration.Levels
