import Gln.AnabelianGeometry.CoveringTowers.Profinite.Definitions

set_option autoImplicit false

noncomputable section

namespace MainClauses.AnabelianReciprocity.Tower

open Filter Topology Function

variable {H H' : Type*} [Group H] [TopologicalSpace H] [Group H'] [TopologicalSpace H']
  {M : Type*} [Monoid M] [TopologicalSpace M]

namespace Profinite

def quotientMap (N : Subgroup H) [N.Normal] : H →ₜ* H ⧸ N :=
  ⟨QuotientGroup.mk' N, QuotientGroup.continuous_mk⟩

@[simp]
theorem quotientMap_apply (N : Subgroup H) [N.Normal] (x : H) : quotientMap N x = x := rfl

theorem quotientMap_surjective (N : Subgroup H) [N.Normal] : Surjective (quotientMap N) :=
  QuotientGroup.mk_surjective

theorem ker_quotientMap (N : Subgroup H) [N.Normal] : (quotientMap N).toMonoidHom.ker = N :=
  QuotientGroup.ker_mk' N

def quotientLift (N : Subgroup H) [N.Normal] (f : H →ₜ* M) (h : N ≤ f.toMonoidHom.ker) :
    H ⧸ N →ₜ* M :=
  ⟨QuotientGroup.lift N f.toMonoidHom h,
    (QuotientGroup.isQuotientMap_mk N).continuous_iff.2 f.continuous⟩

@[simp]
theorem quotientLift_mk (N : Subgroup H) [N.Normal] (f : H →ₜ* M) (h : N ≤ f.toMonoidHom.ker)
    (x : H) : quotientLift N f h x = f x := rfl

def subtypeMap (U : Subgroup H) : U →ₜ* H := ⟨U.subtype, continuous_subtype_val⟩

@[simp]
theorem subtypeMap_apply (U : Subgroup H) (x : U) : subtypeMap U x = x := rfl

def restrict (f : H →ₜ* H') {U : Subgroup H} {U' : Subgroup H'} (h : ∀ x ∈ U, f x ∈ U') :
    U →ₜ* U' :=
  ⟨(f.toMonoidHom.comp U.subtype).codRestrict U' fun x => h x x.2,
    (f.continuous.comp continuous_subtype_val).subtype_mk _⟩

@[simp]
theorem coe_restrict_apply (f : H →ₜ* H') {U : Subgroup H} {U' : Subgroup H'}
    (h : ∀ x ∈ U, f x ∈ U') (x : U) : (restrict f h x : H') = f x := rfl

def conjMap [IsTopologicalGroup H] (e : H) : H →ₜ* H :=
  ⟨(MulAut.conj e).toMonoidHom, (by fun_prop : Continuous fun x => e * x * e⁻¹)⟩

@[simp]
theorem conjMap_apply [IsTopologicalGroup H] (e x : H) : conjMap e x = e * x * e⁻¹ := rfl

theorem isClosed_ker [T1Space M] (f : H →ₜ* M) : IsClosed (f.toMonoidHom.ker : Set H) :=
  isClosed_singleton.preimage f.continuous

theorem compactSpace_of_isClosed [CompactSpace H] {U : Subgroup H} (h : IsClosed (U : Set H)) :
    CompactSpace U :=
  isCompact_iff_compactSpace.1 h.isCompact

section Compact

variable [CompactSpace H] [T2Space H'] (f : H →ₜ* H')

theorem isClosed_map {U : Subgroup H} (h : IsClosed (U : Set H)) :
    IsClosed (U.map f.toMonoidHom : Set H') :=
  f.continuous.isClosedMap _ h

theorem map_topologicalClosure [IsTopologicalGroup H] [IsTopologicalGroup H'] (U : Subgroup H) :
    U.topologicalClosure.map f.toMonoidHom = (U.map f.toMonoidHom).topologicalClosure :=
  SetLike.ext' (f.continuous.isClosedMap.closure_image_eq_of_continuous f.continuous _).symm

theorem isQuotientMap_of_surjective (hf : Surjective f) : IsQuotientMap f :=
  f.continuous.isClosedMap.isQuotientMap f.continuous hf

theorem isOpenMap_of_surjective [IsTopologicalGroup H] (hf : Surjective f) : IsOpenMap f :=
  (MonoidHom.isOpenQuotientMap_of_isQuotientMap (isQuotientMap_of_surjective f hf)).isOpenMap

theorem isOpen_of_isOpen_comap (hf : Surjective f) {U : Subgroup H'}
    (h : IsOpen (U.comap f.toMonoidHom : Set H)) : IsOpen (U : Set H') :=
  (isQuotientMap_of_surjective f hf).isOpen_preimage.1 h

def equivOfBijective (hf : Bijective f) : H ≃ₜ* H' where
  toMulEquiv := .ofBijective f hf
  continuous_toFun := f.continuous
  continuous_invFun := Continuous.continuous_symm_of_equiv_compact_to_t2
    (f := (MulEquiv.ofBijective f hf).toEquiv) f.continuous

@[simp]
theorem equivOfBijective_apply (hf : Bijective f) (x : H) : equivOfBijective f hf x = f x := rfl

def quotientEquiv (hf : Surjective f) (N : Subgroup H) [N.Normal] (h : f.toMonoidHom.ker = N) :
    H ⧸ N ≃ₜ* H' :=
  equivOfBijective (quotientLift N f h.ge)
    ⟨(injective_iff_map_eq_one _).2 fun x => QuotientGroup.induction_on x fun x hx =>
      (QuotientGroup.eq_one_iff x).2 (h.le hx), .of_comp (g := QuotientGroup.mk) hf⟩

@[simp]
theorem quotientEquiv_mk (hf : Surjective f) (N : Subgroup H) [N.Normal] (h : f.toMonoidHom.ker = N)
    (x : H) : quotientEquiv f hf N h x = f x := rfl

def descend (hf : Surjective f) (g : H →ₜ* M) (h : f.toMonoidHom.ker ≤ g.toMonoidHom.ker) :
    H' →ₜ* M :=
  (quotientLift _ g h).comp ((quotientEquiv f hf _ rfl).symm : H' →ₜ* H ⧸ f.toMonoidHom.ker)

@[simp]
theorem descend_apply (hf : Surjective f) (g : H →ₜ* M) (h : f.toMonoidHom.ker ≤ g.toMonoidHom.ker)
    (x : H) : descend f hf g h (f x) = g x :=
  congrArg (quotientLift _ g h) ((quotientEquiv f hf _ rfl).symm_apply_apply x)

end Compact

section Open

variable [IsTopologicalGroup H] [CompactSpace H]

theorem finiteIndex_of_isOpen {U : Subgroup H} (h : IsOpen (U : Set H)) : U.FiniteIndex :=
  have := U.quotient_finite_of_isOpen h
  Subgroup.finiteIndex_of_finite_quotient

theorem isOpen_normalCore {U : Subgroup H} (h : IsOpen (U : Set H)) : IsOpen (U.normalCore : Set H) :=
  have := finiteIndex_of_isOpen h
  U.normalCore.isOpen_of_isClosed_of_finiteIndex (U.normalCore_isClosed (U.isClosed_of_isOpen h))

variable [TotallyDisconnectedSpace H]

theorem exists_openNormal_subset {s : Set H} (h : s ∈ 𝓝 1) :
    ∃ N : OpenNormalSubgroup H, (N : Set H) ⊆ s :=
  (ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one isOpen_interior
    (mem_interior_iff_mem_nhds.2 h)).imp fun _ h => h.trans interior_subset

theorem mem_of_forall_mem_sup {U : Subgroup H} (hU : IsClosed (U : Set H)) {x : H}
    (h : ∀ N : OpenNormalSubgroup H, x ∈ U ⊔ N.toSubgroup) : x ∈ U := by
  by_contra hx
  obtain ⟨N, hN⟩ := exists_openNormal_subset
    ((hU.isOpen_compl.preimage (by fun_prop : Continuous fun y : H => x * y⁻¹)).mem_nhds (x := 1)
      (by simpa))
  obtain ⟨u, hu, n, hn, rfl⟩ := Subgroup.mem_sup_of_normal_right.1 (h N)
  exact hN hn (by simpa)

theorem eq_one_of_forall_mem {x : H} (h : ∀ N : OpenNormalSubgroup H, x ∈ N) : x = 1 :=
  mem_of_forall_mem_sup (U := ⊥) isClosed_singleton fun N => Subgroup.mem_sup_right (h N)

theorem totallyDisconnectedSpace_of_surjective [IsTopologicalGroup H'] [T2Space H'] (f : H →ₜ* H')
    (hf : Surjective f) : TotallyDisconnectedSpace H' := by
  refine totallyDisconnectedSpace_iff_connectedComponent_one.2 <|
    Set.eq_singleton_iff_unique_mem.2 ⟨mem_connectedComponent, hf.forall.2 fun x hx => ?_⟩
  refine mem_of_forall_mem_sup (isClosed_ker f) fun N => ?_
  rw [sup_comm, ← Subgroup.comap_map_eq]
  let V : OpenSubgroup H' := ⟨N.toSubgroup.map f.toMonoidHom, isOpenMap_of_surjective f hf _ N.isOpen⟩
  exact V.isClopen.connectedComponent_subset V.one_mem hx

theorem totallyDisconnectedSpace_quotient (N : Subgroup H) [N.Normal] (h : IsClosed (N : Set H)) :
    TotallyDisconnectedSpace (H ⧸ N) :=
  totallyDisconnectedSpace_of_surjective _ (quotientMap_surjective N)

end Open

end Profinite

namespace IsProP

open Tower.Profinite

variable (p : ℕ)

theorem of_surjective [IsProP p H] (f : H →ₜ* H') (hf : Surjective f) : IsProP p H' :=
  ⟨hf.forall.2 fun x => by
    simpa [comp_def] using ((map_continuous f).tendsto 1).comp (tendsto_pow (p := p) x)⟩

theorem of_equiv [IsProP p H] (f : H ≃ₜ* H') : IsProP p H' := of_surjective p (f : H →ₜ* H') f.surjective

theorem of_isInducing [IsProP p H'] (f : H →* H') (hf : IsInducing f) : IsProP p H :=
  ⟨fun x => hf.tendsto_nhds_iff.2 (by simpa [comp_def] using tendsto_pow (p := p) (f x))⟩

instance subgroup [IsProP p H] (U : Subgroup H) : IsProP p U := of_isInducing p U.subtype .subtypeVal

theorem of_le {U P : Subgroup H} [IsProP p P] (h : U ≤ P) : IsProP p U :=
  of_isInducing p (Subgroup.inclusion h) (IsEmbedding.inclusion h).isInducing

instance quotient [IsProP p H] (N : Subgroup H) [N.Normal] : IsProP p (H ⧸ N) :=
  of_surjective p _ (quotientMap_surjective N)

instance prod [IsProP p H] [IsProP p H'] : IsProP p (H × H') :=
  ⟨fun x => (tendsto_pow x.1).prodMk_nhds (tendsto_pow x.2)⟩

instance pi {ι : Type*} (A : ι → Type*) [∀ i, Group (A i)] [∀ i, TopologicalSpace (A i)]
    [∀ i, IsProP p (A i)] : IsProP p (∀ i, A i) :=
  ⟨fun x => tendsto_pi_nhds.2 fun i => tendsto_pow (x i)⟩

instance multiplicative [Fact p.Prime] (A : Type*) [AddCommGroup A] [Module ℤ_[p] A]
    [TopologicalSpace A] [ContinuousSMul ℤ_[p] A] : IsProP p (Multiplicative A) := by
  refine ⟨fun x => ?_⟩
  have h := (tendsto_pow_atTop_nhds_zero_of_norm_lt_one
    ((PadicInt.norm_lt_one_iff_dvd (p : ℤ_[p])).2 dvd_rfl)).smul_const x.toAdd
  simp only [← Nat.cast_pow, Nat.cast_smul_eq_nsmul, zero_smul] at h
  exact h

theorem exists_pow_mem [IsProP p H] {U : Subgroup H} (h : IsOpen (U : Set H)) (x : H) :
    ∃ n, x ^ p ^ n ∈ U :=
  ((tendsto_pow x).eventually_mem (h.mem_nhds U.one_mem)).exists

variable (H) in
theorem isPGroup [IsProP p H] [DiscreteTopology H] : IsPGroup p H :=
  exists_pow_mem p (U := ⊥) (isOpen_discrete _)

theorem isPGroup_quotient [IsProP p H] (N : Subgroup H) [N.Normal] (h : IsOpen (N : Set H)) :
    IsPGroup p (H ⧸ N) :=
  QuotientGroup.mk_surjective.forall.2 fun x =>
    (exists_pow_mem p h x).imp fun _ => (QuotientGroup.eq_one_iff _).2

variable {p} in
theorem of_exists_pow_mem
    (h : ∀ s ∈ 𝓝 (1 : H), ∃ U : Subgroup H, (U : Set H) ⊆ s ∧ ∀ x : H, ∃ n, x ^ p ^ n ∈ U) :
    IsProP p H := by
  refine ⟨fun x => tendsto_atTop'.2 fun s hs => ?_⟩
  obtain ⟨U, hU, h⟩ := h s hs
  refine (h x).imp fun n hn m hm => hU ?_
  obtain ⟨c, hc⟩ := pow_dvd_pow p hm
  rw [hc, pow_mul]
  exact U.pow_mem hn c

variable {p} in
theorem of_isPGroup (h : IsPGroup p H) : IsProP p H :=
  of_exists_pow_mem fun _ hs => ⟨⊥, by simpa using mem_of_mem_nhds hs, h⟩

variable [IsTopologicalGroup H] [CompactSpace H]

theorem exists_index_eq [Fact p.Prime] [IsProP p H] {U : Subgroup H} (h : IsOpen (U : Set H)) :
    ∃ n, U.index = p ^ n := by
  have := U.normalCore.quotient_finite_of_isOpen (isOpen_normalCore h)
  obtain ⟨n, hn⟩ := IsPGroup.iff_card.1 (isPGroup_quotient p _ (isOpen_normalCore h))
  exact ((Nat.dvd_prime_pow Fact.out).1 ((Subgroup.index_dvd_of_le U.normalCore_le).trans hn.dvd)).imp
    fun _ => And.right

variable [TotallyDisconnectedSpace H]

variable {p} in
theorem of_isPGroup_quotient (h : ∀ N : OpenNormalSubgroup H, IsPGroup p (H ⧸ N.toSubgroup)) :
    IsProP p H :=
  of_exists_pow_mem fun _ hs => (exists_openNormal_subset hs).elim fun N hN =>
    ⟨N.toSubgroup, hN, fun x => (h N x).imp fun _ => (QuotientGroup.eq_one_iff _).1⟩

theorem of_ker [T2Space H'] [IsProP p H'] (f : H →ₜ* H') (h : IsProP p f.toMonoidHom.ker) :
    IsProP p H := by
  refine of_isPGroup_quotient fun N => QuotientGroup.mk_surjective.forall.2 fun x => ?_
  let f' : H →ₜ* f.toMonoidHom.range := ⟨f.toMonoidHom.rangeRestrict, f.continuous.subtype_mk _⟩
  obtain ⟨n, y, hy, hxy⟩ := exists_pow_mem p (U := N.toSubgroup.map f'.toMonoidHom)
    (isOpenMap_of_surjective f' f.toMonoidHom.rangeRestrict_surjective _ N.isOpen) (f' x)
  have hxy : f y = f x ^ p ^ n := congrArg Subtype.val hxy
  obtain ⟨m, hm⟩ := exists_pow_mem p (U := N.toSubgroup.subgroupOf f.toMonoidHom.ker)
    (N.isOpen.preimage continuous_subtype_val) ⟨x ^ p ^ n * y⁻¹, by simp [hxy]⟩
  have hm : (((x ^ p ^ n * y⁻¹) ^ p ^ m : H) : H ⧸ N.toSubgroup) = 1 := (QuotientGroup.eq_one_iff _).2 hm
  exact ⟨n + m, by simpa [pow_add, pow_mul, (QuotientGroup.eq_one_iff y).2 hy] using hm⟩

end IsProP

theorem topologicallyGenerates_iff [IsTopologicalGroup H] {S : Set H} :
    TopologicallyGenerates S ↔ (Subgroup.closure S).topologicalClosure = ⊤ := by
  rw [SetLike.ext'_iff]
  exact dense_iff_closure_eq

namespace TopologicallyGenerates

variable {S : Set H}

theorem of_forall_eq_top [IsTopologicalGroup H]
    (h : ∀ U : Subgroup H, IsClosed (U : Set H) → S ⊆ U → U = ⊤) : TopologicallyGenerates S :=
  topologicallyGenerates_iff.2 <|
    h _ (Subgroup.isClosed_topologicalClosure _) (Subgroup.subset_closure.trans subset_closure)

theorem mono (h : TopologicallyGenerates S) {S' : Set H} (hS : S ⊆ S') : TopologicallyGenerates S' :=
  Dense.mono (Subgroup.closure_mono hS) h

theorem mem (h : TopologicallyGenerates S) {U : Subgroup H} (hU : IsClosed (U : Set H)) (hS : S ⊆ U)
    (x : H) : x ∈ U :=
  closure_minimal ((Subgroup.closure_le U).2 hS) hU (h x)

theorem eq_top (h : TopologicallyGenerates S) {U : Subgroup H} (hU : IsClosed (U : Set H))
    (hS : S ⊆ U) : U = ⊤ :=
  U.eq_top_iff'.2 (h.mem hU hS)

theorem image (h : TopologicallyGenerates S) (f : H →ₜ* H') (hf : Surjective f) :
    TopologicallyGenerates (f '' S) :=
  (hf.denseRange.dense_image f.continuous h).mono (MonoidHom.map_closure f.toMonoidHom S).le

theorem range_comp {ι : Type*} {x : ι → H} (h : TopologicallyGenerates (Set.range x)) (f : H →ₜ* H')
    (hf : Surjective f) : TopologicallyGenerates (Set.range fun i => f (x i)) :=
  (h.image f hf).mono (Set.range_comp f x).ge

theorem hom_ext [T2Space M] (h : TopologicallyGenerates S) {f g : H →ₜ* M} (hS : ∀ x ∈ S, f x = g x) :
    f = g :=
  ContinuousMonoidHom.ext <|
    h.mem (U := f.toMonoidHom.eqLocus g.toMonoidHom) (isClosed_eq f.continuous g.continuous) hS

theorem surjective [CompactSpace H'] [T2Space H] (h : TopologicallyGenerates S) (f : H' →ₜ* H)
    (hS : S ⊆ Set.range f) : Surjective f :=
  h.mem (U := f.toMonoidHom.range) (isCompact_range f.continuous).isClosed hS

end TopologicallyGenerates

theorem topologicallyGenerates_single (p : ℕ) [Fact p.Prime] (ι : Type*) [Finite ι] [DecidableEq ι] :
    TopologicallyGenerates (Set.range fun i : ι => Multiplicative.ofAdd (Pi.single i 1 : ι → ℤ_[p])) := by
  have := Fintype.ofFinite ι
  have h : DenseRange fun n : ι → ℕ => Multiplicative.ofAdd fun i => (n i : ℤ_[p]) :=
    DenseRange.piMap fun _ : ι => PadicInt.denseRange_natCast (p := p)
  refine Dense.mono (Set.range_subset_iff.2 fun n => ?_) h
  have : (fun i => (n i : ℤ_[p])) = ∑ i, n i • (Pi.single i 1 : ι → ℤ_[p]) := by
    ext; simp [Pi.single_apply]
  rw [this, ofAdd_sum]
  exact Subgroup.prod_mem _ fun i _ =>
    Subgroup.pow_mem _ (Subgroup.subset_closure (Set.mem_range_self i)) (n i)

namespace IsTopologicallyFG

theorem of_range {ι : Type*} [Finite ι] {x : ι → H} (h : TopologicallyGenerates (Set.range x)) :
    IsTopologicallyFG H :=
  ⟨_, Set.finite_range x, h⟩

theorem of_surjective [IsTopologicallyFG H] (f : H →ₜ* H') (hf : Surjective f) : IsTopologicallyFG H' :=
  (exists_finite (H := H)).elim fun _ h => ⟨_, h.1.image f, h.2.image f hf⟩

instance quotient [IsTopologicallyFG H] (N : Subgroup H) [N.Normal] : IsTopologicallyFG (H ⧸ N) :=
  of_surjective _ (Profinite.quotientMap_surjective N)

instance top [IsTopologicallyFG H] : IsTopologicallyFG (⊤ : Subgroup H) :=
  of_surjective ⟨(Subgroup.topEquiv (G := H)).symm.toMonoidHom, continuous_id.subtype_mk _⟩
    fun x => ⟨x.1, rfl⟩

instance padicInt (p : ℕ) [Fact p.Prime] (ι : Type*) [Finite ι] :
    IsTopologicallyFG (Multiplicative (ι → ℤ_[p])) := by
  classical exact of_range (topologicallyGenerates_single p ι)

end IsTopologicallyFG

end MainClauses.AnabelianReciprocity.Tower
