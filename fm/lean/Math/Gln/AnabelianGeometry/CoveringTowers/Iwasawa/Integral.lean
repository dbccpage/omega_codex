import Gln.AnabelianGeometry.CoveringTowers.Iwasawa.Basic

set_option autoImplicit false

noncomputable section

namespace MainClauses.AnabelianReciprocity.Tower.Iwasawa

open Filter Topology

variable {p : ℕ} [Fact p.Prime] {H H' : Type} [Group H] [TopologicalSpace H] [Group H']
  [TopologicalSpace H'] {M M' : Type*} [AddCommGroup M] [TopologicalSpace M] [AddCommGroup M']
  [TopologicalSpace M']

theorem map_padicInt_smul [Module ℤ_[p] M] [ContinuousSMul ℤ_[p] M] [Module ℤ_[p] M']
    [ContinuousSMul ℤ_[p] M'] [T2Space M'] {F : Type*} [FunLike F M M'] [AddMonoidHomClass F M M']
    (f : F) (hf : Continuous f) (c : ℤ_[p]) (v : M) : f (c • v) = c • f v :=
  PadicInt.denseRange_natCast.induction_on c (isClosed_eq (by fun_prop) (by fun_prop))
    fun n => map_natCast_smul f _ _ n v

section Modules

variable [Module (Iwasawa p H) M] [ContinuousSMul (Iwasawa p H) M]

theorem smul_mem_of_isClosed {S : Type*} [SetLike S M] [AddMemClass S M] {W : S}
    (hW : IsClosed (W : Set M)) {v : M} (h : ∀ x : H, of p x • v ∈ W) (a : Iwasawa p H) :
    a • v ∈ W :=
  induction_on a (hW.preimage (continuous_id.smul continuous_const)) h
    fun a b ha hb => (add_smul a b v).symm ▸ add_mem ha hb

theorem map_smul_of_equivariant [Module (Iwasawa p H) M'] [ContinuousSMul (Iwasawa p H) M']
    [T2Space M'] {F : Type*} [FunLike F M M'] [AddHomClass F M M'] (f : F) (hf : Continuous f) {v : M}
    (h : ∀ x : H, f (of p x • v) = of p x • f v) (a : Iwasawa p H) : f (a • v) = a • f v :=
  induction_on a (isClosed_eq (by fun_prop) (by fun_prop)) h
    fun a b ha hb => by simp only [add_smul, map_add, ha, hb]

theorem semilinear_of_equivariant [IsTopologicalGroup H] [CompactSpace H] [Module (Iwasawa p H') M']
    [ContinuousSMul (Iwasawa p H') M'] [T2Space M'] {F : Type*} [FunLike F M M'] [AddHomClass F M M']
    (j : H →ₜ* H') (f : F) (hf : Continuous f) {v : M}
    (h : ∀ x : H, f (of p x • v) = of p (j x) • f v) (a : Iwasawa p H) :
    f (a • v) = map p j a • f v :=
  induction_on a (isClosed_eq (by fun_prop) (by fun_prop)) (by simpa using h)
    fun a b ha hb => by simp only [add_smul, map_add, ha, hb]

end Modules

variable [IsTopologicalGroup H] [CompactSpace H] [IsTopologicalAddGroup M]

theorem exists_forall_sub_mem (f : C(H, M)) (W : OpenAddSubgroup M) :
    ∃ N : OpenNormalSubgroup H, ∀ x : H, f (x : H ⧸ N.toSubgroup).out - f x ∈ W := by
  have hW : IsClopen {z : H × H | f (z.1 * z.2) - f z.1 ∉ W} :=
    W.isClopen.compl.preimage (by fun_prop)
  obtain ⟨N, hN⟩ := IsTopologicalGroup.exist_openNormalSubgroup_sub_clopen_nhds_of_one
    (IsClopen.compl ⟨isClosedMap_snd_of_compactSpace _ hW.1, isOpenMap_snd _ hW.2⟩) (by simp)
  refine ⟨N, fun x => by_contra fun h => ?_⟩
  obtain ⟨n, hn⟩ := QuotientGroup.mk_out_eq_mul N.toSubgroup x
  exact hN n.2 ⟨(x, n), by rwa [hn] at h, rfl⟩

variable [Module ℤ_[p] M] [ContinuousSMul ℤ_[p] M] [CompactSpace M] [TotallyDisconnectedSpace M]

variable (p) in
theorem exists_integral (f : C(H, M)) : ∃ F : Iwasawa p H →L[ℤ_[p]] M, ∀ x, F (of p x) = f x := by
  let Γ := (AddSubgroup.closure (Set.range fun x => (of p x, f x))).topologicalClosure
  have hΓ (x : H) : (of p x, f x) ∈ Γ := subset_closure (AddSubgroup.subset_closure ⟨x, rfl⟩)
  have : CompactSpace Γ := isCompact_iff_compactSpace.1 isClosed_closure.isCompact
  let π : Γ →+ Iwasawa p H := (AddMonoidHom.fst _ _).comp Γ.subtype
  have hπ : Continuous π := continuous_subtype_val.fst
  have surj : Function.Surjective π := fun a => induction_on a (isCompact_range hπ).isClosed
    (fun x => ⟨⟨_, hΓ x⟩, rfl⟩) fun _ _ => π.range.add_mem
  have inj : Function.Injective π := by
    refine (injective_iff_map_eq_zero π).2 ?_
    rintro ⟨⟨a, v⟩, h⟩ (rfl : a = 0)
    refine Subtype.ext (Prod.ext rfl (by_contra fun hv : v ≠ 0 => ?_))
    obtain ⟨W, hW⟩ := ProfiniteGrp.exist_openNormalAddSubgroup_sub_open_nhds_of_zero
      (isOpen_ne (x := v)) hv.symm
    obtain ⟨N, hN⟩ := exists_forall_sub_mem f W.toOpenAddSubgroup
    let σ := (MonoidAlgebra.basis (H ⧸ N.toSubgroup) ℤ_[p]).constr ℕ fun y => f y.out
    have hσ (y) : σ (.single y 1) = f y.out := Module.Basis.constr_basis _ _ _ y
    have : Γ ≤ W.toAddSubgroup.comap
        ((σ ∘ₗ (proj p N).toLinearMap).toAddMonoidHom.comp (.fst _ _) - .snd _ _) := by
      refine AddSubgroup.topologicalClosure_minimal _ ((AddSubgroup.closure_le _).2 ?_)
        (W.isClosed.preimage ((continuous_apply_proj σ).fst'.sub continuous_snd))
      rintro _ ⟨x, rfl⟩
      simpa [hσ] using hN x
    exact hW (show v ∈ W.toAddSubgroup by simpa using this h) rfl
  let e := AddEquiv.ofBijective π ⟨inj, surj⟩
  let F := ((AddMonoidHom.snd _ _).comp Γ.subtype).comp e.symm.toAddMonoidHom
  have hF : Continuous F :=
    (Continuous.continuous_symm_of_equiv_compact_to_t2 (f := e.toEquiv) hπ).subtype_val.snd
  exact ⟨⟨⟨F.toAddHom, map_padicInt_smul F hF⟩, hF⟩,
    fun x => congrArg (·.1.2) (e.symm_apply_apply ⟨_, hΓ x⟩)⟩

variable (p) in
def integral (f : C(H, M)) : Iwasawa p H →L[ℤ_[p]] M := (exists_integral p f).choose

@[simp]
theorem integral_of (f : C(H, M)) (x : H) : integral p f (of p x) = f x :=
  (exists_integral p f).choose_spec x

theorem eq_integral {f : C(H, M)} {F : Iwasawa p H → M} (hF : Continuous F)
    (hadd : ∀ a b, F (a + b) = F a + F b) (h : ∀ x, F (of p x) = f x) (a : Iwasawa p H) :
    F a = integral p f a :=
  induction_on a (isClosed_eq hF (map_continuous _)) (by simpa using h)
    fun a b ha hb => by rw [hadd, map_add, ha, hb]

theorem integral_mem {S : Type*} [SetLike S M] [AddMemClass S M] {W : S} (hW : IsClosed (W : Set M))
    {f : C(H, M)} (h : ∀ x, f x ∈ W) (a : Iwasawa p H) : integral p f a ∈ W :=
  induction_on a (hW.preimage (map_continuous _)) (by simpa using h)
    fun a b ha hb => by simpa using add_mem ha hb

theorem integral_add (f g : C(H, M)) : integral p (f + g) = integral p f + integral p g :=
  hom_ext (map_continuous _) (map_continuous _) (by simp)

theorem integral_sub (f g : C(H, M)) : integral p (f - g) = integral p f - integral p g :=
  hom_ext (map_continuous _) (map_continuous _) (by simp)

theorem integral_smul (c : ℤ_[p]) (f : C(H, M)) : integral p (c • f) = c • integral p f :=
  hom_ext (map_continuous _) (map_continuous _) (by simp)

variable (p) in
theorem continuous_integral : Continuous fun z : C(H, M) × Iwasawa p H => integral p z.1 z.2 := by
  refine continuous_iff_continuousAt.2 fun ⟨f, a⟩ => ?_
  have : Tendsto (fun z : C(H, M) × Iwasawa p H => integral p (z.1 - f) z.2) (𝓝 (f, a)) (𝓝 0) := by
    refine tendsto_nhds.2 fun s hs h0 => ?_
    obtain ⟨W, hW⟩ := ProfiniteGrp.exist_openNormalAddSubgroup_sub_open_nhds_of_zero hs h0
    have hc : Continuous fun z : C(H, M) × Iwasawa p H => z.1 - f := by fun_prop
    filter_upwards [(hc.tendsto' (f, a) 0 (sub_self f)).eventually
      (ContinuousMap.eventually_mapsTo isCompact_univ W.isOpen fun _ _ => W.zero_mem)] with z hz
    exact hW (integral_mem W.isClosed (fun x => hz (Set.mem_univ x)) _)
  simpa [integral_sub, ContinuousAt] using this.add ((integral p f).continuous.snd'.tendsto (f, a))

theorem continuous_uncurry {X : Type*} [TopologicalSpace X] {F : X → Iwasawa p H → M}
    (hF : ∀ t, Continuous (F t)) (hadd : ∀ t a b, F t (a + b) = F t a + F t b)
    (h : Continuous fun z : X × H => F z.1 (of p z.2)) :
    Continuous fun z : X × Iwasawa p H => F z.1 z.2 :=
  ((continuous_integral p).comp ((ContinuousMap.curry ⟨_, h⟩).continuous.prodMap
    continuous_id)).congr fun z => (eq_integral (hF z.1) (hadd z.1) (fun _ => rfl) z.2).symm

variable (p) in
theorem continuous_map_family [IsTopologicalGroup H'] [CompactSpace H'] {X : Type*}
    [TopologicalSpace X] {α : X → H →ₜ* H'} (h : Continuous fun z : X × H => α z.1 z.2) :
    Continuous fun z : X × Iwasawa p H => map p (α z.1) z.2 := by
  refine continuous_uncurry (F := fun t => map p (α t)) (fun _ => continuous_map _) (by simp) ?_
  simp only [map_of]
  exact continuous_of.comp h

section Lift

variable {R : Type*} [Ring R] [Algebra ℤ_[p] R] [TopologicalSpace R] [IsTopologicalRing R]
  [ContinuousSMul ℤ_[p] R] [CompactSpace R] [TotallyDisconnectedSpace R]

theorem integral_mul (f : H →ₜ* R) (a b : Iwasawa p H) :
    integral p (f : C(H, R)) (a * b) = integral p (f : C(H, R)) a * integral p (f : C(H, R)) b := by
  have hF : ∀ x, integral p (f : C(H, R)) (of p x) = f x := integral_of _
  generalize integral p (f : C(H, R)) = F at hF
  induction a using induction_on with
  | closed => exact isClosed_eq (F.continuous.comp (continuous_mul_const b)) (F.continuous.mul_const _)
  | add _ _ h h' => simp only [add_mul, map_add, h, h']
  | of x =>
    induction b using induction_on with
    | closed =>
      exact isClosed_eq (F.continuous.comp (continuous_const_mul (of p x))) (F.continuous.const_mul _)
    | add _ _ h h' => simp only [mul_add, map_add, h, h']
    | of y => rw [← map_mul, hF, hF, hF, map_mul]

variable (p) in
def lift (f : H →ₜ* R) : Iwasawa p H →ₐ[ℤ_[p]] R :=
  .ofLinearMap (integral p (f : C(H, R))).toLinearMap ((integral_of _ 1).trans (map_one f))
    (integral_mul f)

@[simp]
theorem lift_of (f : H →ₜ* R) (x : H) : lift p f (of p x) = f x := integral_of _ x

@[fun_prop]
theorem continuous_lift (f : H →ₜ* R) : Continuous (lift p f) := (integral p (f : C(H, R))).continuous

end Lift

end MainClauses.AnabelianReciprocity.Tower.Iwasawa
