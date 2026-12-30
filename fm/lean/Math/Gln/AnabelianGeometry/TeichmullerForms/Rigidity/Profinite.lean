import Mathlib

set_option autoImplicit false

namespace MainClauses.AnabelianReciprocity.Forms.Rigidity
open Filter Topology Function

variable {p : ℕ} {G H Q : Type*} [Group G] [TopologicalSpace G] [Group H] [TopologicalSpace H]
  [Group Q]

theorem eq_of_eqOn_generators {s : Set G}
    (hs : Dense (Subgroup.closure s : Set G)) {f f' : G →* Q} (hf : IsLocallyConstant f)
    (hf' : IsLocallyConstant f') (h : s.EqOn f f') : f = f' :=
  let _ : TopologicalSpace Q := ⊥
  have : DiscreteTopology Q := ⟨rfl⟩
  DFunLike.coe_injective (hf.continuous.ext_on hs hf'.continuous (MonoidHom.eqOn_closure h))

theorem exists_factor_of_ker_le [CompactSpace G] [T2Space H] [TopologicalSpace Q] {π : G →ₜ* H}
    (hπ : Surjective π) (f : G →ₜ* Q) (h : ∀ x, π x = 1 → f x = 1) :
    ∃ f' : H →ₜ* Q, f'.comp π = f := by
  let f' := π.toMonoidHom.liftOfSurjective hπ ⟨f.toMonoidHom, h⟩
  have hf (x) : f' (π x) = f x := π.toMonoidHom.liftOfRightInverse_comp_apply ..
  exact ⟨⟨f', ((map_continuous π).isClosedMap.isQuotientMap (map_continuous π) hπ).continuous_iff.2
    ((map_continuous f).congr fun x => (hf x).symm)⟩, DFunLike.ext _ _ hf⟩

variable [IsTopologicalGroup G]

theorem isLocallyConstant_mk (N : OpenNormalSubgroup G) :
    IsLocallyConstant (QuotientGroup.mk' N.toSubgroup) :=
  have := QuotientGroup.discreteTopology N.isOpen
  (IsLocallyConstant.iff_continuous _).2 QuotientGroup.continuous_mk

section profinite
variable [CompactSpace G] [TotallyDisconnectedSpace G]

theorem eq_of_forall_mk_eq {x y : G} (h : ∀ N : OpenNormalSubgroup G, (x : G ⧸ N.toSubgroup) = y) :
    x = y := by
  by_contra hxy
  obtain ⟨N, hN⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one
    (isOpen_ne (x := x⁻¹ * y)) (Ne.symm (mt inv_mul_eq_one.1 hxy))
  exact hN (QuotientGroup.eq.1 (h N)) rfl

theorem dense_of_forall_mk {s : Set G}
    (h : ∀ (N : OpenNormalSubgroup G) (x : G), ∃ y ∈ s, (y : G ⧸ N.toSubgroup) = x) : Dense s := by
  refine dense_iff_inter_open.2 fun U hU ⟨x, hx⟩ => ?_
  obtain ⟨N, hN⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one
    (hU.preimage (continuous_const_mul x)) (by simpa)
  obtain ⟨y, hy, e⟩ := h N x
  exact ⟨y, by simpa using hN (QuotientGroup.eq.1 e.symm), hy⟩

theorem exists_hom_of_compatible [IsTopologicalGroup H]
    (f : ∀ N : OpenNormalSubgroup G, H →* G ⧸ N.toSubgroup) (hf : ∀ N, IsLocallyConstant (f N))
    (h : ∀ {N N'}, N ≤ N' → ∀ x (y : G), y = f N x → y = f N' x) :
    ∃ φ : H →ₜ* G, ∀ N x, φ x = f N x := by
  have : Nonempty (OpenNormalSubgroup G) := ⟨⊤, inferInstanceAs (⊤ : Subgroup G).Normal⟩
  have (x : H) : ∃ y : G, ∀ N, y = f N x :=
    have closed (N) := (isLocallyConstant_mk N).isClosed_fiber (f N x)
    Set.nonempty_iInter.1 <| IsCompact.nonempty_iInter_of_directed_nonempty_isCompact_isClosed
      (fun N => {y : G | y = f N x}) (fun N N' => ⟨N ⊓ N', h inf_le_left x, h inf_le_right x⟩)
      (fun _ => QuotientGroup.mk_surjective _) (fun N => (closed N).isCompact) closed
  choose φ hφ using this
  let ψ : H →* G := .mk' φ fun x y => eq_of_forall_mk_eq (by simp [hφ])
  refine ⟨⟨ψ, continuous_of_tendsto_nhds_one ψ (tendsto_nhds.2 fun U hU h1 => ?_)⟩, swap hφ⟩
  obtain ⟨N, hN⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one hU h1
  filter_upwards [(hf N).eventually_eq 1] with x hx
  exact hN ((QuotientGroup.eq_one_iff _).1 ((hφ x N).trans (hx.trans (map_one _))))

end profinite

variable (p G) in
def IsProPGroup : Prop := ∀ N : OpenNormalSubgroup G, IsPGroup p (G ⧸ N.toSubgroup)

omit [IsTopologicalGroup G] in
theorem isProPGroup_of_tendsto (h : ∀ x : G, Tendsto (x ^ p ^ ·) atTop (𝓝 1)) : IsProPGroup p G :=
  fun N => QuotientGroup.forall_mk.2 fun x =>
    ((h x).eventually_mem N.mem_nhds_one).exists.imp fun _ => (QuotientGroup.eq_one_iff _).2

omit [IsTopologicalGroup G] in
theorem IsProPGroup.of_surjective (h : IsProPGroup p G) (f : G →ₜ* H) (hf : Surjective f) :
    IsProPGroup p H := fun N =>
  have : IsPGroup p (G ⧸ N.toSubgroup.comap f.toMonoidHom) :=
    h ⟨N.toOpenSubgroup.comap f.toMonoidHom (map_continuous f), N.isNormal'.comap _⟩
  this.of_surjective (QuotientGroup.map _ N.toSubgroup f.toMonoidHom le_rfl)
    (QuotientGroup.forall_mk.2 (hf.forall.2 fun x => ⟨x, rfl⟩))

variable (p) in
theorem exists_proPCompletion (Γ : Type) [Group Γ] :
    ∃ (P : ProfiniteGrp.{0}) (η : Γ →* P), IsProPGroup p P ∧
      ∀ (Q : Type) [Group Q] [Finite Q], IsPGroup p Q → ∀ f : Γ →* Q,
        ∃! f' : P →* Q, IsLocallyConstant f' ∧ f'.comp η = f := by
  let I := {N : FiniteIndexNormalSubgroup Γ // IsPGroup p (Γ ⧸ N.toSubgroup)}
  let _ (N : I) : TopologicalSpace (Γ ⧸ N.1.toSubgroup) := ⊥
  have (N : I) : DiscreteTopology (Γ ⧸ N.1.toSubgroup) := ⟨rfl⟩
  let δ : Γ →* ∀ N : I, Γ ⧸ N.1.toSubgroup := .mk' (fun x _ => x) fun _ _ => rfl
  let P := δ.range.topologicalClosure
  have : CompactSpace P := isCompact_iff_compactSpace.1 isClosed_closure.isCompact
  let η := δ.codRestrict P fun x => subset_closure ⟨x, rfl⟩
  have dense : DenseRange η := Subtype.dense_iff.2 (closure_mono (Set.range_comp Subtype.val η).le)
  refine ⟨.of P, η, isProPGroup_of_tendsto fun x => ?_, fun Q _ _ hQ f => ?_⟩
  · refine tendsto_subtype_rng.2 (tendsto_pi_nhds.2 fun N => ?_)
    obtain ⟨n, hn⟩ := N.2 (x.1 N)
    exact tendsto_atTop_of_eventually_const (i₀ := n) fun m hm =>
      orderOf_dvd_iff_pow_eq_one.1 ((orderOf_dvd_of_pow_eq_one hn).trans (pow_dvd_pow p hm))
  let N : I := ⟨.ofSubgroup f.ker, hQ.of_injective _ (QuotientGroup.kerLift_injective f)⟩
  let f' : P →* Q := (QuotientGroup.kerLift f).comp ((Pi.evalMonoidHom _ N).comp P.subtype)
  have hf' : IsLocallyConstant f' := ((IsLocallyConstant.iff_continuous fun x : P => x.1 N).2
    ((continuous_apply N).comp continuous_subtype_val)).comp (QuotientGroup.kerLift f)
  exact ⟨f', ⟨hf', rfl⟩, fun f'' h => eq_of_eqOn_generators (dense.mono Subgroup.subset_closure)
    h.1 hf' (Set.forall_mem_range.2 (DFunLike.congr_fun h.2))⟩

end MainClauses.AnabelianReciprocity.Forms.Rigidity
