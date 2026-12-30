import Gln.AnabelianGeometry.CoveringTowers.Exact.Basic.Translation

set_option autoImplicit false

noncomputable section

namespace MainClauses.AnabelianReciprocity.Tower.Exact

open Characters Module

namespace Characters

variable {p : ℕ} [Fact p.Prime] {E : Type} [Group E] [TopologicalSpace E] [IsTopologicalGroup E]
  {N L : Subgroup E}

theorem finrank_eq_card {ι : Type} [Fintype ι] [DecidableEq ι] {x : ι → L}
    (hx : IsBasis p fun i => Layer.mk L (x i)) : finrank (ZMod p) (Characters p L) = Fintype.card ι := by
  have : T2Space (Multiplicative (ZMod p)) := inferInstanceAs (T2Space (ZMod p))
  refine (LinearEquiv.ofBijective (LinearMap.pi fun i => evalAt p (x i))
    ⟨fun s t e => ?_, fun a => ?_⟩).finrank_eq.trans (finrank_fintype_fun_eq_card _)
  · have := hx.hom_ext (f := Layer.lift s.toHom) (g := Layer.lift t.toHom) fun i => congrFun e i
    exact Characters.ext fun y => DFunLike.congr_fun this (Layer.mk L y)
  · have hc : Continuous (PadicInt.toZMod (p := p)) := by
      refine continuous_of_continuousAt_zero _ (tendsto_const_nhds.congr' ?_)
      filter_upwards [Metric.ball_mem_nhds 0 one_pos] with z hz
      rw [map_zero, eq_comm, ← RingHom.mem_ker, PadicInt.ker_toZMod]
      exact PadicInt.mem_nonunits.2 (mem_ball_zero_iff.1 hz)
    refine ⟨∑ i, a i • mk (fun y => (hx.coord i (Layer.mk L y)).toAdd.toZMod)
      (hc.comp ((hx.coord i).comp (Layer.mk L)).continuous) (by simp), funext fun j => ?_⟩
    rw [LinearMap.pi_apply, evalAt_apply, Characters.sum_apply]
    simp [hx.coord_basis _ j]

theorem exists_restrict_eq [CompactSpace E] [TotallyDisconnectedSpace E] (hN : IsClosed (N : Set E))
    (hL : IsClosed (L : Set E)) (h : N ≤ L) (hp : ∀ y ∈ L, y ^ p ∈ N → y ∈ N) (s : Characters p N)
    (hs : derived L 1 ≤ s.ker) : ∃ η, restrict h η = s := by
  obtain rfl | h0 := eq_or_ne s 0
  · exact ⟨0, rfl⟩
  obtain ⟨n, hn⟩ : ∃ n, s n ≠ 0 := DFunLike.ne_iff.1 h0
  have hK := s.isOpenIn_ker.le
  have := Tower.Profinite.compactSpace_of_isClosed hL
  have := Tower.Profinite.compactSpace_of_isClosed (s.isOpenIn_ker.isClosed hN)
  let f : L × s.ker →* Layer L := ((Layer.mk L).toMonoidHom ^ p).coprod
    ((Layer.mk L).toMonoidHom.comp (Subgroup.inclusion (hK.trans h)))
  have hf : Continuous f := ((Layer.mk L).continuous.fst'.pow p).mul
    ((Layer.mk L).continuous.comp (continuous_inclusion (hK.trans h))).snd'
  let V := (f.range.comap (Layer.mk L).toMonoidHom).map L.subtype
  have hV : IsClosed (V : Set E) :=
    hL.isClosedMap_subtype_val _ ((isCompact_range hf).isClosed.preimage (Layer.mk L).continuous)
  have hKV : s.ker ≤ V := fun k hk => ⟨⟨k, h (hK hk)⟩, ⟨(1, ⟨k, hk⟩), by simp [f]; rfl⟩, rfl⟩
  have hnV : n.1 ∉ V := by
    rintro ⟨z, ⟨⟨y, k⟩, e⟩, hz : z.1 = n⟩
    have e' : Layer.mk L (Subgroup.inclusion (hK.trans h) k * y ^ p) = Layer.mk L z := by
      rw [map_mul, map_pow, mul_comm]; exact e
    have hy : y.1 ^ p * n.1⁻¹ ∈ s.ker := (mul_mem_cancel_left k.2).1 <| by
      simpa [hz, mul_assoc] using hs (Layer.mk_eq_mk_iff.1 e')
    have := (s.mem_ker (x := ⟨y, hp y y.2 ((mul_mem_cancel_right (inv_mem n.2)).1 (hK hy))⟩ ^ p * n⁻¹)).1 hy
    rw [s.map_mul, s.map_pow] at this
    exact hn (by simpa using this)
  obtain ⟨t, ht, htV⟩ := exists_apply_ne_zero (p := p) (x := Subgroup.inclusion h n) hV
    ((proPFrattini_le_iff hV).2 ⟨fun y hy => ⟨⟨y, hy⟩ ^ p, ⟨(⟨y, hy⟩, 1), by rw [map_pow]; simp [f]⟩, rfl⟩,
      (Subgroup.le_topologicalClosure _).trans (hs.trans hKV)⟩) hnV
  refine ⟨(s n / restrict h t n) • t, Characters.ext fun m => ?_⟩
  have e : restrict h t (m * (n ^ (s m / s n).val)⁻¹) = 0 :=
    htV _ (hKV ((s.mem_ker (x := m * (n ^ (s m / s n).val)⁻¹)).2 (by simp [hn])))
  rw [Characters.map_mul, Characters.map_inv, Characters.map_pow, add_neg_eq_zero,
    ZMod.natCast_zmod_val] at e
  have ht : restrict h t n ≠ 0 := ht
  rw [map_smul, Characters.smul_apply, e]
  field_simp

end Characters

theorem FixedSpace.finrank_le_inf_ker {k V W : Type*} [Field k] [AddCommGroup V] [Module k V]
    [AddCommGroup W] [Module k W] [Module.Finite k W] (A : Submodule k V) (f : V →ₗ[k] W) :
    finrank k A ≤ finrank k ↥(A ⊓ LinearMap.ker f) + finrank k W := by
  by_cases hA : Module.Finite k A
  · rw [← (f ∘ₗ A.subtype).finrank_range_add_finrank_ker, ← Submodule.map_comap_subtype,
      Submodule.finrank_map_subtype_eq, add_comm]
    exact Nat.add_le_add le_rfl (Submodule.finrank_le _)
  · simp [finrank_of_not_finite hA]

variable {p g : ℕ} [Fact p.Prime] {G : ProfiniteGrp.{0}} {Φ : Extension (SurfaceGroup p g) G}
  {L : Subgroup Φ.group}

theorem restrict_mem_fixedSpace (h : derived Φ.kernel 1 ≤ L) (η : Characters p L) :
    restrict h η ∈ fixedSpace Φ L :=
  mem_fixedSpace.2 fun y hy => (act_eq_self_iff _).2 fun x =>
    show η (⟨y, hy⟩ * ⟨x, h x.2⟩ * ⟨y, hy⟩⁻¹) = η ⟨x, h x.2⟩ by
      simp only [η.map_mul, η.map_inv]; ring

theorem range_restrict_le_fixedSpace (h : derived Φ.kernel 1 ≤ L) :
    LinearMap.range (restrict h) ≤ fixedSpace Φ L := by
  rintro _ ⟨η, rfl⟩
  exact restrict_mem_fixedSpace h η

theorem finite_characters (hL : IsOpenIn L Φ.kernel) : Finite (Characters p L) := by
  have := hL.isTopologicallyFG Φ.isClosed_kernel
  infer_instance

theorem exists_surfaceGroup_range_eq (hg : 1 ≤ g) (hL : IsOpenIn L Φ.kernel) :
    ∃ θ : SurfaceGroup p ((g - 1) * L.relIndex Φ.kernel + 1) →ₜ* Φ.group,
      Function.Injective θ ∧ θ.toMonoidHom.range = L := by
  have := SurfaceGroup.exists_embedding hg
    (hL.isOpen_comap Φ.embedding fun x => Φ.range_embedding.le ⟨x, rfl⟩)
  rw [Subgroup.index_comap, Φ.range_embedding] at this
  obtain ⟨θ, hθ, e⟩ := this
  refine ⟨Φ.embedding.comp θ, Φ.embedding_injective.comp hθ,
    (Φ.embedding.toMonoidHom.range_comp θ.toMonoidHom).trans ?_⟩
  rw [e, Subgroup.map_comap_eq_self (hL.le.trans Φ.range_embedding.ge)]

theorem finrank_characters (hg : 1 ≤ g) (hL : IsOpenIn L Φ.kernel) :
    finrank (ZMod p) (Characters p L) = (2 * g - 2) * L.relIndex Φ.kernel + 2 := by
  obtain ⟨θ, hθ, e⟩ := exists_surfaceGroup_range_eq hg hL
  rw [finrank_eq_card (SurfaceGroup.isBasis_layer e (((MonoidHom.ker_eq_bot_iff _).2 hθ).trans_le bot_le)),
    Fintype.card_sum, Fintype.card_fin, ← Nat.mul_sub_one]
  ring

theorem exists_generators_modulo_derived (hL : IsClosed (L : Set Φ.group)) (h : L ≤ Φ.kernel) :
    ∃ x : Fin (2 * g) → L, ∀ V : Subgroup Φ.group, IsClosed (V : Set Φ.group) → derived Φ.kernel 1 ≤ V →
      (∀ i, (x i).1 ∈ V) → L ≤ V := by
  let φ : Φ.kernel →ₜ* Multiplicative (Fin g ⊕ Fin g → ℤ_[p]) :=
    .comp (isBasis_generator Φ).equiv (Layer.mk _)
  let image (V : Subgroup Φ.group) (hV : IsClosed (V : Set Φ.group)) :
      Submodule ℤ_[p] (Fin g ⊕ Fin g → ℤ_[p]) :=
    { ((V.subgroupOf Φ.kernel).map φ.toMonoidHom).toAddSubgroup' with
      smul_mem' := fun a v hv => by
        have := IsFree.powerMap_mem (Tower.Profinite.isClosed_map φ (U := V.subgroupOf Φ.kernel)
          (hV.preimage continuous_subtype_val)) a (t := .ofAdd v) hv
        rwa [show IsFree.powerMap a (Multiplicative.ofAdd v) = .ofAdd (a • v) from
          IsFree.toAdd_map_powerMap (.id _) a (Multiplicative.ofAdd v)] at this }
  let b := finBasis ℤ_[p] (image L hL)
  have hn : finrank ℤ_[p] (image L hL) ≤ 2 * g := (Submodule.finrank_le _).trans (by simp [two_mul])
  choose x hx e using fun i => (b i).2
  refine ⟨Function.extend (Fin.castLE hn) (fun i => ⟨x i, hx i⟩) 1, fun V hV hQ hxV y hy => ?_⟩
  have : ⊤ ≤ (image V hV).comap (image L hL).subtype := by
    rw [← b.span_eq, Submodule.span_le, Set.range_subset_iff]
    refine fun i => ⟨x i, ?_, e i⟩
    have := hxV (Fin.castLE hn i)
    rwa [(Fin.castLE_injective hn).extend_apply] at this
  obtain ⟨z, hz, e⟩ := this (x := ⟨(φ ⟨y, h hy⟩).toAdd, ⟨y, h hy⟩, hy, rfl⟩) trivial
  exact inv_mem_iff.1 ((V.mul_mem_cancel_left hz).1
    (hQ ((Layer.mk_eq_mk_iff (y := ⟨y, h hy⟩)).1 ((isBasis_generator Φ).equiv.injective e))))

variable (h : derived Φ.kernel 1 ≤ L) (hL : IsOpenIn L Φ.kernel)

include h hL

theorem exists_eq_zero_of_restrict_eq_zero :
    ∃ x : Fin (2 * g) → L, ∀ η : Characters p L, restrict h η = 0 → (∀ i, η (x i) = 0) → η = 0 := by
  have hc := hL.isClosed Φ.isClosed_kernel
  obtain ⟨x, hx⟩ := exists_generators_modulo_derived hc hL.le
  exact ⟨x, fun η h0 hη => Characters.ext fun y => η.mem_ker.1 <| hx _ (η.isOpenIn_ker.isClosed hc)
    (fun n hn => (η.mem_ker (x := ⟨n, h hn⟩)).2 (DFunLike.congr_fun h0 ⟨n, hn⟩))
    (fun i => η.mem_ker.2 (hη i)) y.2⟩

theorem finrank_ker_restrict_le : finrank (ZMod p) (LinearMap.ker (restrict (p := p) h)) ≤ 2 * g := by
  obtain ⟨x, hx⟩ := exists_eq_zero_of_restrict_eq_zero h hL
  simpa using LinearMap.finrank_le_finrank_of_injective
    (f := (LinearMap.pi fun i => evalAt p (x i)) ∘ₗ (LinearMap.ker (restrict (p := p) h)).subtype)
    ((injective_iff_map_eq_zero _).2 fun η e => Subtype.ext (hx η η.2 (congrFun e)))

theorem exists_transgression : ∃ d : DualModule Φ →ₗ[ZMod p] Fin (2 * g) × Fin (2 * g) → ZMod p,
    fixedSpace Φ L ⊓ LinearMap.ker d = LinearMap.range (restrict h) := by
  obtain ⟨x, hx⟩ := exists_eq_zero_of_restrict_eq_zero h hL
  let c (y z : L) : derived Φ.kernel 1 := ⟨_, commutator_mem_derived (hL.le y.2) (hL.le z.2)⟩
  refine ⟨.pi fun i => evalAt p (c (x i.1) (x i.2)), le_antisymm ?_
    (le_inf (range_restrict_le_fixedSpace h) ?_)⟩
  · rintro s ⟨hs, h0⟩
    have hs (y : L) := mem_fixedSpace.1 hs y y.2
    have key (y : L) (hy : ∀ i, s (c y (x i)) = 0) (z : L) : s (c z y) = 0 := by
      have hc : Continuous (c y) := Continuous.subtype_mk (by fun_prop) _
      have hm (a b : L) : s (c y (a * b)) = s (c y a) + s (c y b) := by
        rw [← (act_eq_self_iff s).1 (hs a) (c y b), ← s.map_mul]
        exact congrArg s (Subtype.ext (by simp [c, mul_assoc]))
      rw [show c z y = (c y z)⁻¹ from Subtype.ext (by simp [c, mul_assoc]), s.map_inv, neg_eq_zero]
      exact DFunLike.congr_fun (hx (mk (fun z => s (c y z)) (s.continuous.comp hc) hm)
        (Characters.ext fun n => s.mem_ker.1 ((act_eq_self_iff_mem_ker s).1 (hs y) n n.2)) hy) z
    have hN := isClosed_derived_kernel Φ 1
    refine exists_restrict_eq hN (hL.isClosed Φ.isClosed_kernel) h (fun y hy hp => ?_) s
      ((derived_one_le_iff (s.isOpenIn_ker.isClosed hN)).2 fun y hy z hz => s.mem_ker.2 <|
        key ⟨z, hz⟩ (fun i => key (x i) (fun j => congrFun h0 (i, j)) _) ⟨y, hy⟩)
    have := IsFree.isMulTorsionFree p (Layer Φ.kernel)
    rw [← Layer.mk_eq_one_iff (x := ⟨y, hL.le hy⟩), ← pow_eq_one_iff_left (NeZero.ne p), ← map_pow]
    exact Layer.mk_eq_one_iff.2 hp
  · rintro _ ⟨η, rfl⟩
    exact funext fun i => η.apply_eq_zero_of_mem_derived (commutator_mem_derived (x i.1).2 (x i.2).2)

theorem finite_fixedSpace : Finite (fixedSpace Φ L) := by
  obtain ⟨d, hd⟩ := exists_transgression h hL
  have := finite_characters hL
  have : Module.Finite (ZMod p) (fixedSpace Φ L) := Module.Finite.iff_fg.2 <|
    Submodule.fg_of_fg_map_of_fg_inf_ker d (IsNoetherian.noetherian _) (hd ▸ Submodule.fg_range _)
  exact Module.finite_of_finite (ZMod p)

theorem le_finrank_fixedSpace (hg : 1 ≤ g) :
    (2 * g - 2) * L.relIndex Φ.kernel + 2 ≤ finrank (ZMod p) (fixedSpace Φ L) + 2 * g := by
  have := finite_characters hL
  have := finite_fixedSpace h hL
  rw [← finrank_characters hg hL, ← (restrict (p := p) h).finrank_range_add_finrank_ker]
  exact Nat.add_le_add (Submodule.finrank_mono (range_restrict_le_fixedSpace h))
    (finrank_ker_restrict_le h hL)

theorem exists_fixed_extension {e : Φ.group} (he : e ∈ Subgroup.normalizer (L : Set Φ.group))
    (A : Submodule (ZMod p) (DualModule Φ)) (hA : A ≤ fixedSpace Φ L) (hAe : ∀ s ∈ A, act e s = s) :
    ∃ B ≤ A, finrank (ZMod p) A ≤ finrank (ZMod p) B + ((2 * g) ^ 2 + 2 * g) ∧
      ∃ η : DualModule Φ →ₗ[ZMod p] Characters p L, ∀ s ∈ B,
        restrict h (η s) = s ∧ ∀ x : L, η s ⟨_, (he x).1 x.2⟩ = η s x := by
  obtain ⟨d, hd⟩ := exists_transgression h hL
  obtain ⟨x, hx⟩ := exists_eq_zero_of_restrict_eq_zero h hL
  obtain ⟨σ, hσ⟩ := (restrict (p := p) h).rangeRestrict.exists_rightInverse_of_surjective
    (LinearMap.range_rangeRestrict _)
  obtain ⟨η, rfl⟩ := σ.exists_extend
  let δ : DualModule Φ →ₗ[ZMod p] Characters p L :=
    comap (Tower.Profinite.restrict (Tower.Profinite.conjMap e) fun x => (he x).1) ∘ₗ η - η
  let f := d.prod (.pi fun i => evalAt p (x i) ∘ₗ δ)
  refine ⟨A ⊓ LinearMap.ker f, inf_le_left, by simpa [sq] using FixedSpace.finrank_le_inf_ker A f, η,
    fun s ⟨hs, (h0 : f s = 0)⟩ => ?_⟩
  have hr : restrict h (η s) = s :=
    congrArg Subtype.val (LinearMap.congr_fun hσ ⟨s, hd.le ⟨hA hs, congrArg Prod.fst h0⟩⟩)
  have := hx (δ s) (Characters.ext fun n => sub_eq_zero.2 <|
    (act_eq_self_iff (restrict h (η s)) (e := e)).1 (by rw [hr, hAe s hs]) n) (congrFun (congrArg Prod.snd h0))
  exact ⟨hr, fun y => sub_eq_zero.1 (DFunLike.congr_fun this y)⟩

end MainClauses.AnabelianReciprocity.Tower.Exact
