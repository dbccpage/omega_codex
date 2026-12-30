import Gln.AnabelianGeometry.CoveringTowers.Crowell.Basic

set_option autoImplicit false

noncomputable section

namespace MainClauses.AnabelianReciprocity.Tower.Crowell

open Matrix

variable {p : ℕ} [Fact p.Prime] {T T' : Type} [CommGroup T] [TopologicalSpace T] [CommGroup T']
  [TopologicalSpace T'] (K : Crowell p T) {K' : Crowell p T'}

instance instIsTopologicalAddGroupModule : IsTopologicalAddGroup K.module :=
  inferInstanceAs (IsTopologicalAddGroup (K.cycles ⧸ K.boundaries))

instance instContinuousSMulIwasawaModule : ContinuousSMul (Iwasawa p T) K.module :=
  have := K.isFree
  inferInstanceAs (ContinuousSMul (Iwasawa p T) (K.cycles ⧸ K.boundaries))

instance instContinuousSMulPadicIntModule : ContinuousSMul ℤ_[p] K.module := IsScalarTower.continuousSMul (Iwasawa p T)

instance instCompactSpaceSubtypeForallFinRankIwasawaMemSubmoduleCycles : CompactSpace K.cycles :=
  have := K.isFree
  isCompact_iff_compactSpace.1 (Iwasawa.isClosed_submodule K.cycles).isCompact

instance instCompactSpaceModule : CompactSpace K.module := K.mkQ_surjective.compactSpace continuous_quot_mk

instance instT2SpaceModule : T2Space K.module :=
  have := K.isFree
  have := Iwasawa.isClosed_submodule K.boundaries
  inferInstanceAs (T2Space (K.cycles ⧸ K.boundaries))

instance instIsModuleTopologyIwasawaModule : IsModuleTopology (Iwasawa p T) K.module := by
  have := K.isFree
  obtain ⟨n, φ, hφ⟩ := Module.Finite.exists_fin' (Iwasawa p T) K.module
  have hc := IsModuleTopology.continuous_of_linearMap φ
  exact ⟨(hc.isClosedMap.isQuotientMap hc hφ).eq_coinduced.trans
    (ModuleTopology.eq_coinduced_of_surjective hφ).symm⟩

theorem isEmbedding_mul_dual {s : Iwasawa p T} (hs : s ≠ 0) :
    Topology.IsEmbedding fun v (l : Module.Dual (Iwasawa p T) K.module) => s * l v := by
  have := K.isFree
  refine (Continuous.isClosedEmbedding ?_ fun v w h => ?_).isEmbedding
  · exact continuous_pi fun l => continuous_const.mul (IsModuleTopology.continuous_of_linearMap l)
  · exact (Module.bijective_dual_eval (Iwasawa p T) _).1
      (LinearMap.ext fun l => mul_left_cancel₀ hs (congrFun h l))

instance instTotallyDisconnectedSpaceModule : TotallyDisconnectedSpace K.module :=
  (K.isEmbedding_mul_dual one_ne_zero).isTotallyDisconnected_range.1
    (isTotallyDisconnected_of_totallyDisconnectedSpace _)

theorem isOpenQuotientMap_mkQ : IsOpenQuotientMap K.mkQ := K.boundaries.isOpenQuotientMap_mkQ

theorem continuous_mkQ : Continuous K.mkQ := K.isOpenQuotientMap_mkQ.continuous

theorem isClosed_submodule (N : Submodule (Iwasawa p T) K.module) : IsClosed (N : Set K.module) :=
  have := K.isFree
  Iwasawa.isClosed_submodule N

variable {K}

theorem IsSemilinear.continuous {j : T →ₜ* T'} {f : K.module → K'.module} (hf : IsSemilinear j f) :
    Continuous f :=
  have := K.isFree
  have := K'.isFree
  IsModuleTopology.continuous_of_linearMapₛₗ (Iwasawa.continuous_ringHom (Iwasawa.map p j).toRingHom)
    ⟨⟨f, hf.map_add⟩, hf.map_smul⟩

theorem continuous_of_dual {X : Type*} [TopologicalSpace X] {f : X → K.module} {s : Iwasawa p T}
    (hs : s ≠ 0) (h : ∀ l : Module.Dual (Iwasawa p T) K.module, Continuous fun x => s * l (f x)) :
    Continuous f :=
  (K.isEmbedding_mul_dual hs).continuous_iff.2 (continuous_pi h)

theorem continuous_of_smul {X : Type*} [TopologicalSpace X] {a : X → Iwasawa p T} {v : X → K.module}
    (hv : Continuous v) (h₀ : ∀ x, v x ≠ 0) (h : Continuous fun x => a x • v x) : Continuous a := by
  have := K.isFree
  refine continuous_of_isClosed_graph ?_
  have : a.graph = {y | a y.1 • v y.1 = y.2 • v y.1} :=
    Set.ext fun y => (smul_left_injective _ (h₀ y.1)).eq_iff.symm
  exact this ▸ isClosed_eq h.fst' (continuous_snd.smul hv.fst')

open Filter IsLocalRing Topology in
theorem tendsto_map_zero [IsFree p T] [IsFree p T'] {X : Type*} {l : Filter X} (j : X → T →ₜ* T')
    {a : X → Iwasawa p T} (ha : Tendsto a l (𝓝 0)) :
    Tendsto (fun x => Iwasawa.map p (j x) (a x)) l (𝓝 0) := by
  rw [(Iwasawa.hasBasis_nhds_zero_maximalIdeal_pow p _).tendsto_right_iff] at ha ⊢
  refine fun n _ => (ha n trivial).mono fun x hx => ?_
  have := Iwasawa.isLocalHom_ringHom (Iwasawa.map p (j x)).toRingHom
  have h := Ideal.mem_map_of_mem (Iwasawa.map p (j x)).toRingHom hx
  rw [Ideal.map_pow] at h
  exact Ideal.pow_right_mono (map_maximalIdeal_le _) n h

theorem continuous_uncurry {X : Type*} [TopologicalSpace X] {j : X → T →ₜ* T'}
    {f : X → K.module → K'.module} (hf : ∀ x, IsSemilinear (j x) (f x))
    (h : ∀ v, Continuous fun x => f x v) : Continuous fun y : X × K.module => f y.1 y.2 := by
  have := K.isFree
  have := K'.isFree
  have key (v) : Continuous fun y : X × Iwasawa p T => f y.1 (y.2 • v) := by
    refine continuous_iff_continuousAt.2 fun y => ?_
    have h₀ := tendsto_map_zero (fun z : X × Iwasawa p T => j z.1)
      (tendsto_sub_nhds_zero_iff.2 (continuous_snd.tendsto y))
    simpa only [← (hf _).map_smul, ← (hf _).map_add, ← add_smul, sub_add_cancel, zero_smul, zero_add,
      ContinuousAt] using (h₀.smul ((h v).fst'.tendsto y)).add ((h (y.2 • v)).fst'.tendsto y)
  obtain ⟨n, φ, hφ⟩ := Module.Finite.exists_fin' (Iwasawa p T) K.module
  rw [← (IsOpenQuotientMap.id.prodMap
    (IsModuleTopology.isOpenQuotientMap_of_surjective hφ)).continuous_comp_iff]
  refine (continuous_finsetSum .univ fun i _ => (key (φ fun k => if i = k then 1 else 0)).comp
    (continuous_id.prodMap (continuous_apply i))).congr fun y => ?_
  exact (map_sum (hf y.1).toLinearMap _ _).symm.trans (congrArg (f y.1) (φ.pi_apply_eq_sum_univ y.2).symm)

namespace Action

variable {H : Type} [Group H] [TopologicalSpace H] {α : H → T →ₜ* T} (A : K.Action α)
include A

theorem rep_ne_zero (h : H) {v : K.module} (hv : v ≠ 0) : A.rep h v ≠ 0 :=
  (map_ne_zero_iff _ (A.rep.apply_bijective h).1).2 hv

theorem base_one : α 1 = .id T := by
  obtain ⟨v, hv⟩ := exists_ne (0 : K.module)
  refine (A.isSemilinear 1).unique ?_ ⟨v, A.rep_ne_zero 1 hv⟩
  rw [map_one]
  exact isSemilinear_linearMap .id

theorem base_mul (h h' : H) : α (h * h') = (α h).comp (α h') := by
  obtain ⟨v, hv⟩ := exists_ne (0 : K.module)
  refine (A.isSemilinear _).unique ?_ ⟨v, A.rep_ne_zero _ hv⟩
  rw [map_mul]
  exact (A.isSemilinear h).comp (A.isSemilinear h')

theorem base_bijective (h : H) : Function.Bijective (α h) := by
  have key {a b : H} (hab : a * b = 1) (x : T) : α a (α b x) = x := by
    have h := A.base_mul a b
    rw [hab, A.base_one] at h
    exact DFunLike.congr_fun h.symm x
  exact Function.bijective_iff_has_inverse.2 ⟨α h⁻¹, key (inv_mul_cancel h), key (mul_inv_cancel h)⟩

theorem continuous_map (a : Iwasawa p T) : Continuous fun h => Iwasawa.map p (α h) a := by
  obtain ⟨v, hv⟩ := exists_ne (0 : K.module)
  exact continuous_of_smul (A.continuous v) (A.rep_ne_zero · hv)
    ((A.continuous (a • v)).congr fun h => A.semilinear h a v)

end Action

end MainClauses.AnabelianReciprocity.Tower.Crowell
