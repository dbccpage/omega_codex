import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PuncturedLine.Statement
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.MarkedLineExtensions.LineQuotient.DecompositionSurjective
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.MarkedLineExtensions.LineQuotient.QuotientGroup
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.GenusZeroGluing.LineGroup.ProfiniteQuotients

namespace AbsoluteGrothendieck.PuncturedLineGroup.LineFundamentalGroup
open AbsoluteGrothendieck.LocalLinesDensityOne AbsoluteGrothendieck.LocalLinesDensityOne.In AbsoluteGrothendieck.LocalLinesDensityOne.LineInertia AbsoluteGrothendieck.GenusZeroProLGluing AbsoluteGrothendieck.CuspedSurfaceGroupWeights
noncomputable section
set_option synthInstance.maxHeartbeats 200000
variable {K : Type} [Field K] [CharZero K] {Ω : Type} [Field Ω] [Algebra K Ω] [Algebra (RatFunc K) Ω]
  [IsScalarTower K (RatFunc K) Ω] [IsAlgClosure (RatFunc K) Ω] {m : ℕ} {y : Fin m → K}

theorem as_cpt : CompactSpace (Geo K Ω) := by
  have := on_cpt (K := K) (Ω := Ω)
  exact isCompact_iff_compactSpace.1 (ge_geo_closed (K := K) (Ω := Ω)).isCompact

omit [CharZero K] [IsScalarTower K (RatFunc K) Ω] [IsAlgClosure (RatFunc K) Ω] in
theorem as_adm {F : Type} [Group F] [TopologicalSpace F] (π : Geo K Ω →* F) (hc : Continuous π)
    (ho : ∀ δ : Geo K Ω, Out K y (δ : Ω ≃ₐ[RatFunc K] Ω) → π δ = 1) (H : Subgroup F) (hN : H.Normal)
    (hH : IsOpen (H : Set F)) : Adm K y (H.comap π) :=
  ⟨hN.comap π, hH.preimage hc, fun δ h => by rw [Subgroup.mem_comap, ho δ h]; exact one_mem _⟩

theorem as_one {F : Type} [Group F] [TopologicalSpace F] [IsTopologicalGroup F]
    [CompactSpace F] [T2Space F] [TotallyDisconnectedSpace F] (f : F)
    (h : ∀ N : Subgroup F, N.Normal → IsOpen (N : Set F) → f ∈ N) : f = 1 := by
  by_contra h1
  obtain ⟨N, hN⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one
    (isOpen_compl_singleton (x := f)) (fun h => h1 (Set.mem_singleton_iff.1 h).symm)
  exact hN (h N.toSubgroup inferInstance N.isOpen) rfl

omit [CharZero K] [IsScalarTower K (RatFunc K) Ω] [IsAlgClosure (RatFunc K) Ω] in
theorem as_kill {F : Type} [Group F] [TopologicalSpace F] [IsTopologicalGroup F]
    [CompactSpace F] [T2Space F] [TotallyDisconnectedSpace F] (π : Geo K Ω →* F) (hc : Continuous π)
    (ho : ∀ δ : Geo K Ω, Out K y (δ : Ω ≃ₐ[RatFunc K] Ω) → π δ = 1) (γ : Geo K Ω)
    (h : ∀ V : Subgroup (Geo K Ω), Adm K y V → γ ∈ V) : π γ = 1 :=
  as_one _ fun N h1 h2 => h _ (as_adm π hc ho N h1 h2)

omit [CharZero K] [IsScalarTower K (RatFunc K) Ω] [IsAlgClosure (RatFunc K) Ω] in
theorem fixesMaximalUnramifiedOutside_iff_mem_admissible (γ : Geo K Ω) : FixesMaximalUnramifiedOutside K y (γ : Ω ≃ₐ[RatFunc K] Ω) ↔ ∀ V : Subgroup (Geo K Ω), Adm K y V → γ ∈ V :=
  ⟨fun ⟨_, h⟩ => h, fun h => ⟨γ.2, h⟩⟩

omit [CharZero K] [IsScalarTower K (RatFunc K) Ω] [IsAlgClosure (RatFunc K) Ω] in
theorem as_out {γ : Ω ≃ₐ[RatFunc K] Ω} (h : Out K y γ) : FixesMaximalUnramifiedOutside K y γ := by
  obtain ⟨O, a, h1, h2, h3⟩ := h
  exact ⟨h3.1, fun V hV => hV.2.2 ⟨γ, h3.1⟩ ⟨O, a, h1, h2, h3⟩⟩

theorem as_N0 (γ : Ω ≃ₐ[RatFunc K] Ω) : γ ∈ N0 (Ω := Ω) y ↔ FixesMaximalUnramifiedOutside K y γ := by
  have := on_cpt (K := K) (Ω := Ω)
  have hC : IsClosed (N0 (Ω := Ω) y : Set (Ω ≃ₐ[RatFunc K] Ω)) := cl_closed y
  constructor
  · intro h
    refine ⟨cl_geo y h, fun V hV => ?_⟩
    have h1 : IsClosed ((V.map (Geo K Ω).subtype : Subgroup _) : Set (Ω ≃ₐ[RatFunc K] Ω)) := by
      rw [Subgroup.coe_map]
      exact (ge_geo_closed (K := K) (Ω := Ω)).isClosedEmbedding_subtypeVal.isClosedMap _
        (Subgroup.isClosed_of_isOpen V hV.2.1)
    obtain ⟨δ, h2, h3⟩ := cl_le (y := y) _ h1 (fun g hg => by
      obtain ⟨O, a, h1, h2, h3⟩ := hg
      exact ⟨⟨g, h3.1⟩, hV.2.2 _ ⟨O, a, h1, h2, h3⟩, rfl⟩) h
    obtain rfl : (δ : Ω ≃ₐ[RatFunc K] Ω) = γ := h3
    exact h2
  · rintro ⟨h, h'⟩
    have : TotallyDisconnectedSpace (PuncturedLineQuotientGroup (Ω := Ω) y) := AbsoluteGrothendieck.CurveSurfaceGroup.totallyDisconnectedSpace_quotient_of_isClosed₄ _ hC
    exact (QuotientGroup.eq_one_iff γ).1 (as_kill ((QuotientGroup.mk' (N0 (Ω := Ω) y)).comp (Geo K Ω).subtype)
      (QuotientGroup.continuous_mk.comp continuous_subtype_val) (fun δ hδ => mk_eq_one_of_mem_outsideInertia y hδ) ⟨γ, h⟩ h')

theorem as_grp : GroupProperty := by
  intro K _ _ Ω _ _ _ _ _ m y
  have := as_cpt (K := K) (Ω := Ω)
  let N : Subgroup (Geo K Ω) := (N0 (Ω := Ω) y).comap (Geo K Ω).subtype
  have hC : IsClosed (N : Set (Geo K Ω)) := (cl_closed y).preimage continuous_subtype_val
  have : TotallyDisconnectedSpace (Geo K Ω ⧸ N) := AbsoluteGrothendieck.CurveSurfaceGroup.totallyDisconnectedSpace_quotient_of_isClosed₄ _ hC
  exact ⟨Geo K Ω ⧸ N, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, this,
    QuotientGroup.mk' N, QuotientGroup.continuous_mk, QuotientGroup.mk'_surjective _,
    fun γ => (QuotientGroup.eq_one_iff γ).trans (as_N0 _)⟩

section
variable {F : Type} [Group F] [TopologicalSpace F] [IsTopologicalGroup F]
    [CompactSpace F] [T2Space F] [TotallyDisconnectedSpace F]

theorem as_dense (H : Subgroup F) (h : ∀ N : Subgroup F, N.Normal → IsOpen (N : Set F) → H ⊔ N = ⊤) :
    H.topologicalClosure = ⊤ := by
  refine top_unique fun f _ => ?_
  show f ∈ closure (H : Set F)
  rw [mem_closure_iff]
  intro U hU hf
  obtain ⟨N, hN⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one
    (U := (fun u : F => f * u) ⁻¹' U) (hU.preimage (by fun_prop)) (by simpa using hf)
  have h1 : f ∈ H ⊔ N.toSubgroup := by rw [h N.toSubgroup inferInstance N.isOpen]; trivial
  obtain ⟨a, ha, b, hb, rfl⟩ := Subgroup.mem_sup_of_normal_right.1 h1
  refine ⟨a, ?_, ha⟩
  have := hN (N.toSubgroup.inv_mem hb)
  simpa using this

theorem as_pre {m : ℕ} (x : Fin (m + 1) → F) (h1 : (List.ofFn x).prod = 1)
    (hF : ProfiniteSurfaceGroupLocal.FreeAll fun c : Fin m => x c.castSucc) : ProfiniteSurfaceGroupLocal.PreAll (g := 0) Fin.elim0 Fin.elim0 x := by
  have e : ∀ {P : Type} [Group P] (ξ : Fin (m + 1) → P), (List.ofFn ξ).prod = 1 →
      ξ (Fin.last m) = ((List.ofFn fun c : Fin m => ξ c.castSucc).prod)⁻¹ := fun ξ h => by
    rw [List.ofFn_succ', List.concat_eq_append, List.prod_append, List.prod_singleton] at h
    exact eq_inv_of_mul_eq_one_right h
  refine ⟨by simpa only [rel, List.ofFn_zero, List.prod_nil, one_mul] using h1, fun P _ _ a b ξ h => ?_⟩
  have h2 : (List.ofFn ξ).prod = 1 := by simpa only [rel, List.ofFn_zero, List.prod_nil, one_mul] using h
  obtain ⟨t, ⟨t1, t2⟩, t3⟩ := hF P fun c => ξ c.castSucc
  refine ⟨t, ⟨t1, fun i => i.elim0, fun i => i.elim0, fun c => ?_⟩, fun t' ht => t3 t' ⟨ht.1, fun c => ht.2.2.2 _⟩⟩
  induction c using Fin.lastCases with
  | cast c => exact t2 c
  | last =>
    rw [e x h1, e ξ h2, map_inv, map_list_prod, List.map_ofFn]
    congr 3
    exact funext t2
end

end
end AbsoluteGrothendieck.PuncturedLineGroup.LineFundamentalGroup
