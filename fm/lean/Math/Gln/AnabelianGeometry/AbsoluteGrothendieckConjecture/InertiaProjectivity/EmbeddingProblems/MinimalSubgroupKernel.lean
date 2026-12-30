import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.InertiaProjectivity.EmbeddingProblems.MinimalClosedSubgroup

namespace AbsoluteGrothendieck.InertiaProjectiveLifting.CentralGaschutzEmbedding

theorem ker_mem_open_normal_of_minimal (p : ℕ) {E T : Type} [Group E] [TopologicalSpace E] [IsTopologicalGroup E]
    [CompactSpace E] [Group T] [TopologicalSpace T] [T2Space T] (π : E →* T) (hc : Continuous π)
    (hP : ∀ N : Subgroup π.ker, IsOpen (N : Set π.ker) → N.Normal → ∃ n : ℕ, N.index = p ^ n)
    (hL : ∀ (P' P : Type) [Group P'] [Group P] [Finite P'] (q : P' →* P), Function.Surjective q →
      IsPGroup p q.ker → ∀ φ : T →* P, IsLocallyConstant φ →
      ∃ φ' : T →* P', IsLocallyConstant φ' ∧ ∀ h, q (φ' h) = φ h)
    (S : Subgroup E) (hS : Minimal (· ∈ closedSurjectingSubgroups π) S) (W : Subgroup E) [hWn : W.Normal]
    (hW : IsOpen (W : Set E)) (k : E) (hkS : k ∈ S) (hk : π k = 1) : k ∈ W := by
  have hScl : IsClosed (S : Set E) := hS.prop.1
  have : CompactSpace S := isCompact_iff_compactSpace.mp hScl.isCompact
  let πS : S →* T := π.comp S.subtype
  have hπSc : Continuous πS := hc.comp continuous_subtype_val
  have hπSs : Function.Surjective πS := fun σ => by
    obtain ⟨e, he, h⟩ := hS.prop.2 σ
    exact ⟨⟨e, he⟩, h⟩
  let μ : S →* S.map (QuotientGroup.mk' W) := (QuotientGroup.mk' W).subgroupMap S
  have hμs : Function.Surjective μ := (QuotientGroup.mk' W).subgroupMap_surjective S
  have hμ1 : ∀ s : S, μ s = 1 ↔ (s : E) ∈ W := fun s => by
    rw [← QuotientGroup.eq_one_iff, Subtype.ext_iff]
    rfl
  have : Finite (E ⧸ W) := Subgroup.quotient_finite_of_isOpen W hW
  have hμlc : IsLocallyConstant μ :=
    min_lc μ (W.subgroupOf S) (hW.preimage continuous_subtype_val) fun v hv => (hμ1 v).2 hv
  let Kb : Subgroup (S.map (QuotientGroup.mk' W)) := πS.ker.map μ
  have hKbn : Kb.Normal := Subgroup.Normal.map inferInstance μ hμs
  let q : S.map (QuotientGroup.mk' W) →* S.map (QuotientGroup.mk' W) ⧸ Kb := QuotientGroup.mk' Kb
  have hqs : Function.Surjective q := QuotientGroup.mk'_surjective Kb
  have hqk : q.ker = Kb := QuotientGroup.ker_mk' Kb
  obtain ⟨n, hn⟩ := hP (W.subgroupOf π.ker) (hW.preimage continuous_subtype_val) inferInstance
  have hpg : IsPGroup p q.ker := by
    rw [hqk]
    rintro ⟨y, x, hx, rfl⟩
    refine ⟨n, ?_⟩
    have hx' : (x : E) ∈ π.ker := hx
    have h1 := (W.subgroupOf π.ker).pow_index_mem ⟨(x : E), hx'⟩
    rw [hn] at h1
    have h2 : ((x ^ p ^ n : S) : E) ∈ W := h1
    rw [Subtype.ext_iff]
    show (μ x) ^ p ^ n = 1
    rw [← map_pow]
    exact (hμ1 _).2 h2
  have hker : πS.ker ≤ (q.comp μ).ker := fun x hx => by
    rw [MonoidHom.mem_ker, MonoidHom.comp_apply, ← MonoidHom.mem_ker, hqk]
    exact ⟨x, hx, rfl⟩
  let φ : T →* S.map (QuotientGroup.mk' W) ⧸ Kb := πS.liftOfSurjective hπSs ⟨q.comp μ, hker⟩
  have hφ : ∀ s : S, φ (πS s) = q (μ s) := fun s =>
    MonoidHom.liftOfRightInverse_comp_apply _ _ _ ⟨q.comp μ, hker⟩ s
  have hquot : Topology.IsQuotientMap πS := Topology.IsQuotientMap.of_surjective_continuous hπSs hπSc
  have hφlc : IsLocallyConstant φ := by
    intro s
    rw [← hquot.isOpen_preimage]
    have : πS ⁻¹' (φ ⁻¹' s) = μ ⁻¹' (q ⁻¹' s) := by
      ext x
      simp only [Set.mem_preimage, hφ]
    rw [this]
    exact hμlc _
  obtain ⟨φ', hφ'lc, hφ'⟩ := hL _ _ q hqs hpg φ hφlc
  let S2 : Subgroup S := μ.eqLocus (φ'.comp πS)
  have hS2closed : IsClosed (S2 : Set S) := by
    have hl : IsLocallyConstant (fun s : S => (μ s, φ' (πS s))) :=
      hμlc.prodMk (hφ'lc.comp_continuous hπSc)
    have := hl {x | x.1 = x.2}ᶜ
    rw [Set.preimage_compl, isOpen_compl_iff] at this
    exact this
  have hmem : S2.map S.subtype ∈ closedSurjectingSubgroups π := by
    refine ⟨?_, ?_⟩
    · rw [Subgroup.coe_map]
      exact hScl.isClosedEmbedding_subtypeVal.isClosedMap _ hS2closed
    · intro σ
      obtain ⟨s, hs⟩ := hπSs σ
      have h1 : q ((μ s)⁻¹ * φ' σ) = 1 := by
        rw [map_mul, map_inv, hφ', ← hs, hφ, inv_mul_cancel]
      rw [← MonoidHom.mem_ker, hqk] at h1
      obtain ⟨x, hx, hxe⟩ := h1
      have hx1 : πS x = 1 := hx
      refine ⟨((s * x : S) : E), ⟨s * x, ?_, rfl⟩, ?_⟩
      · show μ (s * x) = φ' (πS (s * x))
        rw [map_mul, map_mul, hx1, mul_one, hs, hxe, mul_inv_cancel_left]
      · show πS (s * x) = σ
        rw [map_mul, hx1, mul_one, hs]
  have hle : S2.map S.subtype ≤ S := by
    rintro _ ⟨x, _, rfl⟩
    exact x.2
  have hge : S ≤ S2.map S.subtype := hS.le_of_le hmem hle
  obtain ⟨x, hx, hxk⟩ := hge hkS
  have hx2 : μ x = φ' (πS x) := hx
  have hx3 : πS x = 1 := by
    show π (S.subtype x) = 1
    rw [hxk, hk]
  rw [hx3, map_one, hμ1] at hx2
  have : (x : E) = k := hxk
  rwa [this] at hx2

end AbsoluteGrothendieck.InertiaProjectiveLifting.CentralGaschutzEmbedding
