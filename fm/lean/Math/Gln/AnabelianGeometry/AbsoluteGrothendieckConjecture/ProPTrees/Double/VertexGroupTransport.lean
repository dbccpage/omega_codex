import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ProPTrees.Assembly.NodeFamilyGraph

namespace AbsoluteGrothendieck.ProPTreeDecomposition.DoubleActionExtension
open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.ProcyclicUniformWeights.UniformWeights₂ AbsoluteGrothendieck.CuspedSurfaceGroupWeights.CuspGroups₂
noncomputable section
variable (p : ℕ) [Fact p.Prime]

theorem map_surface_relator₂ {G G' : Type} [Group G] [Group G'] (f : G →* G') {g n : ℕ} (α β : Fin g → G)
    (x : Fin n → G) : f (rel α β x) = rel (fun j => f (α j)) (fun j => f (β j)) (fun c => f (x c)) := by
  unfold rel
  rw [map_mul, map_list_prod, map_list_prod, List.map_ofFn, List.map_ofFn]
  congr 3
  funext j
  simp

theorem mark_equiv {G G' : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [Group G']
    [TopologicalSpace G'] [IsTopologicalGroup G'] (e : G ≃* G') (he : Continuous e)
    (he' : Continuous e.symm) {g n : ℕ} {α β : Fin g → G} {x : Fin n → G} (h : MarkSys p α β x) :
    MarkSys p (fun j => e (α j)) (fun j => e (β j)) (fun c => e (x c)) := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  refine ⟨h1, h2, ?_, fun P _ _ hP a b ξ hr => ?_⟩
  · have := map_surface_relator₂ (e : G →* G') α β x
    rw [h3, map_one] at this
    exact this.symm
  · obtain ⟨t, ⟨ht, ha, hb, hx⟩, hu⟩ := h4 P hP a b ξ hr
    refine ⟨t.comp (e.symm : G' →* G), ⟨ht.comp_continuous he', fun j => by simp [ha], fun j => by simp [hb],
      fun j => by simp [hx]⟩, ?_⟩
    rintro t' ⟨ht', ha', hb', hx'⟩
    have := hu (t'.comp (e : G →* G')) ⟨ht'.comp_continuous he, ha', hb', hx'⟩
    rw [← this]
    ext z
    simp

section
variable {F D : Type} [Group F] [TopologicalSpace F] [IsTopologicalGroup F] [CompactSpace F] [T2Space F]
  [Group D] [TopologicalSpace D] [IsTopologicalGroup D] [CompactSpace D] [T2Space D]

theorem mem_cyc_of_coe_mem_cyc₂ (S : Subgroup F) (hS : IsClosed (S : Set F)) {a b : S} (h : (a : F) ∈ Cyc (b : F)) :
    a ∈ Cyc b := by
  have : CompactSpace S := isCompact_iff_compactSpace.1 hS.isCompact
  have e := grp_cyc_map S.subtype continuous_subtype_val b
  rw [Subgroup.subtype_apply] at e
  rw [e] at h
  obtain ⟨a', ha', h'⟩ := h
  rwa [← Subtype.ext h']

theorem conjCyc_map₂ (f : F →* D) (hf : Continuous f) {a b : F} (h : ConjCyc a b) : ConjCyc (f a) (f b) := by
  obtain ⟨s, hs⟩ := h
  refine ⟨f s, ?_⟩
  rw [← map_inv, ← map_mul, ← map_mul, grp_cyc_map f hf, grp_cyc_map f hf, hs]

theorem subgroupMap_bijective_of_le_conj_section (j : F →* D) (r : D →* F) (hrj : ∀ u, r (j u) = u) (S : Subgroup D) (s : D)
    (hS : ∀ z ∈ S, ∃ u, z = s * j u * s⁻¹) : Function.Bijective (r.subgroupMap S) := by
  refine ⟨(injective_iff_map_eq_one _).2 fun z hz => ?_, r.subgroupMap_surjective S⟩
  obtain ⟨u, hu⟩ := hS z z.2
  have h1 : r z = 1 := congrArg Subtype.val hz
  rw [hu, map_mul, map_mul, hrj, map_inv] at h1
  have : u = 1 := by
    calc u = (r s)⁻¹ * (r s * u * (r s)⁻¹) * r s := by group
      _ = 1 := by rw [h1]; group
  apply Subtype.ext
  rw [hu, this]
  simp

theorem markSys_subgroupMap (r : D →* F) (hr : Continuous r) (S : Subgroup D) (hS : IsClosed (S : Set D))
    (hb : Function.Bijective (r.subgroupMap S)) {g n : ℕ} {α β : Fin g → S} {y : Fin n → S}
    (h : MarkSys p α β y) : IsClosed ((S.map r : Subgroup F) : Set F) ∧
      MarkSys p (fun j => r.subgroupMap S (α j)) (fun j => r.subgroupMap S (β j))
        (fun c => r.subgroupMap S (y c)) := by
  have : CompactSpace S := isCompact_iff_compactSpace.1 hS.isCompact
  have hc : Continuous (r.subgroupMap S) := (hr.comp continuous_subtype_val).subtype_mk _
  refine ⟨by rw [Subgroup.coe_map]; exact (hS.isCompact.image hr).isClosed, ?_⟩
  exact mark_equiv p (MulEquiv.ofBijective _ hb) hc
    (Continuous.continuous_symm_of_equiv_compact_to_t2 (f := (MulEquiv.ofBijective _ hb).toEquiv) hc) h

theorem exists_conj_mem_map_retraction_iff (j : F →* D) (r : D →* F) (hrj : ∀ u, r (j u) = u) (S : Subgroup D) (s : D)
    (hS : ∀ z ∈ S, ∃ u, z = s * j u * s⁻¹) (T : MulAut F) (φ : MulAut D) (s0 γ : D)
    (hφ : ∀ u, φ (j u) = s0 * j (T u) * s0⁻¹) (hγ : ∀ z, γ * φ z * γ⁻¹ ∈ S ↔ z ∈ S) :
    ∃ f : F, ∀ d, f * T d * f⁻¹ ∈ S.map r ↔ d ∈ S.map r := by
  have key : ∀ z ∈ S, (r γ * r (φ s) * r s0 * (T (r s))⁻¹) * T (r z) *
      (r γ * r (φ s) * r s0 * (T (r s))⁻¹)⁻¹ = r (γ * φ z * γ⁻¹) := by
    intro z hz
    obtain ⟨u, rfl⟩ := hS z hz
    simp only [map_mul, map_inv, hφ, hrj]
    group
  refine ⟨r γ * r (φ s) * r s0 * (T (r s))⁻¹, fun d => ⟨?_, ?_⟩⟩
  · rintro ⟨z', hz', h⟩
    have hz : φ.symm (γ⁻¹ * z' * γ) ∈ S := by
      rw [← hγ, MulEquiv.apply_symm_apply]
      simpa [mul_assoc] using hz'
    refine ⟨_, hz, ?_⟩
    have h2 := key _ hz
    rw [MulEquiv.apply_symm_apply, show γ * (γ⁻¹ * z' * γ) * γ⁻¹ = z' by group, h] at h2
    exact T.injective (mul_left_cancel (mul_right_cancel h2))
  · rintro ⟨z, hz, rfl⟩
    exact ⟨_, (hγ z).2 hz, (key z hz).symm⟩
end
end
end AbsoluteGrothendieck.ProPTreeDecomposition.DoubleActionExtension
