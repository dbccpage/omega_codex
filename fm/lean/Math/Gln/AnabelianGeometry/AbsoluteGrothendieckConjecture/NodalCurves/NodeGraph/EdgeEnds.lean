import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.NodalCurves.NodeGraph.DoubleSides

namespace AbsoluteGrothendieck.MarkedGraphOfGroups
open AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights.CuspGroups₂ AbsoluteGrothendieck.ProcyclicUniformWeights.UniformWeights₂ AbsoluteGrothendieck.ProcyclicUniformWeights.OrthogonalProcyclicFiniteness₂ AbsoluteGrothendieck.ProPTreeDecomposition MulAction
noncomputable section
variable (p : ℕ) [Fact p.Prime]

section
variable {F D : Type} [Group F] [TopologicalSpace F] [IsTopologicalGroup F] [CompactSpace F] [T2Space F]
  [TotallyDisconnectedSpace F] [Group D] [TopologicalSpace D] [IsTopologicalGroup D] [CompactSpace D]
  [T2Space D] [TotallyDisconnectedSpace D] {k : ℕ} {c : Fin k → D}
  {V : Type} [TopologicalSpace V] [CompactSpace V] [T2Space V] [TotallyDisconnectedSpace V]
  [MulAction D V] [ContinuousSMul D V] {o t : procyclicCosetSpace c → V} {n : ℕ} {x : Fin n → F} {i i' : F →* D}

omit [TotallyDisconnectedSpace F] [CompactSpace F] [T2Space F] [CompactSpace D] [TotallyDisconnectedSpace D]
  [CompactSpace V] [TotallyDisconnectedSpace V] in
theorem not_stabilizerInConjImage_both (hdl : pre_Dlt x i i') (hT : isProfiniteTreeModP p c V o t) (hR : isReducedTree c V o t)
    (hm : ∀ s, MaxCyc (c s)) (v : V) : ¬ (stabilizerInConjImage i v ∧ stabilizerInConjImage i' v) := by
  rintro ⟨⟨s, hs⟩, ⟨s', hs'⟩⟩
  obtain ⟨b, w, hle⟩ := hdl _ s s' (isClosed_eq (continuous_id.smul continuous_const) continuous_const) hs hs'
  exact not_stabilizer_le_cyc p hT hR hm v _ hle

variable (hST : FixesTwoVerticesFixesEdge p) (hP : ProP p D) (hT : isProfiniteTreeModP p c V o t) (hR : isReducedTree c V o t)
  (hm : ∀ s, MaxCyc (c s)) (hnc : ∀ s s', s ≠ s' → ¬ ConjCyc (c s) (c s'))
  (hmal : ∀ (s : Fin k) (u : D), u ∉ Cyc (c s) → Cyc (c s) ⊓ Cyc (u * c s * u⁻¹) = ⊥)
  (τ : D ≃* D) (hτ : Continuous τ) (hinv : ∀ d, τ (τ d) = d) (σ : V → V) (hss : ∀ v, σ (σ v) = v)
  (hsg : ∀ (g : D) (v : V), σ (g • v) = τ g • σ v)
  (hst : ∀ (v : V) (d : D), d ∈ stabilizer D v ↔ τ d ∈ stabilizer D (σ v))
include hST hP hT hm hnc hmal hτ hinv hss hsg hst

omit [TotallyDisconnectedSpace F] [CompactSpace F] [T2Space F] in
theorem pre_cusp (hR : isReducedTree c V o t) (hdl : pre_Dlt x i i') (hτi : ∀ u, τ (i u) = i' u)
    (hτi' : ∀ u, τ (i' u) = i u) (hside : ∀ v : V, stabilizerInConjImage i v ∨ stabilizerInConjImage i' v) {b : Fin n} {tb : D}
    (htb : τ tb = tb⁻¹) (hrel : i (x b) = tb * i' (x b) * tb⁻¹) {s : Fin k} (hs : c s = i (x b)) :
    tb • σ (o (baseEdge c s)) = t (baseEdge c s) ∧ tb • σ (t (baseEdge c s)) = o (baseEdge c s) := by
  have h0 : tb • σ (o ⟨s, QuotientGroup.mk 1⟩) = t ⟨s, QuotientGroup.mk 1⟩ := by
    have hw : ∀ z ∈ Cyc (1 * c s * 1⁻¹), z • (tb • σ (o ⟨s, QuotientGroup.mk 1⟩)) =
        tb • σ (o ⟨s, QuotientGroup.mk 1⟩) := by
      intro z hz
      rw [one_mul, inv_one, mul_one, hs] at hz
      have h1 : τ z ∈ Cyc (i' (x b)) := by
        have := grp_map_mem τ.toMonoidHom hτ hz
        simpa [hτi] using this
      have h2 : tb * τ z * tb⁻¹ ∈ Cyc (i (x b)) := by
        have := conj_mem_cyc_conj_of_mem₂ tb h1
        rwa [← hrel] at this
      have h3 : tb * τ z * tb⁻¹ ∈ stabilizer D (o (⟨s, QuotientGroup.mk 1⟩ : procyclicCosetSpace c)) := by
        rw [mem_stabilizer_iff, ← hT.2.2.1]
        congr 1
        exact (smul_edge_eq_iff_mem_cyc s 1 _).2 (by rw [one_mul, inv_one, mul_one, hs]; exact h2)
      have h4 := (hst _ _).1 h3
      rw [map_mul, map_mul, map_inv, htb, hinv, inv_inv] at h4
      rw [smul_smul, show z * tb = tb * (tb⁻¹ * z * tb) by group, ← smul_smul, mem_stabilizer_iff.1 h4]
    rcases pre_ends p hST hP hT hm hnc hmal s 1 _ hw with h | h
    · exfalso
      rcases hside (o ⟨s, QuotientGroup.mk 1⟩) with h1 | h1
      · have h2 := stabilizerInConjImage_smul tb (stabilizerInConjImage_involution τ hinv hτi σ hst h1)
        rw [h] at h2
        exact not_stabilizerInConjImage_both p hdl hT hR hm _ ⟨h1, h2⟩
      · have h2 := stabilizerInConjImage_smul tb (stabilizerInConjImage_involution τ hinv hτi' σ hst h1)
        rw [h] at h2
        exact not_stabilizerInConjImage_both p hdl hT hR hm _ ⟨h2, h1⟩
    · exact h
  refine ⟨h0, ?_⟩
  show tb • σ (t ⟨s, QuotientGroup.mk 1⟩) = o ⟨s, QuotientGroup.mk 1⟩
  rw [← h0, hsg, hss, htb, smul_inv_smul]

omit [TotallyDisconnectedSpace F] [CompactSpace F] [T2Space F] in
theorem mirror_node_edge_ends {cc : F} (hτi : ∀ u, τ (i u) = i' u) {s s' : Fin k} (hs : c s = i cc)
    (hs' : c s' = i' cc) :
    (σ (o (baseEdge c s')) = o (baseEdge c s) ∧ σ (t (baseEdge c s')) = t (baseEdge c s)) ∨
      (σ (o (baseEdge c s')) = t (baseEdge c s) ∧ σ (t (baseEdge c s')) = o (baseEdge c s)) := by
  have hw : ∀ v : V, (v = o (baseEdge c s') ∨ v = t (baseEdge c s')) →
      σ v = o ⟨s, QuotientGroup.mk 1⟩ ∨ σ v = t ⟨s, QuotientGroup.mk 1⟩ := by
    intro v hv
    refine pre_ends p hST hP hT hm hnc hmal s 1 _ (fun z hz => ?_)
    rw [one_mul, inv_one, mul_one, hs] at hz
    have h1 : τ z ∈ Cyc (c s') := by
      have := grp_map_mem τ.toMonoidHom hτ hz
      simpa [hτi, hs'] using this
    have h2 : τ z • baseEdge c s' = baseEdge c s' := (smul_edge_eq_iff_mem_cyc s' 1 _).2 (by simpa using h1)
    have h3 : τ z ∈ stabilizer D v := by
      rw [mem_stabilizer_iff]
      rcases hv with rfl | rfl
      · rw [← hT.2.2.1, h2]
      · rw [← hT.2.2.2.1, h2]
    have h4 := (hst v _).1 h3
    rw [hinv] at h4
    exact h4
  have hne := pre_ne_ends p hT (baseEdge c s')
  rcases hw _ (Or.inl rfl) with h1 | h1 <;> rcases hw _ (Or.inr rfl) with h2 | h2
  · exact absurd (by rw [← hss (o _), h1, ← h2, hss]) hne
  · exact Or.inl ⟨h1, h2⟩
  · exact Or.inr ⟨h1, h2⟩
  · exact absurd (by rw [← hss (o _), h1, ← h2, hss]) hne
end
end
end AbsoluteGrothendieck.MarkedGraphOfGroups
