import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.NodalCurves.NodeGraph.TreeFixedVertices

namespace AbsoluteGrothendieck.MarkedGraphOfGroups
open AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights.CuspGroups₂ AbsoluteGrothendieck.ProcyclicUniformWeights.UniformWeights₂ AbsoluteGrothendieck.ProcyclicUniformWeights.OrthogonalProcyclicFiniteness₂ AbsoluteGrothendieck.ProPTreeDecomposition MulAction
noncomputable section
variable (p : ℕ) [Fact p.Prime]

def stabilizerInConjImage {F D V : Type} [Group F] [Group D] [MulAction D V] (j : F →* D) (v : V) : Prop :=
  ∃ s : D, ∀ z ∈ stabilizer D v, ∃ u : F, z = s * j u * s⁻¹

section
variable {F D V : Type} [Group F] [Group D] [MulAction D V]

theorem stabilizerInConjImage_smul {j : F →* D} {v : V} (g : D) (h : stabilizerInConjImage j v) : stabilizerInConjImage j (g • v) := by
  obtain ⟨s, hs⟩ := h
  refine ⟨g * s, fun z hz => ?_⟩
  have h1 : g⁻¹ * z * g ∈ stabilizer D v := by
    rw [mem_stabilizer_iff, ← smul_smul, ← smul_smul, mem_stabilizer_iff.1 hz, inv_smul_smul]
  obtain ⟨u, hu⟩ := hs _ h1
  exact ⟨u, by rw [mul_inv_rev, show z = g * (g⁻¹ * z * g) * g⁻¹ by group, hu]; group⟩

theorem stabilizerInConjImage_smul_iff {j : F →* D} {v : V} (g : D) : stabilizerInConjImage j (g • v) ↔ stabilizerInConjImage j v :=
  ⟨fun h => by simpa using stabilizerInConjImage_smul g⁻¹ h, stabilizerInConjImage_smul g⟩

theorem stabilizerInConjImage_involution {j j' : F →* D} (τ : D ≃* D) (hinv : ∀ d, τ (τ d) = d) (hj : ∀ u, τ (j u) = j' u)
    (σ : V → V) (hst : ∀ (v : V) (d : D), d ∈ stabilizer D v ↔ τ d ∈ stabilizer D (σ v)) {v : V}
    (h : stabilizerInConjImage j v) : stabilizerInConjImage j' (σ v) := by
  obtain ⟨s, hs⟩ := h
  refine ⟨τ s, fun z hz => ?_⟩
  have h1 : τ z ∈ stabilizer D v := (hst v (τ z)).2 (by rwa [hinv])
  obtain ⟨u, hu⟩ := hs _ h1
  refine ⟨u, ?_⟩
  rw [← hinv z, hu, map_mul, map_mul, map_inv, hj]
end

section
variable {F D : Type} [Group F] [TopologicalSpace F] [IsTopologicalGroup F] [CompactSpace F] [T2Space F]
  [TotallyDisconnectedSpace F] [Group D] [TopologicalSpace D] [IsTopologicalGroup D] [CompactSpace D]
  [T2Space D] [TotallyDisconnectedSpace D] {V : Type} [TopologicalSpace V] [T2Space V] [MulAction D V]
  [ContinuousSMul D V] {n : ℕ} {x : Fin n → F} {i i' : F →* D}

def pre_Dlt (x : Fin n → F) (i i' : F →* D) : Prop :=
  ∀ (H : Subgroup D) (s s' : D), IsClosed (H : Set D) → (∀ z ∈ H, ∃ u : F, z = s * i u * s⁻¹) →
    (∀ z ∈ H, ∃ u : F, z = s' * i' u * s'⁻¹) → ∃ (b : Fin n) (w : D), H ≤ Cyc (w * i (x b) * w⁻¹)

omit [TotallyDisconnectedSpace F] [TotallyDisconnectedSpace D] in
theorem pre_node (hdl : pre_Dlt x i i') (r0 : D →* F) (hr0 : Continuous r0) (hri : ∀ z, r0 (i z) = z)
    (hri' : ∀ z, r0 (i' z) = z) (hi : Continuous i) (hi' : Continuous i') {cc : F} (hcc : cc ∉ Cusp x)
    (v : V) : ((∀ z ∈ Cyc (i cc), z ∈ stabilizer D v) → ¬ stabilizerInConjImage i' v) ∧
      ((∀ z ∈ Cyc (i' cc), z ∈ stabilizer D v) → ¬ stabilizerInConjImage i v) := by
  have key : ∀ (j : F →* D), Continuous j → (∀ z, r0 (j z) = z) → ∀ (s s' : D),
      (∀ z ∈ Cyc (j cc), ∃ u : F, z = s * i u * s⁻¹) → (∀ z ∈ Cyc (j cc), ∃ u : F, z = s' * i' u * s'⁻¹) → False := by
    intro j hj hrj s s' h1 h2
    obtain ⟨b, w, hle⟩ := hdl _ s s' (Subgroup.isClosed_topologicalClosure _) h1 h2
    have h3 := grp_map_mem r0 hr0 (hle (grp_self (j cc)))
    rw [hrj, map_mul, map_mul, map_inv, hri] at h3
    exact hcc ⟨b, r0 w, h3⟩
  have hin : ∀ (j : F →* D), Continuous j → ∀ z ∈ Cyc (j cc), ∃ u, z = 1 * j u * 1⁻¹ := by
    intro j hj z hz
    rw [grp_cyc_map j hj] at hz
    obtain ⟨u, -, rfl⟩ := hz
    exact ⟨u, by group⟩
  refine ⟨fun h ⟨s', hs'⟩ => key i hi hri 1 s' (hin i hi) (fun z hz => hs' z (h z hz)),
    fun h ⟨s, hs⟩ => key i' hi' hri' s 1 (fun z hz => hs z (h z hz)) (hin i' hi')⟩
end
end
end AbsoluteGrothendieck.MarkedGraphOfGroups
