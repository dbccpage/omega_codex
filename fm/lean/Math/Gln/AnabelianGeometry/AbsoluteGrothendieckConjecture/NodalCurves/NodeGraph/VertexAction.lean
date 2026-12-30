import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.NodalCurves.NodeGraph.TreeFixedVertices

namespace AbsoluteGrothendieck.MarkedGraphOfGroups
open AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights.CuspGroups₂ AbsoluteGrothendieck.ProcyclicUniformWeights.UniformWeights₂ AbsoluteGrothendieck.ProcyclicUniformWeights.OrthogonalProcyclicFiniteness₂ AbsoluteGrothendieck.ProPTreeDecomposition MulAction
noncomputable section
variable (p : ℕ) [Fact p.Prime]

section
variable {D : Type} [Group D] [TopologicalSpace D] [IsTopologicalGroup D] [CompactSpace D] [T2Space D]
  [TotallyDisconnectedSpace D] {k : ℕ} {c : Fin k → D}
  {V : Type} [TopologicalSpace V] [CompactSpace V] [T2Space V] [TotallyDisconnectedSpace V]
  [MulAction D V] [ContinuousSMul D V] {o t : procyclicCosetSpace c → V}

theorem pre_sig (hMV : EdgeClassIsoMapsStabilisers p) (hST : FixesTwoVerticesFixesEdge p) (G : ℕ) (A B : Fin G → (⊤ : Subgroup D))
    (hP : ProP p D) (hS : SurfSys p ⊤ G A B) (hT : isProfiniteTreeModP p c V o t) (hR : isReducedTree c V o t)
    (hm : ∀ s, MaxCyc (c s)) (hN : NoPartIsCoboundary p c o t) (τ : D ≃* D) (hτ : Continuous τ)
    (hinv : ∀ d, τ (τ d) = d) (ε : Fin k ≃ Fin k) (hε : ∀ s, ConjCyc (c (ε s)) (τ (c s))) :
    ∃ σ : V → V, (∀ v, σ (σ v) = v) ∧ (∀ (g : D) (v : V), σ (g • v) = τ g • σ v) ∧
      ∀ (v : V) (d : D), d ∈ stabilizer D v ↔ τ d ∈ stabilizer D (σ v) := by
  choose σ hσ using fun v => hMV D G A B k c V o t D k c V o t τ ε hP hS hT hm hN hT hτ hε v
  have hcl : ∀ v : V, IsClosed ((stabilizer D v : Subgroup D) : Set D) := fun v =>
    isClosed_eq (continuous_id.smul continuous_const) continuous_const
  let Γ : V → Subgroup D := fun v => (stabilizer D v).comap τ.toMonoidHom
  have hΓc : ∀ v, IsClosed (Γ v : Set D) := fun v =>
    (isClosed_eq (continuous_id.smul continuous_const) continuous_const).preimage hτ
  have hΓnp : ∀ v z, ¬ Γ v ≤ Cyc z := by
    intro v z hle
    refine not_stabilizer_le_cyc p hT hR hm v (τ z) (fun d hd => ?_)
    have h1 : τ d ∈ Γ v := by
      show τ (τ d) ∈ stabilizer D v
      rwa [hinv]
    have h2 := grp_map_mem τ.toMonoidHom hτ (hle h1)
    simp only [MulEquiv.coe_toMonoidHom, hinv] at h2
    exact h2
  have hfix : ∀ v, ∀ g ∈ Γ v, g • σ v = σ v := fun v g hg => by
    have := hσ v (τ g) hg
    rwa [hinv] at this
  have hU : ∀ v (w w' : V), (∀ g ∈ Γ v, g • w = w) → (∀ g ∈ Γ v, g • w' = w') → w = w' :=
    fun v w w' h h' => pre_uniq p hST hP hT (Γ v) (hΓc v) (hΓnp v) h h'
  have hss : ∀ v, σ (σ v) = v := by
    intro v
    refine (pre_uniq p hST hP hT _ (hcl v) (not_stabilizer_le_cyc p hT hR hm v) (v := v) (fun g hg => hg)
      (fun g hg => hfix (σ v) g (hσ v g hg))).symm
  refine ⟨σ, hss, fun g v => hU (g • v) _ _ (hfix (g • v)) (fun z hz => ?_), fun v d => ⟨hσ v d, fun h => ?_⟩⟩
  · have hz' : τ z • g • v = g • v := hz
    have h1 : g⁻¹ * τ z * g ∈ stabilizer D v := by
      rw [mem_stabilizer_iff, ← smul_smul, ← smul_smul, hz', inv_smul_smul]
    have h2 := hσ v _ h1
    rw [map_mul, map_mul, map_inv, hinv] at h2
    rw [smul_smul, show z * τ g = τ g * ((τ g)⁻¹ * z * τ g) by group, ← smul_smul, h2]
  · have := hσ (σ v) (τ d) h
    rw [hinv, hss] at this
    exact this
end
end
end AbsoluteGrothendieck.MarkedGraphOfGroups
