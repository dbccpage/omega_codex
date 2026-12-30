import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.NodalCurves.NodeGraph.DoubleTwoVertices

namespace AbsoluteGrothendieck.MarkedGraphOfGroups
open AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.ProcyclicUniformWeights.OrthogonalProcyclicFiniteness₂ AbsoluteGrothendieck.ProPTreeDecomposition MulAction
noncomputable section
variable (p : ℕ) [Fact p.Prime]

theorem pre_delta : pre_DeltaS p := by
  intro hPT F _ _ _ _ _ _ g n α β x hP hM D _ _ _ _ _ _ G A B i i' r t c0 hD0 H s s' hH h1 h2
  obtain ⟨j, rfl, rfl⟩ : ∃ j : Fin 2 → (F →* D), j 0 = i ∧ j 1 = i' := ⟨![i, i'], rfl, rfl⟩
  have hj : ∀ v : Fin 2, Continuous (j v) := Fin.forall_fin_two.2 ⟨hD0.2.2.1, hD0.2.2.2.1⟩
  obtain ⟨V, _, _, _, _, _, _, o, t', w, hT, hst, -, hne, -⟩ := hPT D 2 n (fun v => (j v).range)
    (fun _ => 1) (fun _ => 0) (fun e => (j 1 (x e))⁻¹) (fun e => j 0 (x e)) t
    (fun e => inv_mem ⟨x e, rfl⟩) (fun e => ⟨x e, rfl⟩) hD0.1
    (fun v => by
      rw [MonoidHom.coe_range]
      exact (isCompact_range (hj v)).isClosed)
    (fun e => by
      rw [hD0.2.2.2.2.2.2.2.2.1 e]
      group)
    (Fin.forall_fin_two.2 ⟨⟨c0, Or.inr rfl⟩, ⟨c0, Or.inl rfl⟩⟩)
    (two_vertex_double_connected p hD0)
    (fun P _ _ hP φ σ hφ h => two_vertex_double_presentation p hD0 P hP φ σ hφ fun e => by
      rw [← map_inv]
      exact h e)
  have hfix : ∀ (v : Fin 2) (a : D) (u : F), (a * j v u * a⁻¹) • a • w v = a • w v := by
    intro v a u
    have : j v u ∈ stabilizer D (w v) := by
      rw [hst]
      exact ⟨u, rfl⟩
    rw [← smul_smul, ← smul_smul, inv_smul_smul, mem_stabilizer_iff.1 this]
  have hvv : s • w 0 ≠ s' • w 1 := fun h =>
    absurd (hne 0 1 (s'⁻¹ * s) (by rw [← smul_smul, h, inv_smul_smul])) (by decide)
  obtain ⟨⟨b, q⟩, -, he⟩ := Top.fixesTwoVerticesFixesEdge_holds p D n _ V o t' hD0.1 hT H _ _ hH hvv (fun z hz => by
    constructor
    · obtain ⟨u, rfl⟩ := h1 z hz
      exact hfix 0 s u
    · obtain ⟨u, rfl⟩ := h2 z hz
      exact hfix 1 s' u)
  induction q using QuotientGroup.induction_on with
  | H a => exact ⟨b, a, fun z hz => (smul_edge_eq_iff_mem_cyc (c := fun e => j 0 (x e)) b a z).1 (he z hz)⟩
end
end AbsoluteGrothendieck.MarkedGraphOfGroups
