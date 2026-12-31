import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.NodalCurves.NodeGraph.TreeStabilisers
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.NodalCurves.NodeGraph.VertexMirror

namespace AbsoluteGrothendieck.MarkedGraphOfGroups
open AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.ProcyclicUniformWeights.OrthogonalProcyclicFiniteness₂ AbsoluteGrothendieck.ProPTreeDecomposition MulAction
noncomputable section
variable (p : ℕ) [Fact p.Prime]

section
variable {F D : Type} [Group F] [Group D] [TopologicalSpace D] [IsTopologicalGroup D]
  {V : Type} [TopologicalSpace V] [MulAction D V] {k : ℕ} {c : Fin k → D} {o t : procyclicCosetSpace c → V}
  {R : ℕ} {rr : Fin R → V}

theorem edge_group_fixes_ends (hT : isProfiniteTreeModP p c V o t) (f : Fin k × Bool) (z : D) (hz : z ∈ Cyc (c f.1)) :
    z • baseEdgeEndpoint c o t f = baseEdgeEndpoint c o t f := by
  have h0 : z • baseEdge c f.1 = baseEdge c f.1 := (smul_edge_eq_iff_mem_cyc f.1 1 z).2 (by simpa using hz)
  obtain ⟨s, _ | _⟩ := f
  · show z • o _ = o _
    rw [← hT.2.2.1, h0]
  · show z • t _ = t _
    rw [← hT.2.2.2.1, h0]

variable {ωs : Fin k × Bool → Fin R} {xs : Fin k × Bool → D} (τ : D ≃* D) (σ : V → V) (σb : Fin R → Fin R)
  (h : Fin R → D) (r0 : D →* F) (hrτ : ∀ d, r0 (τ d) = r0 d)
include hrτ

theorem pre_fold (hRe : ∀ f, xs f • rr (ωs f) = baseEdgeEndpoint c o t f)
    (hfold : ∀ (ω ω' : Fin R) (x y : D), σ (x • rr ω) = y • rr ω' →
      σb ω = ω' ∧ y⁻¹ * τ x * h ω ∈ stabilizer D (rr ω'))
    (f f'' : Fin k × Bool) (g : D) (hg : r0 g = 1) (he : σ (baseEdgeEndpoint c o t f) = g • baseEdgeEndpoint c o t f'') :
    σb (ωs f) = ωs f'' ∧ (r0 (xs f''))⁻¹ * r0 (xs f) * r0 (h (ωs f)) ∈ (stabilizer D (rr (ωs f''))).map r0 := by
  rw [← hRe f, ← hRe f'', smul_smul] at he
  obtain ⟨e1, e2⟩ := hfold _ _ _ _ he
  exact ⟨e1, _, e2, by simp only [map_mul, map_inv, hrτ, hg, one_mul]⟩

omit [TopologicalSpace D] [IsTopologicalGroup D] [TopologicalSpace V] in
theorem pre_push_conj (hinv : ∀ d, τ (τ d) = d)
    (hbst : ∀ ω (d : D), d ∈ stabilizer D (rr ω) ↔ (h ω)⁻¹ * τ d * h ω ∈ stabilizer D (rr (σb ω)))
    (ω : Fin R) (d : F) :
    d ∈ (stabilizer D (rr ω)).map r0 ↔ (r0 (h ω))⁻¹ * d * r0 (h ω) ∈ (stabilizer D (rr (σb ω))).map r0 := by
  constructor
  · rintro ⟨z, hz, rfl⟩
    exact ⟨_, (hbst ω z).1 hz, by simp only [map_mul, map_inv, hrτ]⟩
  · rintro ⟨z', hz', he⟩
    refine ⟨τ (h ω * z' * (h ω)⁻¹), (hbst ω _).2 ?_, ?_⟩
    · rw [hinv]
      rw [show (h ω)⁻¹ * (h ω * z' * (h ω)⁻¹) * h ω = z' by group]
      exact hz'
    · rw [hrτ, map_mul, map_mul, map_inv, he]
      group
end
end
end AbsoluteGrothendieck.MarkedGraphOfGroups
