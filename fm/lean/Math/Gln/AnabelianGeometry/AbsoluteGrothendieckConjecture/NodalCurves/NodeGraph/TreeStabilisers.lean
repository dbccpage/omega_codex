import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.NodalCurves.NodeGraph.Statements
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.NodalCurves.InducedIsomorphisms.ExtensionFunctoriality

namespace AbsoluteGrothendieck.MarkedGraphOfGroups
open AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights.CuspGroups₂ AbsoluteGrothendieck.ProcyclicUniformWeights.UniformWeights₂ AbsoluteGrothendieck.ProcyclicUniformWeights.OrthogonalProcyclicFiniteness₂ AbsoluteGrothendieck.ProPTreeDecomposition MulAction
noncomputable section
variable (p : ℕ) [Fact p.Prime]

section
variable {D : Type} [Group D] [TopologicalSpace D] [IsTopologicalGroup D] [CompactSpace D] [T2Space D]
  [TotallyDisconnectedSpace D] {k : ℕ} {c : Fin k → D}
  {V : Type} [TopologicalSpace V] [CompactSpace V] [T2Space V] [TotallyDisconnectedSpace V]
  [MulAction D V] [ContinuousSMul D V] {o t : procyclicCosetSpace c → V}

omit [CompactSpace D] [T2Space D] [TotallyDisconnectedSpace D] in
theorem smul_edge_eq_iff_mem_cyc (s : Fin k) (x z : D) :
    z • (⟨s, QuotientGroup.mk x⟩ : procyclicCosetSpace c) = ⟨s, QuotientGroup.mk x⟩ ↔ z ∈ Cyc (x * c s * x⁻¹) := by
  have e : z • (⟨s, QuotientGroup.mk x⟩ : procyclicCosetSpace c) = ⟨s, QuotientGroup.mk (z * x)⟩ := rfl
  rw [e]
  constructor
  · intro h
    have h1 : (QuotientGroup.mk (z * x) : D ⧸ Cyc (c s)) = QuotientGroup.mk x := eq_of_heq (Sigma.mk.inj_iff.1 h).2
    rw [QuotientGroup.eq] at h1
    have h2 := conj_mem_cyc_conj_of_mem₂ x h1
    rw [show x * ((z * x)⁻¹ * x) * x⁻¹ = z⁻¹ by group] at h2
    simpa using inv_mem h2
  · intro h
    have h2 := conj_mem_cyc_conj_of_mem₂ x⁻¹ (inv_mem h)
    rw [show x⁻¹ * z⁻¹ * x⁻¹⁻¹ = (z * x)⁻¹ * x by group,
      show x⁻¹ * (x * c s * x⁻¹) * x⁻¹⁻¹ = c s by group] at h2
    rw [(QuotientGroup.eq (s := Cyc (c s))).2 h2]

omit [CompactSpace D] [T2Space D] [TotallyDisconnectedSpace D] [CompactSpace V] [T2Space V]
  [TotallyDisconnectedSpace V] [ContinuousSMul D V] in
theorem pre_base (hT : isProfiniteTreeModP p c V o t) (hR : isReducedTree c V o t) (w : V) :
    ∃ (s : Fin k) (x : D) (w0 : V), w = x • w0 ∧ (∀ d ∈ Cyc (c s), d • w0 = w0) ∧
      ∃ y ∉ Cyc (c s), y • w0 = w0 := by
  have hfe : ∀ (s : Fin k), ∀ d ∈ Cyc (c s), d • baseEdge c s = baseEdge c s := fun s d hd =>
    (smul_edge_eq_iff_mem_cyc s 1 d).2 (by simpa using hd)
  have hx : ∀ (s : Fin k) (x : D), (⟨s, QuotientGroup.mk x⟩ : procyclicCosetSpace c) = x • baseEdge c s := fun s x => by
    show (⟨s, QuotientGroup.mk x⟩ : procyclicCosetSpace c) = (⟨s, QuotientGroup.mk (x * 1)⟩ : procyclicCosetSpace c)
    rw [mul_one]
  rcases hT.2.2.2.2.1 w with ⟨⟨s, q⟩, he⟩ | ⟨⟨s, q⟩, he⟩
  · induction q using QuotientGroup.induction_on with
    | H x =>
      refine ⟨s, x, o (baseEdge c s), by rw [← he, hx, hT.2.2.1], fun d hd => ?_, (hR s).1⟩
      rw [← hT.2.2.1, hfe s d hd]
  · induction q using QuotientGroup.induction_on with
    | H x =>
      refine ⟨s, x, t (baseEdge c s), by rw [← he, hx, hT.2.2.2.1], fun d hd => ?_, (hR s).2⟩
      rw [← hT.2.2.2.1, hfe s d hd]

omit [CompactSpace D] [T2Space D] [TotallyDisconnectedSpace D] [CompactSpace V] [T2Space V]
  [TotallyDisconnectedSpace V] [ContinuousSMul D V] in
theorem not_stabilizer_le_cyc (hT : isProfiniteTreeModP p c V o t) (hR : isReducedTree c V o t) (hm : ∀ s, MaxCyc (c s)) (v : V) (z : D) :
    ¬ stabilizer D v ≤ Cyc z := by
  intro hle
  obtain ⟨s, x, w0, rfl, h1, y, hy, hy0⟩ := pre_base p hT hR v
  have hc : ∀ d : D, d • w0 = w0 → d ∈ Cyc (x⁻¹ * z * x⁻¹⁻¹) := by
    intro d hd
    have h2 : x * d * x⁻¹ ∈ stabilizer D (x • w0) := by
      rw [mem_stabilizer_iff, ← smul_smul, ← smul_smul, inv_smul_smul, hd]
    have h3 := conj_mem_cyc_conj_of_mem₂ x⁻¹ (hle h2)
    rwa [show x⁻¹ * (x * d * x⁻¹) * x⁻¹⁻¹ = d by group] at h3
  have h4 := (hm s).2 _ (grp_le_of_mem (hc _ (h1 _ (grp_self _))))
  exact hy (h4 (hc y hy0))
end
end
end AbsoluteGrothendieck.MarkedGraphOfGroups
