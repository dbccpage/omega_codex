import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ProPTrees.VertexGroups.Basic
namespace AbsoluteGrothendieck.ProPTreeDecomposition.MarkedVertexGroups
open AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.GenusZeroAndOpenSubgroups AbsoluteGrothendieck.ProcyclicUniformWeights.OrthogonalProcyclicFiniteness₂ MulAction
noncomputable section
variable (p : ℕ) [Fact p.Prime]

theorem two_independent_characters_stabilizer_of_flag {F : Type} [Group F] [TopologicalSpace F] [IsTopologicalGroup F]
    [CompactSpace F] [T2Space F] [TotallyDisconnectedSpace F] {g : ℕ} {a b : Fin g → (⊤ : Subgroup F)} {k : ℕ}
    {c : Fin k → F} {V : Type} [TopologicalSpace V] [CompactSpace V] [T2Space V] [TotallyDisconnectedSpace V]
    [MulAction F V] [ContinuousSMul F V] {o t : procyclicCosetSpace c → V} {R : ℕ} {r : Fin R → V} {ωs : Fin k × Bool → Fin R} {xs : Fin k × Bool → F}
    (H : orthogonalProcyclicHypotheses p g a b c) (hT : isProfiniteTreeModP p c V o t) (hr : isReducedTree c V o t) (hR : Reps c o t r ωs xs)
    (f : Fin k × Bool) : hasTwoIndependentHomsZMod p (stabilizer F (r (ωs f))) := by
  have h0 : hasTwoIndependentHomsZMod p (stabilizer F (baseEdgeEndpoint c o t f)) := by
    obtain ⟨h1, h2⟩ := AbsoluteGrothendieck.CuspedSurfaceGroupWeights.SharpEdgeCount.hasTwoIndependentHoms_stabilizer_endpoints p H hT hr f.1
    rcases f with ⟨i, _ | _⟩
    · exact h1
    · exact h2
  obtain ⟨l, l', hl, hl', hind⟩ := h0
  set x := xs f
  have hx : x • r (ωs f) = baseEdgeEndpoint c o t f := hR.2.2 f
  have hin : ∀ z ∈ stabilizer F (r (ωs f)), x * z * x⁻¹ ∈ stabilizer F (baseEdgeEndpoint c o t f) := by
    intro z hz
    rw [mem_stabilizer_iff] at hz ⊢
    rw [← hx, mul_smul, mul_smul, inv_smul_smul, hz]
  have hout : ∀ w ∈ stabilizer F (baseEdgeEndpoint c o t f), x⁻¹ * w * x ∈ stabilizer F (r (ωs f)) := by
    intro w hw
    rw [mem_stabilizer_iff] at hw ⊢
    rw [mul_smul, mul_smul, hx, hw, ← hx, inv_smul_smul]
  let φ : stabilizer F (r (ωs f)) → stabilizer F (baseEdgeEndpoint c o t f) := fun z => ⟨x * z * x⁻¹, hin z z.2⟩
  have hφ : Continuous φ :=
    ((continuous_const.mul continuous_subtype_val).mul continuous_const).subtype_mk _
  have hmul : ∀ z z' : F, x * (z * z') * x⁻¹ = (x * z * x⁻¹) * (x * z' * x⁻¹) := fun z z' => by group
  have hP : ∀ m : F → ZMod p, isLocallyConstantHomZMod p (stabilizer F (baseEdgeEndpoint c o t f)) m →
      isLocallyConstantHomZMod p (stabilizer F (r (ωs f))) (fun z => m (x * z * x⁻¹)) := by
    intro m hm
    refine ⟨hm.1.comp_continuous hφ, fun z hz z' hz' => ?_⟩
    show m (x * (z * z') * x⁻¹) = _
    rw [hmul]
    exact hm.2 _ (hin z hz) _ (hin z' hz')
  refine ⟨_, _, hP l hl, hP l' hl', fun s s' h => hind s s' fun w hw => ?_⟩
  have := h (x⁻¹ * w * x) (hout w hw)
  simpa [mul_assoc] using this

theorem two_le_finrank_characters_modP {F : Type} [Group F] [TopologicalSpace F] (G : Subgroup F)
    [FiniteDimensional (ZMod p) (locallyConstantHomsZMod p G)] (h : hasTwoIndependentHomsZMod p G) :
    2 ≤ Module.finrank (ZMod p) (locallyConstantHomsZMod p G) := by
  obtain ⟨l, l', hl, hl', hind⟩ := h
  let L : locallyConstantHomsZMod p G := ⟨fun z : G => l z, restrict_mem_modPHom p G l hl⟩
  let L' : locallyConstantHomsZMod p G := ⟨fun z : G => l' z, restrict_mem_modPHom p G l' hl'⟩
  have hli : LinearIndependent (ZMod p) ![L, L'] := by
    rw [LinearIndependent.pair_iff]
    intro s s' hs
    refine hind s s' fun z hz => ?_
    have := congrFun (congrArg Subtype.val hs) ⟨z, hz⟩
    simpa [L, L'] using this
  have := hli.fintype_card_le_finrank
  simpa using this
end
end AbsoluteGrothendieck.ProPTreeDecomposition.MarkedVertexGroups
