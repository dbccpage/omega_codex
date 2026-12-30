import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ProPTrees.VertexGroups.Basic
namespace AbsoluteGrothendieck.ProPTreeDecomposition.MarkedVertexGroups
open AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.GenusZeroAndOpenSubgroups AbsoluteGrothendieck.ProcyclicUniformWeights.OrthogonalProcyclicFiniteness₂ MulAction
noncomputable section
variable (p : ℕ) [Fact p.Prime]

theorem not_open (hLVL : TreeForOpenNormalSubgroup p) {F : Type} [Group F] [TopologicalSpace F] [IsTopologicalGroup F]
    [CompactSpace F] [T2Space F] [TotallyDisconnectedSpace F] {g : ℕ} {a b : Fin g → (⊤ : Subgroup F)} {k : ℕ}
    {c : Fin k → F} {V : Type} [TopologicalSpace V] [CompactSpace V] [T2Space V] [TotallyDisconnectedSpace V]
    [MulAction F V] [ContinuousSMul F V] {o t : procyclicCosetSpace c → V} (hP : ProP p F) (hS : SurfSys p ⊤ g a b)
    (hT : isProfiniteTreeModP p c V o t) (hM : ∀ s, MaxCyc (c s)) (hR : isReducedTree c V o t) (hN : NoPartIsCoboundary p c o t)
    (hk : 0 < k) (v : V) : ¬ IsOpen ((stabilizer F v : Subgroup F) : Set F) := by
  intro hGo
  set G : Subgroup F := stabilizer F v with hGdef
  have hGc : IsClosed (G : Set F) := G.isClosed_of_isOpen hGo
  have : Finite (F ⧸ G) := G.quotient_finite_of_isOpen hGo
  have : G.FiniteIndex := Subgroup.finiteIndex_of_finite_quotient
  have hWo : IsOpen (G.normalCore : Set F) :=
    Subgroup.isOpen_of_isClosed_of_finiteIndex _ (G.normalCore_isClosed hGc)
  obtain ⟨k', y, η, -, -, -, hN'⟩ := hLVL F g a b k c V o t hP hS hT hM hR hN G.normalCore
    (Subgroup.normalCore_normal _) hWo
  obtain ⟨s⟩ : Nonempty (Fin k') := ⟨(η.symm ⟨⟨0, hk⟩, QuotientGroup.mk 1⟩).1⟩
  refine hN' v (fun _ => 0) (fun w f A _ => ?_) s ⟨0, fun w => ?_⟩
  · have hw : (w : F) • v = v := mem_stabilizer_iff.1 (G.normalCore_le w.2)
    rw [Subgroup.smul_def, hw, sub_self]
    rfl
  · simp [measureOrbitPart, measureCoboundary, measureSmul]
end
end AbsoluteGrothendieck.ProPTreeDecomposition.MarkedVertexGroups
