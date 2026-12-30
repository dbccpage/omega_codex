import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ProPTrees.TreeStatements

namespace AbsoluteGrothendieck.ProPTreeDecomposition.CrossedMapsCoboundaries
open AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SecondMomentModules AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.ProcyclicUniformWeights.OrthogonalProcyclicFiniteness₂ MulAction
noncomputable section
variable (p : ℕ) [Fact p.Prime]

def ClassSpaceOverOpenNormal : Prop := ∀ (F : Type) [Group F] [TopologicalSpace F] [IsTopologicalGroup F] [CompactSpace F] [T2Space F]
    [TotallyDisconnectedSpace F] (g : ℕ) (a b : Fin g → (⊤ : Subgroup F)) (k : ℕ) (c : Fin k → F),
    ProP p F → SurfSys p ⊤ g a b → (∀ s, MaxCyc (c s)) → ∀ W : Subgroup F, W.Normal → IsOpen (W : Set F) →
    ∃ (k' : ℕ) (y : Fin k' → W) (η : procyclicCosetSpace y ≃ₜ procyclicCosetSpace c), (∀ (w : W) e, η (w • e) = (w : F) • η e) ∧
      ∀ j, MaxCyc (y j) ∧ IsLift W (c (η (baseEdge y j)).1) (y j)

def TreeNoCoboundaryOverOpenNormal : Prop := ∀ (F : Type) [Group F] [TopologicalSpace F] [IsTopologicalGroup F] [CompactSpace F] [T2Space F]
    [TotallyDisconnectedSpace F] (g : ℕ) (a b : Fin g → (⊤ : Subgroup F)) (k : ℕ) (c : Fin k → F) (V : Type)
    [TopologicalSpace V] [CompactSpace V] [T2Space V] [TotallyDisconnectedSpace V] [MulAction F V]
    [ContinuousSMul F V] (o t : procyclicCosetSpace c → V), ProP p F → SurfSys p ⊤ g a b → isProfiniteTreeModP p c V o t →
    (∀ s, MaxCyc (c s)) → isReducedTree c V o t → NoPartIsCoboundary p c o t → ∀ W : Subgroup F, W.Normal → IsOpen (W : Set F) →
    ∀ (k' : ℕ) (y : Fin k' → W) (η : procyclicCosetSpace y ≃ₜ procyclicCosetSpace c), (∀ (w : W) e, η (w • e) = (w : F) • η e) →
      isProfiniteTreeModP p y V (o ∘ η) (t ∘ η) ∧ NoPartIsCoboundary p y (o ∘ η) (t ∘ η)

theorem treeForOpenNormalSubgroup_of_classSpace_of_noCoboundary (hA : ClassSpaceOverOpenNormal p) (hB : TreeNoCoboundaryOverOpenNormal p) : TreeForOpenNormalSubgroup p := by
  intro F _ _ _ _ _ _ g a b k c V _ _ _ _ _ _ o t hP hS hT hM hR hN W hWn hWo
  obtain ⟨k', y, η, h1, h2⟩ := hA F g a b k c hP hS hM W hWn hWo
  obtain ⟨h3, h4⟩ := hB F g a b k c V o t hP hS hT hM hR hN W hWn hWo k' y η h1
  exact ⟨k', y, η, h1, h2, h3, h4⟩
end
end AbsoluteGrothendieck.ProPTreeDecomposition.CrossedMapsCoboundaries
