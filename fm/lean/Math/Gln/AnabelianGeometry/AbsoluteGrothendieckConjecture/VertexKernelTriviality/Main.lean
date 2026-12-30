import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.VertexKernelTriviality.GraphSystemTheorems
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.VertexKernelTriviality.LevelGraphProperties
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.VertexKernelTriviality.MarkedExtensionSingleLevel.Main
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.VertexKernelTriviality.MarkedExtensionTwoLevels.Main
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.VertexKernelTriviality.TwoLevelGraphComparison.Main
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.VertexKernelTriviality.ThreeLevels.Main

namespace AbsoluteGrothendieck.VertexKernelTriviality
noncomputable section
variable (p : ℕ) [Fact p.Prime]

theorem subgroupTreeFiniteGraphs_holds : SubgroupTreeFiniteGraphs p := fun _ _ _ _ _ _ _ _ _ _ _ a =>
  ⟨sysOf a, ⟨fun N => levelGraphOf_singleLevel_properties N.isOpen (a.1 N), fun N2 N1 h => TwoLevelGraphComparison.levelGraphOf_pair (a.1 N2) (a.1 N1) (a.2 N2 N1 h) h,
    Bd.bd_trans a, Bd.bd_edge a⟩, fun N V hV => ⟨_, fun k hk => (mem_levelGraphOf_vertexKernel_iff (a.1 N) V hV k).2
      ⟨1, N.toSubgroup.one_mem, by rwa [one_mul]⟩⟩⟩
theorem markedExtension_singleLevel (h1 : LevelTreeComparison.LevelTrees p) (h2 : LevelTreeComparison.OneCaseStatement p) (h3 : LevelTreeComparison.LevelKernelGroupsProperty p) : OneLevelProperties p :=
  Ba.markedExtension_singleLevel_of_levelTrees p h1 h2 h3
theorem markedExtension_twoLevels (h1 : LevelTreeComparison.LevelTrees p) (h2 : LevelTreeComparison.OneCaseStatement p) (h3 : LevelTreeComparison.LevelKernelGroupsProperty p) (h4 : LevelTreeComparison.TreeComparison p)
    (h5 : LevelTreeComparison.RiemannHurwitzFormula p) (h6 : LevelTreeComparison.LevelExtensionStatement p) : TwoLevelProperties p := MarkedExtensionTwoLevels.markedExtension_twoLevels_of_singleLevel p h1 h2 h3 h4 h5 h6 (markedExtension_singleLevel p h1 h2 h3)
theorem vertexKernelsTrivial_of_levelComparison (h1 : LevelTreeComparison.LevelTrees p) (h2 : LevelTreeComparison.OneCaseStatement p) (h3 : LevelTreeComparison.LevelKernelGroupsProperty p) (h4 : LevelTreeComparison.TreeComparison p)
    (h5 : LevelTreeComparison.RiemannHurwitzFormula p) (h6 : LevelTreeComparison.LevelExtensionStatement p) : LevelTreeComparison.LevelVertexKernelProperty p := by
  intro hp Γ E _ _ _ _ _ _ π g n α β x hA N hN V hV s _ hs
  have : CompactSpace π.ker :=
    isCompact_iff_compactSpace.1 (IsClosed.isCompact (isClosed_singleton.preimage hA.2.1))
  have a : (treeDataOfMarkedExtension p π x).Ax p x g := ⟨markedExtension_singleLevel p h1 h2 h3 hp Γ E π g n α β x hA,
    markedExtension_twoLevels p h1 h2 h3 h4 h5 h6 hp Γ E π g n α β x hA⟩
  obtain ⟨S, hS, hK⟩ := subgroupTreeFiniteGraphs_holds p π.ker g n x _ a
  obtain ⟨v, hv⟩ := hK ⟨N, hN⟩ V hV
  have h := hv s hs
  rw [vertexKernelsTrivial_holds p π.ker g n α β x S hA.2.2.2.1 hA.2.2.2.2.1 hA.2.2.2.2.2.1 hS ⟨N, hN⟩ v] at h
  exact (a.1 ⟨N, hN⟩).kN V hV s h hs

end
end AbsoluteGrothendieck.VertexKernelTriviality
