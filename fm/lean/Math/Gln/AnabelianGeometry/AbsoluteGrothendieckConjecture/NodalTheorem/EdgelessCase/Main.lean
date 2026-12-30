import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.NodalTheorem.EdgelessCase.EdgelessGraphOfGroups
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.NodalTheorem.EdgelessCase.ExtensionTransport
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.NodalTheorem.GraphOfGroupsStatements
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PuncturedLine.LocalEquivalenceStatement
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ProfiniteSurfaceGroup.IntermediateStatements

namespace AbsoluteGrothendieck.ProfiniteNodalTheorem.EdgelessGraphOfGroups
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.ClassGroupPTorsion
open AbsoluteGrothendieck.MarkedGraphOfGroups (GraphFlag flip CuspidalGraphOfGroups ExtensionNormaliser E1 VertexStabiliser₂ inc prj)
open AbsoluteGrothendieck.ProfiniteSurfaceGroupLocal (PreAll FreeAll InAll IsCompatiblePrimitiveRootSystem₃ NuA IsGaloisTowerRamifiedAtCusps Mal IsOpenNormalInExtension Quo MkAll IsQuotE)
open AbsoluteGrothendieck.L0 (Qb)
noncomputable section


variable (p : ℕ) [Fact p.Prime]

theorem edgelessCase_of_localTheoremEquivalence (hIff : PuncturedLineGroup.LocalTheoremEquivalence p) (hKp : ProfiniteSurfaceGroupLocal.MarkedExtensionKeepsCuspClasses p) : EdgelessGraphOfGroupsCase p := by
  intro hp Γ E _ _ _ _ _ _ π g n α β x G ⟨a1, a2, a3, a4, a5, a6, a7, _⟩ ⟨hA, hC, hg, _, _, _, _, _, _, hQ⟩
  have hker : IsClosed (π.ker : Set E) := isClosed_singleton.preimage a2
  have : CompactSpace π.ker := isCompact_iff_compactSpace.1 hker.isCompact
  have hD := vertexGroup_eq_top_of_edgeless_connected hC (hA.1 0).1
  have hE := mem_vertexStabilizer_of_edgeless hD hA.2.2 (hKp Γ E π n x a2 a7) 0
  obtain ⟨σ, hσ⟩ := exists_equiv_legs_of_edgeless_connected hC
  have hle : Γ ≤ (prj π (VertexStabiliser₂ G 0)).range := fun s hs => by
    obtain ⟨e, he⟩ := a3 ⟨s, hs⟩
    exact ⟨⟨e, hE e⟩, congrArg Subtype.val he⟩
  have h : IsQuotE p π.ker.subtype π x g True := by
    rw [← vertexGenus_eq_of_edgeless_connected hC hg]
    refine auxiliary_structure_property hle (G.D 0).subtype continuous_subtype_val
      ⟨Subtype.val_injective, fun f => ⟨⟨f, by simp [hD 0]⟩, rfl⟩⟩
      ((MonoidHom.id E).codRestrict (VertexStabiliser₂ G 0) hE) (continuous_id.subtype_mk _)
      ⟨fun a b e => congrArg Subtype.val e, fun e => ⟨e.1, rfl⟩⟩ (fun _ => rfl) (fun _ => rfl) σ (fun j => ?_) (hQ 0)
    show IsConj (G.y (G.ev 0 (σ j)).1) (x j)
    rw [hσ]
    exact hA.2.2 j
  exact ⟨h, (hIff hp Γ E π g n α β x a1 a2 a3 a4 a5 a6 a7).2 h⟩

end
end AbsoluteGrothendieck.ProfiniteNodalTheorem.EdgelessGraphOfGroups
