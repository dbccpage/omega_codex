import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ProPTrees.VertexRelation.EdgeGeneratorComparison
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.GenusZeroAndOpenSubgroups.CuspFormNondegeneracy.HeisenbergMaps
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.InertiaProjectivity.SectionConsequences.Section
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.OpenSubgroups.Main
namespace AbsoluteGrothendieck.ProPTreeDecomposition.VertexRelation
open AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.ProcyclicUniformWeights.OrthogonalProcyclicFiniteness₂
noncomputable section
variable (p : ℕ) [Fact p.Prime]
variable {F : Type} [Group F] [TopologicalSpace F] [IsTopologicalGroup F] [CompactSpace F] [T2Space F]
  [TotallyDisconnectedSpace F]

theorem w_compact {W : Subgroup F} (hWo : IsOpen (W : Set F)) : CompactSpace W :=
  isCompact_iff_compactSpace.1 (Subgroup.isClosed_of_isOpen W hWo).isCompact

theorem w_csmul (W : Subgroup F) (V : Type) [TopologicalSpace V] [MulAction F V]
    [ContinuousSMul F V] : ContinuousSMul W V :=
  ⟨show Continuous fun q : W × V => (q.1 : F) • q.2 from
    (continuous_subtype_val.comp continuous_fst).smul continuous_snd⟩

theorem w_proP (hP : ProP p F) (W : Subgroup F) : ProP p W :=
  AbsoluteGrothendieck.InertiaProjectiveLifting.SectionConsequences.proP_ind p W.subtype Topology.IsInducing.subtypeVal hP

theorem w_surf {g : ℕ} {a b : Fin g → (⊤ : Subgroup F)} (hP : ProP p F) (hS : SurfSys p ⊤ g a b)
    {W : Subgroup F} (hWo : IsOpen (W : Set F)) :
    ∃ (g' : ℕ) (a' b' : Fin g' → (⊤ : Subgroup W)), SurfSys p ⊤ g' a' b' := by
  obtain ⟨g', a', b', h⟩ := AbsoluteGrothendieck.OpenSubgroupsFreeSurfaceProP.Final.schreierSurfaceProP_holds p F hP ⟨g, a, b, hS⟩ W hWo
  exact ⟨g', _, _, AbsoluteGrothendieck.GenusZeroAndOpenSubgroups.BetaCaseModular.surf_top p W a' b' h⟩
end
end AbsoluteGrothendieck.ProPTreeDecomposition.VertexRelation
