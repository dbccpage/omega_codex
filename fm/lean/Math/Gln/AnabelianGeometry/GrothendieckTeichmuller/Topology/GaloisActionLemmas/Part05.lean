import Mathlib
import Gln.AnabelianGeometry.GrothendieckTeichmuller.Statements.GaloisAction.Topology

noncomputable section
namespace PadicSections.GrothendieckTeichmullerTheory.GaloisActionOnCovers

theorem gmap_gmap_of_comp_eq_id {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] (f : C(Y, X))
    (g : C(X, Y)) (h : f.comp g = ContinuousMap.id X) (p : G X) : profinitePathMap f (profinitePathMap g p) = p := by
  rw [← profinitePathMap_comp, h, gmap_id_apply]

theorem pathConnectedSpace_Ln {I : Type} [Finite I] (a : PlaneConfiguration I) : PathConnectedSpace (PuncturedLine a) := by
  have hc : (Set.range a.1).Countable := Set.countable_range _
  have h := hc.isPathConnected_compl_of_one_lt_rank (E := ℂ)
    (by rw [Complex.rank_real_complex]; norm_num)
  exact isPathConnected_iff_pathConnectedSpace.1 h

end PadicSections.GrothendieckTeichmullerTheory.GaloisActionOnCovers
