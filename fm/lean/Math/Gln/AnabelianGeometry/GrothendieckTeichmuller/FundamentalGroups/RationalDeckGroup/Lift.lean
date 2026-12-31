import Gln.AnabelianGeometry.GrothendieckTeichmuller.FundamentalGroups.RationalDeckGroup.Defs
noncomputable section
open Classical Matrix UpperHalfPlane MatrixGroups
namespace PadicSections.GrothendieckTeichmullerTheory.R

theorem exists_lift_loop_valueMap (e : El) (K : Type) [Finite K] (x : X K) (l : Path (e.Wm K x) (e.Wm K x)) :
    ∃ (y : X K) (p : Path x y), e.Wm K y = e.Wm K x ∧ e.w (cls p) = cls l := by
  obtain ⟨Γ, h, h0⟩ := (e.cov.cov K).1.exists_path_lifts l.toContinuousMap x l.source
  refine ⟨Γ 1, ⟨Γ, h0, rfl⟩, (congrFun h 1).trans l.target, ?_⟩
  rw [El.w, gmap_cls_eq_cls_map]
  exact cls_congr _ _ fun s => congrFun h s

end PadicSections.GrothendieckTeichmullerTheory.R
