import Mathlib
import Gln.AnabelianGeometry.Foundations.RigidGeometry.RadiusOneClasses.ImageStatement
import Gln.AnabelianGeometry.Foundations.PadicHodgeTheory.TiltedCover.Points
noncomputable section
open Classical Filter
namespace PadicSections.G.LocalCurveModels
open PadicSections.B PadicSections.G.SectionDatumSenTheory

theorem imageInRadiusOneClasses_holds : ImageInRadiusOneClasses := by
  intro l _ Ω κ F _ _ _ _ b M k r D K _ τ C X x
  obtain ⟨x, hx⟩ := x
  have hx' : x ∈ AddSubgroup.closure {x | ∃ j z, ‖b.j z‖ < 1 ∧ x = df (X.Q j z) (X.Q j 0)} := X.cls.2 ▸ hx
  revert hx
  induction hx' using AddSubgroup.closure_induction with
  | mem g hg' =>
    intro hx
    obtain ⟨j, z, hz, rfl⟩ := hg'
    rw [(X.pt j z hz).2.2.2 hx]
    have hU := principalUnit_pt C j hz
    exact AddSubgroup.subset_closure ⟨_, ⟨hU, hU.le⟩, rfl⟩
  | zero =>
    intro hx
    have : (⟨0, hx⟩ : M.SameDiscClasses) = 0 := rfl
    rw [this, map_zero]
    exact zero_mem _
  | add g g' hg hg' h1 h2 =>
    intro hx
    have m1 : g ∈ M.SameDiscClasses := by rw [X.cls.2]; exact hg
    have m2 : g' ∈ M.SameDiscClasses := by rw [X.cls.2]; exact hg'
    have : (⟨g + g', hx⟩ : M.SameDiscClasses) = ⟨g, m1⟩ + ⟨g', m2⟩ := rfl
    rw [this, map_add]
    exact add_mem (h1 m1) (h2 m2)
  | neg g hg h1 =>
    intro hx
    have m1 : g ∈ M.SameDiscClasses := by rw [X.cls.2]; exact hg
    have : (⟨-g, hx⟩ : M.SameDiscClasses) = -⟨g, m1⟩ := rfl
    rw [this, map_neg]
    exact neg_mem (h1 m1)

end PadicSections.G.LocalCurveModels
