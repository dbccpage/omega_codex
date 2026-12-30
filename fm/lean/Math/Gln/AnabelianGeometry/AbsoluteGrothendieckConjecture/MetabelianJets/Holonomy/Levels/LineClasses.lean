import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.MetabelianJets.Holonomy.Levels.LevelPoints
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.MetabelianJets.Holonomy.Levels.Counting

namespace AbsoluteGrothendieck.TM.HolonomyTower.HolonomyLevels
open AbsoluteGrothendieck.HolonomyTower
open AbsoluteGrothendieck.T0 AbsoluteGrothendieck.L0 AbsoluteGrothendieck.HolonomyTower AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal
noncomputable section
variable {p : ℕ} [Fact p.Prime] {g : ℕ} (M : Dat p)

theorem line_multiplicity_pos_mono (hS : T0.ThickLeafTheorem p) (hCls : T0.ClassesStatement p) (hL : M.L1) (G : GaussField₂ p g)
    {c : Fin g → Fin M.h → ℂ_[p]} (hP : M.IsPt c Fin.elim0 Fin.elim0) {μ μ' : ℝ} (hμ : 0 < μ) (hμμ : μ ≤ μ')
    (x : G.CC) (hx : 0 < (M.ln G c).mul μ x) : 0 < (M.ln G c).mul μ' x := by
  obtain ⟨r, -, hr⟩ := exists_good_radius_ge M hS hL G hP hμ 0
  have hC := hCls M G.CC G.io (M.bt G c Fin.elim0) (Fin.cons 1 Fin.elim0) (M.ln G c) μ rfl hL
    (AbsoluteGrothendieck.OpenSubgroupModule.GaussPointLeaf.pt_tan M hP) hμ ⟨r, hr⟩
  obtain ⟨XX, hXX⟩ := hC.2.2.2.1
  have hf := (hC.2.2.2.2.1 XX hXX).2.2 μ' hμμ x
  obtain ⟨y0, hy0, hn⟩ := hXX.2.2 x hx
  have hn' : T0.Near ((M.ln G c).β 0) μ' x y0 :=
    thickLeaves_near_mono hμμ (thickLeaves_near_symm (lineForm_add M G c) hn)
  rw [hf]
  classical
  refine lt_of_lt_of_le (hXX.1 y0 hy0) ?_
  convert Finset.single_le_sum (f := fun y => (M.ln G c).mul μ y) (fun _ _ => Nat.zero_le _)
    (Finset.mem_filter.2 ⟨hy0, hn'⟩)
  all_goals rfl

end
end AbsoluteGrothendieck.TM.HolonomyTower.HolonomyLevels
