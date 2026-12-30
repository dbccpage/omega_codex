import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ClosedSurfaceGroups.CycleJets.Main
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ClosedSurfaceGroups.CycleJets.OpenSubgroups
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ClosedSurfaceGroups.OneCuspCover.Main
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ClosedSurfaceGroups.OneCuspCover.MarkedGroup

namespace AbsoluteGrothendieck.ClosedSurfaceGroupGalois.CycleJets
open AbsoluteGrothendieck.ClosedSurfaceGroupGalois.L0
noncomputable section
variable (p : ℕ) [Fact p.Prime]

theorem exists_one_cusp_context (hN : ModuleJetsOfCycleJets p) (B : Base p) (hB : AbsoluteGrothendieck.UniformWeights.HasHodgeTateMetabelianJets p B.ρ) :
    ∃ X : Ctx p, X.toBase = B ∧ X.P.n = 1 ∧ ∀ c, AbsoluteGrothendieck.MagnusFoxCusps.AtCusp p X.P.ρ (X.P.x c) := by
  obtain ⟨c, hn, hA⟩ := AbsoluteGrothendieck.ClosedSurfaceGroupGalois.OneCuspCover.exists_one_cusp_marked_group p B
  exact ⟨
    { toBase := B
      htm := hB
      P :=
        { H0 := B.H0, F := c.F, ρ := c.ρ, g := c.g, n := c.n, α := c.α, β := c.β, x := c.x, hyp := c.hyp
          good := AbsoluteGrothendieck.ClosedSurfaceGroupGalois.OneCuspCover.goodOfJetsHodgeTate_holds p B c (hN (cycleJetsHodgeTate_holds p) B c hn hA hB) }
      pr := c.pr
      pr_cont := c.pr_cont
      pr_surjective₅ := c.pr_surjective₅
      pr_ker := c.pr_ker
      mem_H0_iff₂ := fun _ => Iff.rfl
      pr_eq := fun τ τ' hτ y => by
        obtain rfl : τ = τ' := Subtype.ext hτ
        exact c.pr_eq τ y }, rfl, hn, hA⟩

theorem oneCuspOpenSubgroup_of_moduleJets (hN : ModuleJetsOfCycleJets p) : OneCaseStatement p := by
  intro X V hV
  obtain ⟨B1, j, h1, h2, h3, h4, h5, h6⟩ := open_subgroup_closed_surface_group p X.toBase V hV
  obtain ⟨X1, rfl, hn, hA⟩ := exists_one_cusp_context p hN B1 (h6 X.htm)
  exact ⟨X1, j, hn, h1, h2, h3, h4, hA, h5⟩

end
end AbsoluteGrothendieck.ClosedSurfaceGroupGalois.CycleJets
