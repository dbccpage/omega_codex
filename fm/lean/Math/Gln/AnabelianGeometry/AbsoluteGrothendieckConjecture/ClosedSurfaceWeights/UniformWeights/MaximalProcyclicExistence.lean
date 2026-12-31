import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ClosedSurfaceWeights.UniformWeights.Statements
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ClosedSurfaceWeights.OrthogonalProcyclicFiniteness.ProcyclicSubgroups.MaximalExistence

namespace AbsoluteGrothendieck.ProcyclicUniformWeights.UniformWeights₂
open AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights
noncomputable section
variable (p : ℕ) [Fact p.Prime]

theorem memMaximalProcyclicOfNeOne_holds : memMaximalProcyclicOfNeOne p := by
  intro _ F _ _ _ _ _ _ hP _ d hd
  obtain ⟨c, h1, h2⟩ := AbsoluteGrothendieck.ProcyclicUniformWeights.MalnormalProcyclic.exists_mem_cyc_maxCyc p hP hd
  exact ⟨c, h2, h1⟩

end
end AbsoluteGrothendieck.ProcyclicUniformWeights.UniformWeights₂
