import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ProcyclicMoments.GrowthStatement
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ProcyclicMoments.Presentations.HeisenbergSurface

namespace AbsoluteGrothendieck.ScaledProcyclicMoments.Presentations₂
open AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SecondMomentModules AbsoluteGrothendieck.SecondMomentDistributions.MM
noncomputable section
variable (p : ℕ) [Fact p.Prime]

theorem presentationAbelianHeisenberg_holds : PresentationAbelianisationHeisenberg p := by
  intro F _ _ _ _ _ _ hP V hV
  refine ⟨(hP V hV).elim (hasAbelianisationCoordinates_of_surface p hV) (hasAbelianisationCoordinates_of_isFreeProP p hV), ?_⟩
  exact (hP V hV).elim (pres_heis_surf p hV) (pres_heis_free p hV)

end
end AbsoluteGrothendieck.ScaledProcyclicMoments.Presentations₂
