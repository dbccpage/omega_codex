import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ClosedSurfaceGroups.FreeModules.PointsAndTransports.StepIsomorphism
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.ClosedSurfaceGroups.FreeModules.PointsAndTransports.Statement


section

namespace AbsoluteGrothendieck.ClosedSurfaceGroupGalois.Up.W72.Iso
open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.GaussPointSenTheory.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.ProcyclicUniformWeights
  AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.IwasawaAlgebraModules AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.SenSplittingMarkedGroup AbsoluteGrothendieck.ClosedSurfaceGroupGalois.Up.L0 AbsoluteGrothendieck.ClosedSurfaceGroupGalois.Up.W72 Filter Topology

noncomputable section
variable (p : ℕ) [Fact p.Prime]

theorem kernelClassesInvariant_of_iso_of_fox_atEveryPrime : FunAuxiliaryStatement p → ClassesOfPointAtEveryPrime p → Iso_Cut p → Fox_Cut_atEveryPrime p → KernelClassesInvariantAtEveryPrime p := by
  intro hF hCL hI hFx X M M' z k π hVk hab y
  obtain ⟨hLin0, hTate, hRng, -, hIsoD⟩ := hFx X M M' z k π hVk hab (fun a => z.β (π a)) rfl
  obtain ⟨-, ⟨c, hc0, hc⟩, hLin, -, -, -, hK, -⟩ := hCL X M z
  have hHol : ∀ i j, Hol (fun a => z.β (π a)) ((M'.T.map (onS z.G.io fun a => z.β (π a))) i j) := by
    intro i j
    obtain ⟨-, -, -, -, -, -, -, -, -, hlast⟩ := hF z.G.CC z.G.io M'.h (fun a => z.β (π a)) z.G.io_norm hLin0
    exact (hlast (M'.T i j) (hTate i j)).1
  obtain ⟨-, hEq, -⟩ := hI z.G.CC z.G.io M.h M'.h k M.R M'.R z.β (fun a => z.β (π a)) c z.T
    (fun r => M.ab (M.b r)) (M'.T.map (onS z.G.io fun a => z.β (π a))) (fun r => M'.ab (M'.b r))
    z.G.io_norm hLin hLin0 hc0 hc hRng hHol hIsoD y (hK y).1
  exact hEq

end

end AbsoluteGrothendieck.ClosedSurfaceGroupGalois.Up.W72.Iso

end
