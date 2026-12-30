import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.MarkedGroupsManyCusps.ProjectorKernelDimension.Idempotent
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.MarkedGroupsManyCusps.ProjectorKernelDimension.KernelDimension

namespace AbsoluteGrothendieck.MagnusFoxCusps.ExistsTypeProjector

open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.PadicPeriodAnalysis.BoundedMatrices AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Arch AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.MultivariableSenOperator.Stmt
  AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.FreeProPHodgeTateWeights.B AbsoluteGrothendieck.SenOperatorDepthTwo AbsoluteGrothendieck.SenOperatorDepthTwo.Core AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.GenusZeroAndOpenSubgroups AbsoluteGrothendieck.MagnusFoxCusps

variable (p : ℕ) [Fact p.Prime]

theorem proj_main : ProjectorIdempotentKernelBound p := by
  intro H0 V _ _ _ _ _ _ ρ g m α β x e hPH hp2 H a U hFox k Th hMat hDer
  have hPicZeroTorsionFree := surface_generators_free_basis p H0 V ρ g m α β x e hPH
  obtain ⟨hHH0, hModN, hFU⟩ := hFox
  have hMod := hModN.1
  refine ⟨projector_mul_self_of_free_basis p ρ (bs α β x) hPicZeroTorsionFree hPH.2.2.2.2.2.2.2.2.2.1 hp2 H a U hMod hHH0
    (fun σ hσ φ hφ j => (hFU σ hσ).1 1 (isPPowerOrderChar_one p) (fun c => MonoidHom.one_apply _) φ hφ j)
    k Th hMat hDer, ?_⟩
  intro z hz hcut hz0
  exact genus_add_le_finrank_ker_at_torsion_point p ρ α β x hPicZeroTorsionFree hPH.2.2.2.1.2.2.1 hPH.2.2.2.2.2.2.2.2.2.2 hp2 H a U hMod hHH0
    (fun σ hσ => (hFU σ hσ).1) k Th hMat hDer z hz hcut hz0

end AbsoluteGrothendieck.MagnusFoxCusps.ExistsTypeProjector
