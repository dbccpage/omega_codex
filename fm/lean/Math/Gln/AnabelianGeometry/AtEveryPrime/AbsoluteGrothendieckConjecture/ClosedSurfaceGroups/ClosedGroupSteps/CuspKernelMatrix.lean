import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ClosedSurfaceGroups.ClosedGroupSteps.CuspKernelMatrix
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.ClosedSurfaceGroups.Clusters.IntermediateStatements
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.ClosedSurfaceGroups.FreeModules.Main

namespace AbsoluteGrothendieck.ClosedSurfaceGroupGalois.ClosedGroupSteps
open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.ClosedSurfaceGroupGalois.L0
open AbsoluteGrothendieck.L0 (val onZ Hol FunAuxiliaryStatement)

noncomputable section
variable (p : ℕ) [Fact p.Prime]

theorem cusp_values_eq_matrix_kernel_of_classes_atEveryPrime (hF : FunAuxiliaryStatement p) (hC : Up.L0.ClassesOfPointAtEveryPrime p) : ExistsCuspKernelMatrix₂AtEveryPrime p := by
  intro X M
  obtain ⟨L, hL⟩ := sc_ker ((fun (y : X.P.F) (r : Fin M.FreeModuleRank) =>
    GaussFieldAbelConverse.zc p (MvPowerSeries.constantCoeff (M.D y r))) '' (Up.L0.Rad X.P.x : Set X.P.F))
  have hK : KernelSpannedByCuspValues₂AtEveryPrime p M L := fun CC _ io v => by rw [hL, Set.image_image]
  refine ⟨L, hK, fun z x => ?_⟩
  have hlin := (hC X.P M.up z.up).2.2.1
  have hv : ∀ g, val z.β 1 (onZ z.G.io z.β g) = z.G.io (GaussFieldAbelConverse.zc p (MvPowerSeries.constantCoeff g)) := fun g => by
    rw [← AbsoluteGrothendieck.W71.Ch.onZ_const (io := z.G.io) (β := z.β) g]
    exact (hF z.G.CC z.G.io M.h z.β z.G.io_norm hlin).2.2.2.2.1 _ (Up.W72.Fox.holomorphic_restriction_iwasawa_atEveryPrime p hF z.up hlin g)
  unfold PtAtEveryPrime.ConstantCoeffKernelModCusps ClosedEigensectionsKilledAtZero
  congr 1
  ext w
  refine and_congr_right fun _ => ?_
  rw [hK z.G.CC z.G.io]
  unfold PtAtEveryPrime.Cv
  simp only [hv]
  rfl

theorem cusp_values_eq_matrix_kernel_atEveryPrime : ExistsCuspKernelMatrix₂AtEveryPrime p := cusp_values_eq_matrix_kernel_of_classes_atEveryPrime p (AbsoluteGrothendieck.W71.discFunctionProperties_holds₃ p) (Up.markedGroups_classesOfPoint_atEveryPrime p)

end

end AbsoluteGrothendieck.ClosedSurfaceGroupGalois.ClosedGroupSteps
