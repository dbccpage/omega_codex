import Mathlib
import Gln.AnabelianGeometry.Foundations.RigidGeometry.PicardGaloisEquivariance.Conditional
import Gln.AnabelianGeometry.Foundations.RigidGeometry.PicardGaloisEquivariance.Density
import Gln.AnabelianGeometry.Foundations.RigidGeometry.PicardGaloisEquivariance.Part02
import Gln.AnabelianGeometry.Foundations.RigidGeometry.PicardGaloisEquivariance.Part03
import Gln.AnabelianGeometry.Foundations.RigidGeometry.PicardGaloisEquivariance.Part04
noncomputable section
namespace PadicSections.G.LocalCurveModels
theorem picardGaloisEquivariance_of_picDivisible (hC2 : C2) (hN1 : N1) (hN2 : N2) (hM9 : M9) (hW1 : W1) (hDiv : PadicSections.V.Pic0DivisibleCharZeroOrAlgOverFinite) : K1 :=
  picardGaloisEquivariance_of_dense_of_fixed hC2 hN1 hN2 hM9 (discPointClassesDense_of_weilBoundSetting hN1 hW1) picClassFixedByOpenSubgroup_holds primePowerMultiplesShrink_holds (picClassIsSystemLevel_of_picDivisible hDiv)
end PadicSections.G.LocalCurveModels
