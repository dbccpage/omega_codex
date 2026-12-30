import Mathlib
import Gln.AnabelianGeometry.Foundations.RigidGeometry.PicardGaloisEquivariance.Part05
noncomputable section
namespace PadicSections.G.LocalCurveModels
theorem picardGaloisEquivariance_of_dense_of_fixed (hC2 : C2) (hN1 : N1) (hN2 : N2) (hM9 : M9) (hD : DiscPointClassesDense) (hF : PicClassFixedByOpenSubgroup)
    (hS : PrimePowerMultiplesShrink) (hY : PicClassIsSystemLevel) : K1 :=
  picardGaloisEquivariance_of_clauses (coverPointGaloisEquivariant_of hN1 hN2) systemUniqueCoverPoint_holds (equivariantMapVanishing_of hC2 hN1 hN2 hM9 hD hF hS hY)
end PadicSections.G.LocalCurveModels
