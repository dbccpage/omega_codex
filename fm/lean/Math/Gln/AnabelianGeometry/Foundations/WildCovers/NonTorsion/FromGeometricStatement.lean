import Mathlib
import Gln.AnabelianGeometry.Foundations.WildCovers.NonTorsion.LocalData
import Gln.AnabelianGeometry.Foundations.WildCovers.FormalResidue.IntegralPrimitive
import Gln.AnabelianGeometry.Foundations.WildCovers.FormalResidue.Value
import Gln.AnabelianGeometry.Foundations.WildCovers.FormalResidue.Vanishing
import Gln.AnabelianGeometry.Foundations.WildCovers.FormalResidue.ValuationRingAlgebra

universe u w

namespace PadicSections
namespace Y

theorem not_localData (R : S8Ring.{w}) : ¬ S8Local R.O :=
  not_localData_of_formalResidueVanishing S8Prim_proof discPrimitiveValues_holds formalResidueVanishing_holds adicCompleteOfPowMem_holds S8Sub0_proof S8Alg2_proof R

theorem nonTorsion_of_principalMultipleLocalData (K' FZ FY : Type u) [Field K'] [Field FZ] [Field FY] [Algebra K' FZ]
    [Algebra K' FY] [Algebra FZ FY] (τ' : B.ConstantPreservingAut₃ K' FY) (zs : B.HPlace K' FZ)
    (hG : PrincipalMultipleLocalData.{u, w} K' FZ FY τ' zs) : B.LemmaB K' FZ FY τ' zs :=
  nonTorsion_of_localData_of_formalResidue K' FZ FY τ' zs hG S8Prim_proof discPrimitiveValues_holds formalResidueVanishing_holds adicCompleteOfPowMem_holds S8Sub0_proof
    S8Alg2_proof

end Y
end PadicSections
