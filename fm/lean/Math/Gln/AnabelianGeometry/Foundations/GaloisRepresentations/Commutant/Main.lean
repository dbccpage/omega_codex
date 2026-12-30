import Mathlib
import Gln.AnabelianGeometry.Foundations.GaloisRepresentations.Commutant.Reduction
import Gln.AnabelianGeometry.Foundations.GaloisRepresentations.Commutant.Equivariance
import Gln.AnabelianGeometry.Foundations.GaloisRepresentations.Commutant.UpperBound
import Gln.AnabelianGeometry.Foundations.GaloisRepresentations.Commutant.Commutation
noncomputable section
namespace PadicSections.G.LocalCurveModels

theorem sizeBounds_of_parts (hCT : DimensionCount₃) (hAI : IrreducibleMatrixSetStatement) (hC3 : C3) (hBd : Bd) (hG4 : G4) (hPk : EquivariantMapCountLatticeHypotheses) (hU4 : U4) (hK1 : K1) :
    SizeBounds₂ :=
  sizeBounds_of_galoisActionCommutes hCT hAI hC3 hBd hG4 hPk (galoisActionBijectiveEquivariant_isAwayFromConstantTerms hU4 hK1) sourceRankBound_holds LtL_A_cm

end PadicSections.G.LocalCurveModels
