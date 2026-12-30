import Mathlib
import Gln.AnabelianGeometry.Foundations.GaloisRepresentations.LatticeTransfer.FromCount
import Gln.AnabelianGeometry.Foundations.Curves.PicardTorsion.AutomorphismMatrix
noncomputable section
open Classical Filter Matrix
namespace PadicSections.G.LocalCurveModels
open PadicSections.B PadicSections.G.SectionDatumSenTheory
open ArtinSchreierPicard (Val IsPrincipalDivisorOf Ac OnK PicardTorsionBasis Fx)
theorem torsionBasisMatrixStatement_holds : TorsionBasisMatrixStatement := by
  intro l _ Ω F _ _ _ T φ v
  unfold mq
  rw [Matrix.toLin'_apply]
  exact ArtinSchreierPicard.map_b_eq_b_matrix_mulVec T φ v
end PadicSections.G.LocalCurveModels
