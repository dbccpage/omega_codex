import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.DepthTwo.MagnusExpansion.Assembly
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.DepthTwo.MagnusExpansion.SenConverse
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.DepthTwo.MagnusExpansion.JetAssembly
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.DepthTwo.MagnusExpansion.DegreeThreeAssembly
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.DepthTwo.MagnusExpansion.DegreeThreeEquations
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.DepthTwo.MagnusExpansion.FoxData
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.DepthTwo.MagnusExpansion.MagnusSeries
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.DepthTwo.MagnusExpansion.DegreeTwoSpanning
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.DepthTwo.MagnusExpansion.DegreeTwoVanishing
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.DepthTwo.MagnusExpansion.ActionOnCoordinates
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.DepthTwo.MagnusExpansion.Eigenfunctions
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.DepthTwo.MagnusExpansion.DerivativeExists
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.DepthTwo.MagnusExpansion.DerivativeDerivation
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.DepthTwo.MagnusExpansion.LengthOneEigenvalues
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.DepthTwo.MagnusExpansion.JetMatrix
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.DepthTwo.MagnusExpansion.JetDerivative
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.DepthTwo.MagnusExpansion.DerivativeUnique
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.DepthTwo.MagnusExpansion.SymmetricPartTheorem
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.DepthTwo.MagnusExpansion.SurfaceRelatorCoordinates
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.DepthTwo.MagnusExpansion.DegreeThreeAlgebra
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.DepthTwo.MagnusExpansion.BlockDiagonalisable
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.DepthTwo.MagnusExpansion.Twist
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.DepthTwo.MagnusExpansion.Frames
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.DepthTwo.MagnusExpansion.DerivativeCommutes
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.DepthTwo.MagnusExpansion.EigenCovectors
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.DepthTwo.MagnusExpansion.FixedVectorsSpan
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.DepthTwo.MagnusExpansion.KernelLemma
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.DepthTwo.MagnusExpansion.RelatorFixed
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.DepthTwo.MagnusExpansion.LengthTwoBlock
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.DepthTwo.MagnusExpansion.TruncatedTensorDerivation
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.DepthTwo.CuspRelations.Theorem

namespace AbsoluteGrothendieck.SenOperatorDepthTwo.Top

open AbsoluteGrothendieck.SenOperatorDepthTwo

theorem depthTwo_of_projVanishing_of_logStable (p : ℕ) [Fact p.Prime] (hC : foxDerivProjectionVanishing p)
    (hH2c : logStableImpPowStable p) :
    depthTwoFromWeightsOneCusp p :=
  Top_of_pieces p hC (existsMagnusSeries_holds (p := p)) (cubeVanishingIsCoordCombination_holds (p := p)) (coordCombinationVanishesOnCube_holds (p := p))
    (magnusActionIsRep_holds (p := p)) (continuousRep_has_derivative (p := p)) (deriv_lengthTwo_block_eq_tensor_sum (p := p)) (linearBlock_diagonalisable_zero_one (p := p))
    (exists_foxData_freeBasis (p := p))
    (proj_contraction_proj_eq_zero_of_jet p (magnusActionEqJetMatrix_holds (p := p)) (jetOfDerivIsDeriv_holds (p := p)) (derivEqOfAgreeOnOpen_holds (p := p)))
    (deriv_degreeRaising_symmPart (p := p))
    (kernelBlock_eq_zero_of_degreeThree p (magnusActionIsRep_holds (p := p)) (continuousRep_has_derivative (p := p))
      (G6a_of p (deriv_lengthThree_fixes_relator (p := p)) (deriv_lengthThree_block_eq (p := p)) (deriv_lengthThree_leibniz (p := p)) (relator_magnus_degreeTwo_isUnit (p := p))) (kernelBlockZeroOfEquations_holds (p := p)))
    (wordBlockMatrix_diagonalisable (p := p))
    (H_of_pieces p (derivOfCyclotomicTwist_holds (p := p)) (existsFramesAtEveryLevel_holds (p := p)) (derivCommutesWithAction_holds (p := p)) hH2c
      (stableSubspaceSpannedByFixed_holds (p := p)) (senKernelLemmaOfFrame_holds (p := p)) (senConverseOfKernelInvariants_holds (p := p)))
    (eigenCovectorTransfer_holds (p := p))

theorem Top_of_H2c (p : ℕ) [Fact p.Prime] (hH2c : logStableImpPowStable p) : depthTwoFromWeightsOneCusp p :=
  depthTwo_of_projVanishing_of_logStable p (foxDerivProjectionVanishing_holds p) hH2c

end AbsoluteGrothendieck.SenOperatorDepthTwo.Top
