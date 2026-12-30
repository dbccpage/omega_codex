import Gln.AbcConjecture.NumberFields.Torelli.Jacobian.Statements
import Gln.AbcConjecture.NumberFields.Torelli.Curve.Corollaries
import Gln.AbcConjecture.NumberFields.Torelli.Jacobian.WeylLemma
import Gln.AbcConjecture.NumberFields.Torelli.Jacobian.Divergence
import Gln.AbcConjecture.NumberFields.Torelli.Jacobian.TopFormsExact
import Gln.AbcConjecture.NumberFields.Torelli.Jacobian.RieszWeakDirichlet
import Gln.AbcConjecture.NumberFields.Torelli.Jacobian.DirichletRegularity
import Gln.AbcConjecture.NumberFields.Torelli.Jacobian.LocalPrimitive
import Gln.AbcConjecture.NumberFields.Torelli.Jacobian.ChainIntegrals
import Gln.AbcConjecture.NumberFields.Torelli.Jacobian.ExactForms
import Gln.AbcConjecture.NumberFields.Torelli.Jacobian.WeakSolutions
import Gln.AbcConjecture.NumberFields.Torelli.Jacobian.SegmentWeakSolution
import Gln.AbcConjecture.NumberFields.Torelli.Jacobian.ChainWeakSolution
import Gln.AbcConjecture.NumberFields.Torelli.Jacobian.PoissonEquation
import Gln.AbcConjecture.NumberFields.Torelli.Jacobian.OrthonormalBasis
import Gln.AbcConjecture.NumberFields.Torelli.Jacobian.PeriodPairing
import Gln.AbcConjecture.NumberFields.Torelli.Jacobian.AbelMap
import Gln.AbcConjecture.NumberFields.Torelli.Jacobian.PeriodSurjective
import Gln.AbcConjecture.NumberFields.Torelli.Jacobian.AbelConverse
import Gln.AbcConjecture.NumberFields.Torelli.Jacobian.AbelPrincipalDivisorSum
import Gln.AbcConjecture.NumberFields.Torelli.Jacobian.Existence
import Gln.AbcConjecture.NumberFields.Torelli.Jacobian.HyperellipticCurve
import Gln.AbcConjecture.NumberFields.Torelli.Jacobian.EveryGenus

namespace AbcNumberFields.Torelli

theorem Abel.done [UptoEnergy] : Abel.Stages where
  weyl := Abel.weyl_proof
  divergence := Abel.divergence_proof
  topExact := Abel.topExact_proof
  riesz := Abel.riesz_proof
  dirichlet := Abel.dirichlet_proof
  localPrim := Abel.localPrim_proof
  joinLaws := Abel.joinLaws_proof
  exact := Abel.exact_proof
  weakLaws := Abel.weakLaws_proof
  thomStep := Abel.thomStep_proof
  thom := Abel.thom_proof
  solvable := Abel.solvable_proof
  basisExists := Abel.basisExists_proof
  pairing := Abel.pairing_proof
  abelMap := Abel.abelMap_proof
  onto := Abel.onto_proof
  abelDual := Abel.abelDual_proof
  abelSum := Abel.abelSum_proof
  top := Abel.top_proof
  oddCurve := Abel.oddCurve_proof
  occurs := Abel.occurs_proof

end AbcNumberFields.Torelli
