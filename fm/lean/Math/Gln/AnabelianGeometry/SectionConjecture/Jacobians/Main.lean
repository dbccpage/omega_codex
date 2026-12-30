import Gln.AnabelianGeometry.SectionConjecture.Jacobians.ValuativeCriterion
import Gln.AnabelianGeometry.SectionConjecture.Jacobians.SmoothProperModels
import Gln.AnabelianGeometry.SectionConjecture.Jacobians.Divisors
import Gln.AnabelianGeometry.SectionConjecture.Jacobians.DivisorOfZeros
import Gln.AnabelianGeometry.SectionConjecture.Jacobians.ExtensionOfConstants
import Gln.AnabelianGeometry.SectionConjecture.Jacobians.AbelTheorem
import Gln.AnabelianGeometry.SectionConjecture.Jacobians.PicardAbelJacobiInjective
import Gln.AnabelianGeometry.SectionConjecture.Jacobians.GeneratedSubvariety
import Gln.AnabelianGeometry.SectionConjecture.Jacobians.Albanese
import Gln.AnabelianGeometry.SectionConjecture.Jacobians.DescentOfHomomorphisms
import Gln.AnabelianGeometry.SectionConjecture.Jacobians.SpreadingOut
import Gln.AnabelianGeometry.SectionConjecture.Jacobians.CharacteristicZero
import Gln.AnabelianGeometry.SectionConjecture.Jacobians.Existence
import Gln.AnabelianGeometry.SectionConjecture.Jacobians.NeronOggShafarevich
import Gln.AnabelianGeometry.SectionConjecture.Jacobians.LocalWeil
import Gln.AnabelianGeometry.SectionConjecture.Jacobians.ClassGroupWeil
import Gln.AnabelianGeometry.SectionConjecture.Jacobians.Faltings

set_option autoImplicit false

namespace SectionsAndComplements.Jac.Main

theorem stModel : StModel := model value
theorem stDivisor : StDivisor := divisor fibre
theorem stDescend : StDescend := descend spread
theorem stAbel : StAbel := abel value stDivisor constants
theorem stGenerate : StGenerate := generate value stModel stDivisor stAbel
theorem stClosed : StClosed := closed (picard value stModel stDivisor) stGenerate stAbel

theorem albanese_holds : Albanese := albanese (albaneseClosed value stAbel stGenerate) stDescend
theorem jacobian_holds : Jacobian := jacobian value stClosed albanese_holds stDescend
theorem jacobianExists_holds : MainClauses.AnabelianReciprocity.AnabelianReciprocityLaw.Jacobians.JacobianExists :=
  jacobianExists value stModel stDivisor constants (generates value stModel stDivisor stAbel) jacobian_holds albanese_holds
theorem classGroupLocal_holds : MainClauses.AnabelianReciprocity.AnabelianReciprocityLaw.Reduction.ClassGroupLocal := classGroupLocal stDivisor jacobian_holds localModel localWeil
theorem classGroupGlobal_holds : MainClauses.AnabelianReciprocity.AnabelianReciprocityLaw.Reduction.ClassGroupGlobal := classGroupGlobal stDivisor jacobian_holds weil
theorem classGroupWeil_holds : MainClauses.AnabelianReciprocity.AnabelianReciprocityLaw.DeRham.ClassGroupWeil := classGroupWeil stDivisor jacobian_holds weil

end SectionsAndComplements.Jac.Main
