import Gln.AnabelianGeometry.SectionConjecture.Jacobians.PicardDivisors
import Gln.AnabelianGeometry.SectionConjecture.Jacobians.PicardVariety
import Gln.AnabelianGeometry.SectionConjecture.Jacobians.IdealSheafIsomorphisms
import Gln.AnabelianGeometry.SectionConjecture.Jacobians.IdealOfAPoint

set_option autoImplicit false

namespace SectionsAndComplements.Jac
open Picard

theorem picard (hv : StValue) (hm : StModel) (hd : StDivisor) : StPicard := picard_of picVariety picRatio picLocal hv hm hd

end SectionsAndComplements.Jac
