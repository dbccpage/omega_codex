import Gln.AnabelianGeometry.HilbertianFields.SpecializationStatements
import Gln.AnabelianGeometry.HilbertianFields.Proofs.PolynomialRootByInterpolation
set_option autoImplicit false

theorem HilbertianFields.HilbertianProofs.rational_root_is_polynomial : HilbertianFields.RationalRootIsPolynomial := fun E Ω _ _ _ _ E' t x h hc ht hx hm h0 =>
  HilbertianFields.HilbertianProofs.RationalRoots.exists_polynomial_root_of_mem_adjoin E Ω E' t x h hc ht hx hm h0
