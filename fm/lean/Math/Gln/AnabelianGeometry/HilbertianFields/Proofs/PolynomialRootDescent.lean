import Gln.AnabelianGeometry.HilbertianFields.AbsoluteValueStatements
import Gln.AnabelianGeometry.HilbertianFields.Proofs.RootDescentToBaseField
set_option autoImplicit false

theorem HilbertianFields.HilbertianProofs.polynomial_root_descent : HilbertianFields.PolynomialRootDescent := fun _ _ _ _ _ S t φ h hK hS ht hm h0 =>
  HilbertianFields.HilbertianProofs.RootDescent.exists_isRoot_of_algebraically_closed_in _ h hK hm (HilbertianFields.HilbertianProofs.RootDescent.substitution_comp_eq_zero_of_infinite_zeros S t φ h hS ht h0)
