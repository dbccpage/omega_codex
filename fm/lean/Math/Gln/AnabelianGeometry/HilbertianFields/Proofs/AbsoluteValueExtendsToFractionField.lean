import Gln.AnabelianGeometry.HilbertianFields.AbsoluteValueStatements
import Gln.AnabelianGeometry.HilbertianFields.Proofs.FractionFieldAbsoluteValue
set_option autoImplicit false

namespace HilbertianFields.HilbertianProofs

theorem absolute_value_extends_to_fraction_field : HilbertianFields.AbsoluteValueExtendsToFractionField := fun R K _ _ _ _ v => FractionFieldAbsoluteValue₂.exists_absoluteValue_extension_fractionRing R K v

end HilbertianFields.HilbertianProofs
