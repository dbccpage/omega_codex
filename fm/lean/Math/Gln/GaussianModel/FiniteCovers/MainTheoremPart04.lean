import Gln.GaussianModel.FiniteCovers.MainTheoremPart02
import Gln.GaussianModel.FiniteCovers.MainTheoremPart03
import Gln.GaussianModel.FiniteCovers.Assembly.Purity.Companions

namespace FiniteCoverTheory.Main
open Statement

theorem compatible : Covers.Compatible := Join.compatible

theorem galois_representations : GaloisRepresentations := Join.galoisRepresentations compatible

theorem holomorphic_forms : HolomorphicForms := Rational.holomorphicForms artin_at_every_prime galois_representations

end FiniteCoverTheory.Main
