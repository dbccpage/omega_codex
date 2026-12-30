import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.TriangularTateAlgebras.LatticeChain.LatticeChainInduction
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.TriangularTateAlgebras.LatticeChain.MultiplicationIterates
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.TriangularTateAlgebras.LatticeChain.TateAlgebraGeneration
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.TriangularTateAlgebras.TriangularReduction.PolynomialAutomorphism
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.TriangularTateAlgebras.TriangularReduction.PolynomialDivision
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.TriangularTateAlgebras.TriangularReduction.Main
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.TriangularTateAlgebras.Coordinates.PowerTimesUnits
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.TriangularTateAlgebras.IndexPStep.Main
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.TriangularTateAlgebras.PrincipalUnitNormalForm.Main

namespace AbsoluteGrothendieck.UltrametricPolydiscs

variable (p : ℕ) [Fact p.Prime]

theorem principal_unit_normal_form : PrincipalUnitNormalForm p := a_A p

theorem additive_polynomial_reduction : AdditivePolynomialReduction p := co_Q p

theorem scaled_pth_power_step : ScaledPthPowerStep p := co_B p

theorem charP_polynomial_map_step : CharPPolynomialMapStep p := c_C p

theorem triangular_substitution_automorphism : TriangularSubstitutionAutomorphism := triangularSubstitutionAutomorphism_holds

theorem polynomial_span_over_additive_subring : PolynomialSpanOverAdditiveSubring p := polynomialSpanOverAdditiveSubring_holds p

theorem freeness_holds₃ : FreenessStatement p := fr_Free

theorem iterated_mul_p_vanishes_mod_maximal : IteratedMulPVanishesModMaximal p := iteratedMulPVanishesModMaximal_holds

theorem stepProperties_holds₄ : StepProperties p :=
  st_Step p (principal_unit_normal_form p) (additive_polynomial_reduction p) (scaled_pth_power_step p) (charP_polynomial_map_step p) triangular_substitution_automorphism (polynomial_span_over_additive_subring p) (freeness_holds₃ p)

theorem residueDiscPlaces_holds : DiscStatement p := residueDiscPlaces_of_stepProperties (stepProperties_holds₄ p) (iterated_mul_p_vanishes_mod_maximal p)

end AbsoluteGrothendieck.UltrametricPolydiscs
