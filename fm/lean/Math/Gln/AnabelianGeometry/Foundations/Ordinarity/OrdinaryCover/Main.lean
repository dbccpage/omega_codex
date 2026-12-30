import Mathlib
import Gln.AnabelianGeometry.Foundations.Ordinarity.OrdinaryCover.SingleFromFamily
import Gln.AnabelianGeometry.Foundations.Ordinarity.OrdinaryCover.FamilyForm
import Gln.AnabelianGeometry.Foundations.Ordinarity.Frobenius.ModelsAssembly
import Gln.AnabelianGeometry.Foundations.Ordinarity.Frobenius.DescentToFiniteField
import Gln.AnabelianGeometry.Foundations.Ordinarity.Divisors.PlaceExistence
import Gln.AnabelianGeometry.Foundations.Ordinarity.Frobenius.PlacesFixedByPower
import Gln.AnabelianGeometry.Foundations.Ordinarity.Divisors.ZerosFinite
import Gln.AnabelianGeometry.Foundations.Ordinarity.TraceFormula.FromCharacterProperties
import Gln.AnabelianGeometry.Foundations.Ordinarity.Automorphisms.Finiteness
import Gln.AnabelianGeometry.Foundations.Ordinarity.Torsion.DegreeZeroClassesTorsion
import Gln.AnabelianGeometry.Foundations.Ordinarity.Torsion.TorsionPlacesFiniteField
import Gln.AnabelianGeometry.Foundations.Ordinarity.Torsion.CharTorsionFiniteField
import Gln.AnabelianGeometry.Foundations.Ordinarity.RiemannRoch.PlaceClassInjective
import Gln.AnabelianGeometry.Foundations.Ordinarity.Characters.AssemblyFiniteField
import Gln.AnabelianGeometry.Foundations.Ordinarity.NonHyperelliptic.MainFiniteField
import Gln.AnabelianGeometry.Foundations.Ordinarity.NonHyperelliptic.RiemannRochBoundFiniteField
import Gln.AnabelianGeometry.Foundations.Ordinarity.NonHyperelliptic.Uniformizer
import Gln.AnabelianGeometry.Foundations.Ordinarity.NonHyperelliptic.PlacesOverQuadraticExtension
import Gln.AnabelianGeometry.Foundations.Ordinarity.NonHyperelliptic.MobiusFixedPlace
import Gln.AnabelianGeometry.Foundations.Ordinarity.Torsion.EquivalentHypotheses
import Gln.AnabelianGeometry.Foundations.Ordinarity.Frobenius.IterateFixedPlaces
import Gln.AnabelianGeometry.Foundations.Ordinarity.Divisors.ZeroDivisorConstant
import Gln.AnabelianGeometry.Foundations.Ordinarity.TraceFormula.CartierProperties
import Gln.AnabelianGeometry.Foundations.Ordinarity.RiemannRoch.FormsFiniteField
import Gln.AnabelianGeometry.Foundations.Ordinarity.RiemannRoch.SeparatingPlaces
import Gln.AnabelianGeometry.Foundations.Ordinarity.Divisors.Nullstellensatz
import Gln.AnabelianGeometry.Foundations.OrdinaryCovers.CartierOperator.Main
import Gln.AnabelianGeometry.Foundations.CurvesGoodReduction.Curves.BasicProperties
import Gln.AnabelianGeometry.Foundations.CurvesGoodReduction.Curves.PlacesDegreeOne
import Gln.AnabelianGeometry.Foundations.CurvesGoodReduction.Curves.PrincipalDegreeZero
import Gln.AnabelianGeometry.Foundations.CurvesGoodReduction.Curves.MovingLemma
import Gln.AnabelianGeometry.Foundations.Curves.Curves.RiemannRoch.AlgebraicallyClosed
import Gln.AnabelianGeometry.Foundations.Curves.Curves.RiemannRoch.PoleDegree
import Gln.AnabelianGeometry.Foundations.Ordinarity.Existence.MainFiniteField
import Gln.AnabelianGeometry.Foundations.Ordinarity.RationalClasses.SemilinearFixedVectorsSpan


namespace PadicSections
namespace O
open PadicSections.B

structure OrdinaryCoverHypotheses (q : ℕ) : Prop where
  pair : PadicSections.V.WeilPairingExists₂.{0}
  wr : PadicSections.V.WeilReciprocity₂.{0}
  divP : PadicSections.V.Pic0DivisibleCharZeroOrAlgOverFinite
  perf : PadicSections.V.PairingPerfectCharZeroOrAlgOverFinite
  fin : PadicSections.V.PicTorsionFiniteCharZeroOrAlgOverFinite
  riemannRochCanonical : PadicSections.V.RiemannRochCanonicalFiniteClosure
  h0q : PadicSections.V.HolomorphicFormsDimFiniteClosure₂

theorem OrdOne_finalC (q : ℕ) (h : OrdinaryCoverHypotheses q) : OrdinaryCoverSingleForm.{0} q := by
  have hB := PadicSections.V.CBaseT_base
  have hD1 := PadicSections.V.CPDeg1_main
  have hRR := PadicSections.K.riemannRoch_algClosed
  have hDP := PadicSections.V.principal_degree_zero_of_riemannRoch hB hRR
  have hMv := PadicSections.V.CPMove_main hB hRR
  have hCh : CharacterHypsAlgebraic := ⟨hB, hRR, hD1, hDP, hMv, h.pair, h.wr, h.divP, h.perf, h.fin⟩
  have hDH : ∀ q' : ℕ, DlogHolomorphic.{0} q' := fun q' => (PadicSections.Z.cartier_properties.{0} q').2.2.2.1
  have hDI : ∀ q' : ℕ, DlogIndependent.{0} q' := fun q' => (PadicSections.Z.cartier_properties.{0} q').2.2.2.2.1
  have hPF := placeFixedByFrobeniusPow_of_zerosFinite q nonzeroFunctionZerosFinite_holds
  have hMo : FiniteFieldModelExists.{0} q := exists_finiteFieldModel_of_descent q (frobeniusDescent_holds q) functionFieldHasPlace_holds hPF
  have hEx : EigenclassExistence.{0} q := eigenclassExistence_of_hypothesesFbar (q := q) ⟨hB, hRR, hD1, h.riemannRochCanonical, h.divP, h.fin,
    pic0_char_torsion_finite_algebraic_of_dlog hB h.h0q hDH hDI, fun q' => langSemilinearFixedSpan_holds q', frobeniusFixedClassesFinite_of_hypsAlgebraic q hCh, pairingCharBimultiplicative_of_hypsAlgebraic q hCh,
    pairingCharKernel_of_hypsAlgebraic q hCh, pairingCharSemilinearTrivial_of_algebraic q hCh, charSumEqEffectiveDivisorSum_of_hypsAlgebraic q hCh⟩
  have hTr : EigenclassTraceFormula.{0} q := eigenclassTraceFormula_of_characterProperties q (cartierFacts_holds q) (riemannRochForForms_of_canonicalFiniteClosure q hB h.riemannRochCanonical)
    (frobeniusPowFixedPlacesFinite_of_base q hB) (placesDegreeOne_of_degreeOne q hD1) (constant_of_divisor_eq_zero_of_curveFacts hB q) (principal_degree_of_degPrin q hDP)
    (movingLemma_of_divisorMovingLemma q hMv) (nullstellensatz_regularOff_of_curveFacts hB q) (regularOff_separates_places₂ q hB hRR hDP) (existsPrincipalDivisor_of_base q hB)
    (frobeniusFixedClassesFinite_of_hypsAlgebraic q hCh) (charSumEqEffectiveDivisorSum_of_hypsAlgebraic q hCh) (charSumNsmulCharEqPow_of_hypsAlgebraic q hCh) (characterAlgebraic_coeff_neg q hCh)
  have hAut : SemilinearAutFinite.{0} q := finite_aut_of_finite_linear_aut q (finite_aut_of_torsion_places_algebraic q hB hRR
    (degreeZeroDivisorTorsion_of_model q hMo hPF (frobeniusFixedClassesFinite_of_hypsAlgebraic q hCh) hB)
    (finiteTorsionPlacesAlgebraic_of_algebraic_charTorsion h.fin (pic0TorsFiniteCharAlgebraic_of_dlogIndependent hB h.h0q hDH hDI) (place_eq_of_principal_sub_of_curveFacts hB)))
  exact ordinaryCover_single_of_family q (ordinaryClassFamily_of_eigenclass q hMo hEx hTr) hAut
    (not_hyperelliptic_of_free_aut_fbar q uniformizersExist_holds PadicSections.K.poleDegreeEqFieldDegree_holds (riemannRochLargeDegree_of_canonical hB h.riemannRochCanonical) mobiusFixesPlace_holds
      quadraticPlaceFibreLeTwo_holds)

end O
end PadicSections
