import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.FunctionFields.HyperellipticInvolution
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.FunctionFields.HyperellipticExamples
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.FunctionFields.ConstantFieldExtension
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.FunctionFields.GeneralHyperplaneSection
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.FunctionFields.ProPGenerators
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.FunctionFields.RiemannRochSpaces
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.FunctionFields.Traces
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.FunctionFields.PowerSeriesExpansion
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.FunctionFields.PlaceStabilizer

namespace AbsoluteGrothendieck.FunctionFieldAdelesRiemannRoch
theorem w63_Ord (k : Type) [Field k] [CharZero k] [IsAlgClosed k] (F : Type) [Field F] [Algebra (RatFunc k) F]
    [FiniteDimensional (RatFunc k) F] [Algebra k F] [IsScalarTower k (RatFunc k) F] :
    OrderStatement k F := primitivePartOrderPPoint_holds

theorem poleDivisorDegree_holds (k : Type) [Field k] [CharZero k] [IsAlgClosed k] (F : Type) [Field F] [Algebra (RatFunc k) F]
    [FiniteDimensional (RatFunc k) F] [Algebra k F] [IsScalarTower k (RatFunc k) F] :
    PoleDivisorDegree k F := poleDivisorDegree_holds₂

theorem riemannRochTheorem_holds (k : Type) [Field k] [CharZero k] [IsAlgClosed k] (F : Type) [Field F] [Algebra (RatFunc k) F]
    [FiniteDimensional (RatFunc k) F] [Algebra k F] [IsScalarTower k (RatFunc k) F] :
    RiemannRochTheorem k F := rr

theorem cliffordInequality_holds₂ (k : Type) [Field k] [CharZero k] [IsAlgClosed k] (F : Type) [Field F] [Algebra (RatFunc k) F]
    [FiniteDimensional (RatFunc k) F] [Algebra k F] [IsScalarTower k (RatFunc k) F] :
    CliffordInequality k F := cliffordInequality_holds₃

theorem cliffordEqualityCase_holds₂ (k : Type) [Field k] [CharZero k] [IsAlgClosed k] (F : Type) [Field F] [Algebra (RatFunc k) F]
    [FiniteDimensional (RatFunc k) F] [Algebra k F] [IsScalarTower k (RatFunc k) F] :
    CliffordEqualityCase k F := clifford_equality_case

theorem canonicalSystemSeparates_holds (k : Type) [Field k] [CharZero k] [IsAlgClosed k] (F : Type) [Field F] [Algebra (RatFunc k) F]
    [FiniteDimensional (RatFunc k) F] [Algebra k F] [IsScalarTower k (RatFunc k) F] :
    CanonicalSeparatesUnlessHyperelliptic k F := sep

theorem canonicalMapDegree_holds (k : Type) [Field k] [CharZero k] [IsAlgClosed k] (F : Type) [Field F] [Algebra (RatFunc k) F]
    [FiniteDimensional (RatFunc k) F] [Algebra k F] [IsScalarTower k (RatFunc k) F] :
    CanonicalMapDegree k F := canonical_map_birational_or_hyperelliptic

theorem canonicalRatiosGenerate_holds₂ (k : Type) [Field k] [CharZero k] [IsAlgClosed k] (F : Type) [Field F] [Algebra (RatFunc k) F]
    [FiniteDimensional (RatFunc k) F] [Algebra k F] [IsScalarTower k (RatFunc k) F] :
    CanonicalRatiosGenerate k F := canonicalRatiosGenerate_holds

theorem w63_G0 (k : Type) [Field k] [CharZero k] [IsAlgClosed k] (F : Type) [Field F] [Algebra (RatFunc k) F]
    [FiniteDimensional (RatFunc k) F] [Algebra k F] [IsScalarTower k (RatFunc k) F] :
    GenusZeroStatement k F := g0

theorem functionField_degreeBound_holds (k : Type) [Field k] [CharZero k] [IsAlgClosed k] (F : Type) [Field F] [Algebra (RatFunc k) F]
    [FiniteDimensional (RatFunc k) F] [Algebra k F] [IsScalarTower k (RatFunc k) F] :
    DegreeLowerBound k F := degs

theorem fundamentalEquality_holds (k : Type) [Field k] [CharZero k] [IsAlgClosed k] (F : Type) [Field F] [Algebra (RatFunc k) F]
    [FiniteDimensional (RatFunc k) F] [Algebra k F] [IsScalarTower k (RatFunc k) F] :
    FundamentalEquality k F := fund

theorem riemannHurwitzFormula_holds₄ (k : Type) [Field k] [CharZero k] [IsAlgClosed k] (F : Type) [Field F] [Algebra (RatFunc k) F]
    [FiniteDimensional (RatFunc k) F] [Algebra k F] [IsScalarTower k (RatFunc k) F] :
    RiemannHurwitzFormula k F := rh

theorem functionField_extensionStatement_holds (k : Type) [Field k] [CharZero k] [IsAlgClosed k] (F : Type) [Field F] [Algebra (RatFunc k) F]
    [FiniteDimensional (RatFunc k) F] [Algebra k F] [IsScalarTower k (RatFunc k) F] :
    ExtensionStatement k F := ext

theorem w63_Pts (k : Type) [Field k] [CharZero k] [IsAlgClosed k] (F : Type) [Field F] [Algebra (RatFunc k) F]
    [FiniteDimensional (RatFunc k) F] [Algebra k F] [IsScalarTower k (RatFunc k) F] :
    ClassPointsExist k F := pts

theorem generalMemberSimpleZeros_holds (k : Type) [Field k] [CharZero k] [IsAlgClosed k] (F : Type) [Field F] [Algebra (RatFunc k) F]
    [FiniteDimensional (RatFunc k) F] [Algebra k F] [IsScalarTower k (RatFunc k) F] :
    GeneralMemberSimpleZeros k F := hyp

theorem conormProperties_holds₂ (k : Type) [Field k] [CharZero k] [IsAlgClosed k] (F : Type) [Field F] [Algebra (RatFunc k) F]
    [FiniteDimensional (RatFunc k) F] [Algebra k F] [IsScalarTower k (RatFunc k) F] :
    PullbackProperties k F := pull

theorem curveUniqueness_holds₂ (k : Type) [Field k] [CharZero k] [IsAlgClosed k] (F : Type) [Field F] [Algebra (RatFunc k) F]
    [FiniteDimensional (RatFunc k) F] [Algebra k F] [IsScalarTower k (RatFunc k) F] :
    CurveUniqueness k F := same

theorem automorphismActionOnRegularForms_holds (k : Type) [Field k] [CharZero k] [IsAlgClosed k] (F : Type) [Field F] [Algebra (RatFunc k) F]
    [FiniteDimensional (RatFunc k) F] [Algebra k F] [IsScalarTower k (RatFunc k) F] :
    AutomorphismActionOnRegularForms k F := invo

theorem functionField_existsCompleteCurveInstance (k : Type) [Field k] [CharZero k] [IsAlgClosed k] (F : Type) [Field F] [Algebra (RatFunc k) F]
    [FiniteDimensional (RatFunc k) F] [Algebra k F] [IsScalarTower k (RatFunc k) F] :
    ExistsCompleteCurveInstance k F := inst

theorem everyGenusOccurs_holds (k : Type) [Field k] [CharZero k] [IsAlgClosed k] : EveryGenusOccurs k := instEx

theorem genusZero_generationStatement_holds (p : ℕ) [Fact p.Prime] : AbsoluteGrothendieck.L0.KummerGeneratorsStatement p := gens p

theorem riemannRochSpaceBounds_holds (k : Type) [Field k] [CharZero k] [IsAlgClosed k] (F : Type) [Field F] [Algebra (RatFunc k) F]
    [FiniteDimensional (RatFunc k) F] [Algebra k F] [IsScalarTower k (RatFunc k) F] :
    RiemannRochSpaceBounds k F := f1

theorem integralClosureStrongApproximation_holds (k : Type) [Field k] [CharZero k] [IsAlgClosed k] (F : Type) [Field F] [Algebra (RatFunc k) F]
    [FiniteDimensional (RatFunc k) F] [Algebra k F] [IsScalarTower k (RatFunc k) F] :
    IntegralClosureStrongApproximation k F := f4

theorem traceLogDerivPrincipalParts_holds (k : Type) [Field k] [CharZero k] [IsAlgClosed k] (F : Type) [Field F] [Algebra (RatFunc k) F]
    [FiniteDimensional (RatFunc k) F] [Algebra k F] [IsScalarTower k (RatFunc k) F] :
    TraceLogDerivPrincipalParts k F := trA

theorem poleDetectedByTrace_holds (k : Type) [Field k] [CharZero k] [IsAlgClosed k] (F : Type) [Field F] [Algebra (RatFunc k) F]
    [FiniteDimensional (RatFunc k) F] [Algebra k F] [IsScalarTower k (RatFunc k) F] :
    PoleDetectedByTrace k F := trB

theorem w63_Exp (k : Type) [Field k] [CharZero k] [IsAlgClosed k] (F : Type) [Field F] [Algebra (RatFunc k) F]
    [FiniteDimensional (RatFunc k) F] [Algebra k F] [IsScalarTower k (RatFunc k) F] :
    FirstAuxiliaryStatement k F := expansion_at_place

theorem w63_Stab (k : Type) [Field k] [CharZero k] [IsAlgClosed k] (F : Type) [Field F] [Algebra (RatFunc k) F]
    [FiniteDimensional (RatFunc k) F] [Algebra k F] [IsScalarTower k (RatFunc k) F] :
    StabilityStatement k F := stab

theorem placeStabiliserProP_holds (k : Type) [Field k] [CharZero k] [IsAlgClosed k] (F : Type) [Field F] [Algebra (RatFunc k) F]
    [FiniteDimensional (RatFunc k) F] [Algebra k F] [IsScalarTower k (RatFunc k) F] :
    PlaceStabiliserProP k F := placeStabiliserProP_holds₂

theorem padicExpansionConverges_holds (p : ℕ) [Fact p.Prime] : PadicExpansionConverges p := f5 p
end AbsoluteGrothendieck.FunctionFieldAdelesRiemannRoch
