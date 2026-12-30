import Gln.AbelianVarieties.PadicPeriodBound.TranscendenceDegreeOne.EllipticCurves.LegendreTheta.Main
import Gln.AbelianVarieties.PadicPeriodBound.TranscendenceDegreeOne.EllipticCurves.LegendreFamily.Fibre
import Gln.AbelianVarieties.PadicPeriodBound.TranscendenceDegreeOne.EllipticCurves.LegendreFamily.ThetaClass
import Gln.AbelianVarieties.PadicPeriodBound.TranscendenceDegreeOne.EllipticCurves.LegendreFamily.OrbitJoin
import Gln.AbelianVarieties.PadicPeriodBound.TranscendenceDegreeOne.EllipticCurves.KedlayaFrobenius.Main
import Gln.AbelianVarieties.PadicPeriodBound.TranscendenceDegreeOne.EllipticCurves.LegendreFamily.PairsTranscendenceDegree
import Gln.AbelianVarieties.PadicPeriodBound.TranscendenceDegreeOne.GaloisRepresentations.DeckOrbit.Main
import Gln.AbelianVarieties.MumfordTate.TateForms.Families.TowerSizes.Main
import Gln.AbelianVarieties.MumfordTate.TateForms.GaloisRepresentations.TorsionTower.Main
import Gln.AbelianVarieties.MumfordTate.TateForms.Assembly.AbelianFamily.ThetaQuotients
import Gln.AbelianVarieties.MumfordTate.TateForms.Assembly.AbelianFamily.ThetaGrowth
import Gln.AbelianVarieties.MumfordTate.TateForms.Assembly.AbelianFamily.ArithmeticLemmas

namespace TranscendenceDegreeOne
open MumfordTateTateForms.LG
attribute [local instance high] Families.wide
theorem tow : TowerBasePointsProperty := torsionTower_holds
theorem base : SizedFunctionsAreSmallPolynomials := functionFieldBase_holds
theorem disc : TowerDiscProperty := residueDisc_holds
theorem flat : FlatFrameAtMovingPoint := flatFrameAtMovingPoint_holds
theorem curve : CurveProperty := functionFieldCurve_holds
theorem gal : GalStmt := torsionTower_galois_holds
theorem gens : ThetaQuotientGenerators := thetaQuotientGenerators_holds
theorem hat : HatProperty := expansionPolynomial_holds
theorem band_statement_holds : BandProperty := thetaGrowth_band_holds
theorem char : CharactersPolynomialInGenerators := charactersPolynomialInGenerators_holds
theorem most : MostTorsionFarFromZeros := mostTorsionFarFromZeros_holds
theorem cauchy : CauchyEstimateWithInverses := cauchyEstimateWithInverses_holds
theorem scale : ScaleProperty := scaleProperty_holds
theorem form : SingleFormStatement := singleForm_holds
theorem cut : DerivationCutProperty := cutProperty_holds
theorem tower : ApproximatingTowers := towerStmt
theorem newton : EulerProductNewtonIdentity := eulerProductNewtonIdentity_holds
theorem prime : DegreeOnePlacePrimes := degreeOnePlacePrimes_holds
theorem gauss : GaussPolycircleCoefficientBound := gauss_polycircleCoefficientBound
theorem leg : LegendreSharpConditions := legendreSharpConditions_of_sigmaFibre sigma_fibre
theorem cls : ClassStatement₃ := theta_class_of_theta_of_fibre legendre_theta sigma_fibre
theorem periodBound_minusOneDiscTransport : MinusOneDiscTransport := minus_one_disc_transport
theorem orbit : OrbitProperty := orbit_of genericTower_holds
theorem periodBound_kedlaya_frobenius : KedlayaProposition := kedlaya_frobenius
theorem de : DeStmt := pairs_transcendence_degree_holds
theorem join : JoinProperty := joinProperty_holds orbit periodBound_kedlaya_frobenius
theorem head_of (h : Sharp 1) (s : Holds fun Φ l => Φ.Seeded l) : Head :=
  have d := de _ 1 (fun _ _ _ _ _ _ _ _ _ _ h => ⟨h.1.1, h.1.2.1⟩) ((sharp_iff 1).1 h)
  ⟨h, (degree_iff 1).2 d, join _ d s⟩
theorem all : TowerBasePointsProperty ∧ SizedFunctionsAreSmallPolynomials ∧ TowerDiscProperty ∧ FlatFrameAtMovingPoint ∧ CurveProperty ∧ GalStmt ∧ ThetaQuotientGenerators ∧ HatProperty ∧ BandProperty ∧ CharactersPolynomialInGenerators ∧ MostTorsionFarFromZeros ∧ CauchyEstimateWithInverses ∧ ScaleProperty ∧ SingleFormStatement ∧ DerivationCutProperty ∧ ApproximatingTowers ∧ EulerProductNewtonIdentity ∧ DegreeOnePlacePrimes ∧ GaussPolycircleCoefficientBound ∧ LegendreSharpConditions ∧ ClassStatement₃ ∧ MinusOneDiscTransport ∧ OrbitProperty ∧ KedlayaProposition ∧ DeStmt ∧ JoinProperty :=
  ⟨tow, base, disc, flat, curve, gal, gens, hat, band_statement_holds, char, most, cauchy, scale, form, cut, tower, newton, prime, gauss, leg, cls, periodBound_minusOneDiscTransport, orbit, periodBound_kedlaya_frobenius, de, join⟩
end TranscendenceDegreeOne
