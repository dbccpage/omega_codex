import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Definitions.AlgebraicCurve.DivisorClassGroup
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Proofs.OpenCommand
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Proofs.Places.ValuationEquivOfSubring
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Definitions.AlgebraicCurve.RatFuncPlaces

open AlgebraicCurve
theorem FermatLemmas.Dup.AlgebraicCurve.Place.isEquiv_adicValuation_of_valuationSubring_eq {K F : Type*} [Field K] [Field F] [Algebra K F] (v : Place K F) {Γ : Type*}
    [LinearOrderedCommGroupWithZero Γ] {w : Valuation F Γ}
    (h : w.valuationSubring = v.toValuationSubring) :
    w.IsEquiv v.adicValuation := by p2m_exact_reverting @_root_.FermatProofs.S_AlgebraicCurve_Place_isEquiv_adicValuation_of_valuationSubring_eq.solution
#p2m_type_eq_warn FermatLemmas.Dup.AlgebraicCurve.Place.isEquiv_adicValuation_of_valuationSubring_eq AlgebraicCurve.Place.isEquiv_adicValuation_of_valuationSubring_eq
