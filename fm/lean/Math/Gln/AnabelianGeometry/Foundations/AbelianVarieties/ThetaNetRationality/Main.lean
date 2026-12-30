import Mathlib
import Gln.AnabelianGeometry.Foundations.AbelianVarieties.ThetaNetRationality.LatticeProducts
import Gln.AnabelianGeometry.Foundations.AbelianVarieties.ThetaNetRationality.GaloisInvariance
import Gln.AnabelianGeometry.Foundations.AbelianVarieties.ThetaNetRationality.FieldOfPoints

noncomputable section
namespace PadicSections.G.ThetaVarieties

theorem thetaNetRationality_of (hC0x : C0) (hJ5 : J5) (hJ6 : J6) (hJg : PlaceDivisorFifteenthStatement) (hPv : PlaceDivisorSecondStatement) (hGv : GenericValuesStatement) (hJ0 : J0)
    (hJa : CurveWithFormFirstStatement) (hJ2 : J2) (hJ4 : J4) (hJL : CurveWithFormSecondStatement) (hAc : PlaceDivisorThirdStatement) : J7a :=
  thetaProductRational_of_fixed_of_mem (netProductsFixed_of hJ2 hJ4 hJ5 hAc)
    (netProductsMemOfFixed_of hC0x hJ5 hJ6 hJg hPv hGv hJ0 hJa hJ2 hJL)

end PadicSections.G.ThetaVarieties
