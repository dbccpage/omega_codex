import Gln.Functoriality.SmallRank.EllipticCurves.TwistedModularCurve.DivisionPolynomialFamily
open CharactersWithLocalConditions AutomorphyLiftingStatement EllipticTateModule EllipticTateModule.GoodReductionValuationRing
noncomputable section
namespace TotallyRealModularity.P

theorem unr : Unr :=
  ⟨fun _ hP => exO hP,
    fun _ _ hP h => ⟨fun _ h' => U.valuationSubring_eq_of_centered hP h h', fun _ hg z => U.val_dec hP h hg z,
      fun _ hl lP _ hz vz => U.unr_val hP h hl lP hz vz⟩,
    fun F S t hF hS hd => U.approx F S t hF hS hd⟩

end TotallyRealModularity.P
