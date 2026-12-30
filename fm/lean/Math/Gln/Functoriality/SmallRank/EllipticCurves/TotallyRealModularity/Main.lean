import Gln.Functoriality.SmallRank.EllipticCurves.TotallyRealModularity.Assembly
import Gln.Functoriality.SmallRank.GaloisRepresentations.HilbertModularForms.Main
namespace TotallyRealModularity
theorem lift2_holds : Lift2 := lift2_of_supercuspidal_of_steinberg HilbertGaloisRepresentation.g1.1 HilbertGaloisRepresentation.g1.2
theorem main : Main := main_of lift2_holds
theorem totallyRealEllipticStatement_holds : TotallyRealEllipticStatement.Main := totallyRealElliptic_main_of_inputs lift2_holds
theorem satoTateCM : SatoTateNonCMTotallyReal := satoTateCM_lift lift2_holds
theorem realJModularityAwayFrom0And1728_holds : RealJModularityAwayFrom0And1728 := realJModularityAwayFrom0And1728_of_inputs lift2_holds
theorem genus2 : ReciprocalGenusTwoModularity := genus2_of lift2_holds
theorem modularity_totallyReal : ModularityTotallyRealFields := modT setup lift2_holds
theorem modFld : ModularityTotallyRealSubfields := modF setup lift2_holds
end TotallyRealModularity
