import Gln.AnabelianGeometry.Foundations.Curves.Curves.WeilPairingPerfect.OfReciprocity
import Gln.AnabelianGeometry.Foundations.Curves.Curves.WeilReciprocity.Main

namespace PadicSections
namespace K

theorem ClPerf_main : PadicSections.V.WeilPairingPerfectPrimeLevel := pairingPerfectPrimeLevel_of_weilReciprocity weil_reciprocity_algClosed

end K
end PadicSections
