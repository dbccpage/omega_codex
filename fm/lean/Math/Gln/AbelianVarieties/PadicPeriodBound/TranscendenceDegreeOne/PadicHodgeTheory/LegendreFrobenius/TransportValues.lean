import Gln.AbelianVarieties.PadicPeriodBound.TranscendenceDegreeOne.PadicHodgeTheory.LegendreFrobenius.TransportMatrix
import Gln.AbelianVarieties.PadicPeriodBound.TranscendenceDegreeOne.PadicHodgeTheory.LegendreFrobenius.Flatness

namespace MumfordTateTateForms.LG.Sd
theorem transport_properties : TransportMatrixLemma := K.transport_properties_of_cocycle fun _ _ _ _ _ => K.transportSeries_mul
theorem valueStatement_holds : ValStmt := transport_values_of_transport_properties transport_properties
end MumfordTateTateForms.LG.Sd
