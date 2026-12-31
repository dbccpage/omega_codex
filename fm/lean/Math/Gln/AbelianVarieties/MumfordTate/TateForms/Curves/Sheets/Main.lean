import Gln.AbelianVarieties.MumfordTate.TateForms.Curves.Sheets.FixedElements
import Gln.AbelianVarieties.MumfordTate.TateForms.Curves.Sheets.Finiteness
import Gln.AbelianVarieties.MumfordTate.TateForms.Curves.Sheets.PrimitiveElement
import Gln.AbelianVarieties.MumfordTate.TateForms.Curves.Sheets.Norm
import Gln.AbelianVarieties.MumfordTate.TateForms.Curves.Sheets.Presentation
import Gln.AbelianVarieties.MumfordTate.TateForms.Curves.Sheets.DeckTransformations
import Gln.AbelianVarieties.MumfordTate.TateForms.Curves.Sheets.Series
import Gln.AbelianVarieties.MumfordTate.TateForms.Curves.Sheets.InverseInduction
import Gln.AbelianVarieties.MumfordTate.TateForms.Curves.Sheets.InverseNumerators
import Gln.AbelianVarieties.MumfordTate.TateForms.Curves.Sheets.Inverse
import Gln.AbelianVarieties.MumfordTate.TateForms.Curves.Sheets.SheetSums
import Gln.AbelianVarieties.MumfordTate.TateForms.Curves.Sheets.GaloisAction
import Gln.AbelianVarieties.MumfordTate.TateForms.Curves.Sheets.Entries

namespace MumfordTateTateForms.LU
theorem oPres' : SmallPolynomialPresentation := oPres oFin oPrim oNorm
theorem oInv' : SheetInverseStatement := oInv sheetInverseFirstPart_holds sheetInverseNumerators_holds
theorem oEnt' : EntriesAtConjugatePoints := oEnt oPres' oSer (oGal oFix oDeck)
end MumfordTateTateForms.LU
