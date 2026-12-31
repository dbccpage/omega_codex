import Gln.AnabelianGeometry.Foundations.Curves.GaloisSymmetry.Reduction
import Gln.AnabelianGeometry.Foundations.FieldTheory.FunctionFieldBasics.FiniteZerosPoles
import Gln.AnabelianGeometry.Foundations.Valuations.PlacesAbove.Finiteness
import Gln.AnabelianGeometry.Foundations.FieldTheory.GaloisModel.Main
import Gln.AnabelianGeometry.Foundations.LocalFields.WittRing.Completeness

noncomputable section

namespace PadicSections
namespace G
namespace Hzk

open HE KummerReductionSourceData TruncatedWittModel

theorem digitWordLemmaFieldPart_of_galoisModelSubmodule (hBL3 : GaloisModelSubmoduleStatement) : DigitWordLemmaFieldPart :=
  HzkLkaTop_of hBL3 (finiteZerosAndPoles_of_finite_above finiteValuationsAbove_proof)

theorem digitWordLemmaFieldPart_of_frobeniusLevelData (hBL2 : FrobeniusLevelData.LevelSubmoduleStatementDVR) : DigitWordLemmaFieldPart :=
  digitWordLemmaFieldPart_of_galoisModelSubmodule (cover_statement_of_level_statement R1c_holds hBL2)

end Hzk
end G
end PadicSections
