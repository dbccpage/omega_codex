import Mathlib
import Gln.AnabelianGeometry.Foundations.FieldTheory.KummerStep.Statement
import Gln.AnabelianGeometry.Foundations.FieldTheory.KummerStep.CharacterOfPrimeIndex

noncomputable section

namespace PadicSections
namespace G

theorem indexPrimeSubgroupIsCharacterKernel_holds : IndexPrimeSubgroupIsCharacterKernel := by
  intro K _ l n a hl N _ hNn hNi
  exact CharacterOfPrimeIndex.char_of_index hl N hNi

end G
end PadicSections
