import Gln.AnabelianGeometry.Foundations.ClassFieldTheory.ArtinSchreierCharacter.Statement
import Gln.AnabelianGeometry.Foundations.ClassFieldTheory.FrobeniusElements.WellDefinedValue

noncomputable section
open scoped Classical

namespace PadicSections
namespace G
namespace FunctionFieldLFunctionRoots₂

open FunctionFieldLFunctionRoots

theorem asFr_holds : UnramifiedCharFrobeniusValue := by
  intro ka K _ _ _ _ hK R _ η x hI g g' hg hg'
  obtain ⟨p, hpc⟩ := CharP.exists ka
  have hp : p.Prime := CharP.char_is_prime ka p
  exact cFFrobL_holds p hp ka K hK Rˣ η x (fun w _ hw i hi => hI w hw i hi) g g' hg hg'

end FunctionFieldLFunctionRoots₂
end G
end PadicSections
