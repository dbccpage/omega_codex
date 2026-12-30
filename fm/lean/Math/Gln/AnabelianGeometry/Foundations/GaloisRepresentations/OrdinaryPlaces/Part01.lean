import Gln.AnabelianGeometry.Foundations.RepresentationTheory.Kolchin.Statement
import Gln.AnabelianGeometry.Foundations.FieldTheory.GaussJacobiSums.HasseDavenportLifting
import Mathlib

noncomputable section

namespace PadicSections
namespace G
namespace FunctionFieldLFunctionRoots

theorem functionFieldLFunctionRoots_HD_holds : PadicSections.G.FunctionFieldLFunctionRoots.HasseDavenportLifting₃ := by
  intro F F' R _ _ _ _ _ _ _ χ ψ hψ
  exact PadicSections.G.hasseDavenportLifting_holds F F' R χ ψ hψ

end FunctionFieldLFunctionRoots
end G
end PadicSections
