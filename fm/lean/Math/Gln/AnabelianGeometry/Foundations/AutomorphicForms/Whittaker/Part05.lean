import Gln.AnabelianGeometry.Foundations.AutomorphicForms.Whittaker.OneColumn
import Gln.AnabelianGeometry.Foundations.AutomorphicForms.Whittaker.Part01
namespace PadicSections.G.FunctionFieldLanglands.B2
theorem whittakerPartialMean_of_parts : W1 → WhittakerFunctionUniqueness₂ → WhittakerPartialMean := fun w1 wu =>
  whittakerPartialMean_of_columnMatching (fun ka K Om _ _ _ _ gen K0 om ψ k fr _ _ h => whittaker_mirabolic_induction_step w1 wu fr (mirabolicWhittakerExistence_of_uniqueness w1 wu ka K Om gen K0 om ψ k fr) h) wu
end PadicSections.G.FunctionFieldLanglands.B2
