import Gln.ForMathlib.NumberTheory.HeckeL.Defs
import Gln.ForMathlib.NumberTheory.PrimeIdealTheorem.Mangoldt.Defs

open scoped NumberField

noncomputable section

namespace Science.PrimeIdealTheorem

variable {K : Type*} [Field K] [NumberField K]

def mangoldtCoeff (χ : Ideal (𝓞 K) →*₀ ℂ) (n : ℕ) : ℂ :=
  HeckeL.idealCoeff (fun a => χ a * (idealMangoldt a : ℂ)) n

end Science.PrimeIdealTheorem
