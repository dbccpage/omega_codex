module

public import Mathlib.Data.Real.Basic

@[expose] public section

namespace Science.HeckeCharacters

variable {K : Type*} [Field K]

def IsTotallyPositive (x : K) : Prop := ∀ σ : K →+* ℝ, 0 < σ x

end Science.HeckeCharacters
