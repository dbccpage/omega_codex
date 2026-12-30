import Mathlib
open NumberField
namespace DedekindConjecture
def Dedekind : Prop := ∀ (K : Type) [Field K] [NumberField K],
  ∃ g : ℂ → ℂ, Differentiable ℂ g ∧ ∀ s : ℂ, 1 < s.re → dedekindZeta K s = g s * riemannZeta s
end DedekindConjecture
