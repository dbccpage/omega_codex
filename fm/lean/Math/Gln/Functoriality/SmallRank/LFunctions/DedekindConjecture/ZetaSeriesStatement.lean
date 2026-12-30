import Mathlib

namespace DedekindStatement

open NumberField

noncomputable def dedekindZetaSeries (K : Type) [Field K] [NumberField K] (s : ℂ) : ℂ :=
  ∑' I : {I : Ideal (𝓞 K) // I ≠ ⊥}, 1 / ((Nat.card (𝓞 K ⧸ I.1) : ℕ) : ℂ) ^ s

noncomputable def riemannZetaSeries (s : ℂ) : ℂ :=
  ∑' n : ℕ, 1 / ((n + 1 : ℕ) : ℂ) ^ s

def Dedekind : Prop :=
  ∀ (K : Type) [Field K] [NumberField K],
    ∃ F : ℂ → ℂ, Differentiable ℂ F ∧ ∀ s : ℂ, 1 < s.re → F s = dedekindZetaSeries K s / riemannZetaSeries s

end DedekindStatement
