import Gln.ForMathlib.Complements

open Finset

namespace Science.Perron

noncomputable def rieszError {ι : Type*} (S : Finset ι) (r ρ : ι → ℂ) (b : ℕ → ℂ) (x : ℝ) : ℂ :=
  ∑ n ∈ Icc 1 ⌊x⌋₊, b n * (x - n) -
    ∑ j ∈ S, r j * ((x : ℂ) ^ (ρ j + 1) / (ρ j * (ρ j + 1)) - x / ρ j + 1 / (ρ j + 1))

end Science.Perron
