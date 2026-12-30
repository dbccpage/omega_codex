import Gln.GaussianModel.FormsAsCovers.MainTheorem.Model.Free.NarrowDenominator

noncomputable section

namespace FormsAsCovers.Summit.Model

open Grand Grand.Limit Filter

variable {P : Type} [Divisors P] {d : ℕ} (X : Model P d)

def IsSystem (ε : ℝ) (D : P → ℝ) (N : Set X.F) : Prop := N.Finite ∧ X.self.IsCleared ε (ε • X.first) (D + ε • X.first) (X.self.embed '' N)

def systems (D : P → ℝ) : Filter (Set X.F) := ⨅ ε > 0, 𝓟 {N | X.IsSystem ε D N}

end FormsAsCovers.Summit.Model
