import Gln.GaussianModel.FormsAsCovers.MainTheorem.ExactTests.Purity.ThetaUnit

namespace FormsAsCovers.Summit.Exact.Theta
open Grand NumberField
variable {n : ℕ} [HasField n] {P Q : Type} {pr : P → Graph.Pair n} {υ Z : P → ℝ}

variable (pr υ Z) in
structure IsTied : Prop where
  le [IsPrincipalIdealRing (𝓞 (Fld n))] [Graph.IsGauss (Fld n)] : ∃ C, ∀ p, Z p ≤ C * ((pr p).chain.z + max (-theta (pr p)) 0 + max (-υ p) 0)

theorem IsTied.comp (h : IsTied pr υ Z) (ρ : Q → P) : IsTied (pr ∘ ρ) (υ ∘ ρ) (Z ∘ ρ) := ⟨h.le.imp fun _ k _ => k _⟩

theorem IsTied.of [IsPrincipalIdealRing (𝓞 (Fld n))] [Graph.IsGauss (Fld n)] (C) (h : ∀ p, Z p ≤ C * ((pr p).chain.z + max (-theta (pr p)) 0 + max (-υ p) 0)) : IsTied pr υ Z := ⟨⟨C, h⟩⟩

end FormsAsCovers.Summit.Exact.Theta
