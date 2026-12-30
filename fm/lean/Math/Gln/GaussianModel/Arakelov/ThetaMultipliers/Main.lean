import Gln.GaussianModel.Arakelov.ThetaMultipliers.Vanishing.Endomorphisms

namespace Arakelov.Theta
open GaussianVarieties
open GaussianVarieties.Heart (Bundle)

class Multipliers (R : Type) [Ring R] [Algebra Qbar R] : Prop where
  out (r) : ∃ k, ∀ n, ∃ Θ : Core.Tate R r, Θ.Generates ∧ Θ.IsHereditary k n

variable (R : Type) [Ring R] [Algebra Qbar R] [Multipliers R] (r : ℕ)

structure IsLinear {R : Type} [Ring R] [Algebra Qbar R] {r : ℕ} (K : Bundle R r) : Prop where
  tw (p) : K.tw (p + 2) = -1 - min p (r + 2)
  finite : ∀ p ≥ r + 2, IsEmpty (K.cx.V (p + 2))
  rank : 0 < ∑ p ∈ .range (r + 2), (-1) ^ p * (Fintype.card (K.cx.V (p + 2)) : ℝ)

theorem isLinear {R : Type} [Ring R] [Algebra Qbar R] {r : ℕ} (Θ : Core.Tate R r) : IsLinear Θ.bundle := ⟨fun _ => rfl, Θ.resolves.finite, Θ.rank⟩

theorem exists_ends : ∃ c, ∀ n, ∃ K : Bundle R r, IsLinear K ∧ ∀ {G A : Type} [AddCommGroup G] [Ring A] {𝒜 : Graded G A} (x : 𝒜.Axes r)
    (ρ : x.Room R), x.IsRegular → ∃ H : Ends K ρ, H.IsHereditary c n :=
  have ⟨k, h⟩ := Multipliers.out (R := R) r
  ⟨k + (r + 1) * (r + 1) + r + 3, fun n => have ⟨Θ, gen, h⟩ := h (n + (r + 1) * (r + 1) + 1); ⟨_, isLinear Θ, fun _ ρ reg => ⟨_, h.ends ρ gen reg⟩⟩⟩

end Arakelov.Theta
