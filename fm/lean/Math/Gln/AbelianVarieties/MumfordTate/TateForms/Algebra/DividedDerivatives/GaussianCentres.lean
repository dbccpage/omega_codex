import Gln.AbelianVarieties.MumfordTate.TateForms.Algebra.DividedDerivatives.Defs

noncomputable section
namespace MumfordTateTateForms.AS

abbrev Aux (m B : ℕ) := Fin 4 ⊕ Option (Option (Fin m)) × Fin (B + 2)
abbrev CentreVariables (m B : ℕ) := Option (Fin m) ⊕ Aux m B
def cen {A : Type} [CommRing A] {m : ℕ} (B κ l L : ℕ) (y i b d : A) (v : Fin m → A) : Aux m B → A
  | .inl k => ![y, i, b, d] k
  | .inr (t, s) => (l * b * d * y * t.elim 1 fun t => t.elim b v ^ L) ^ κ ^ (s : ℕ)
def AtCen {A : Type} [CommRing A] {m B : ℕ} (κ l L : ℕ) (ι : GaussianInt →+* A) (𝔪 : Ideal A) (b d : A) (x : CentreVariables m B → A) : Prop :=
  ∀ k, x (.inr k) - cen B κ l L (x (.inr (.inl 0))) (ι ⟨0, 1⟩) b d (fun ν => x (.inl (some ν))) k ∈ 𝔪
def cv (Ψ : Polynomial GaussianInt) (M : ℕ) (y : ℂ) : ℂ := Ψ.eval₂ GaussianInt.toComplex y / M

end MumfordTateTateForms.AS
