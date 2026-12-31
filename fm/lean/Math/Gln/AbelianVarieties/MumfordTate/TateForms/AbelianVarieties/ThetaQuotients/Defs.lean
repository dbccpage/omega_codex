import Gln.AbelianVarieties.MumfordTate.TateForms.AbelianVarieties.ThetaQuotients.Statement

open Complex Matrix
noncomputable section
namespace MumfordTateTateForms.LG
open Raw
variable {K₀ : IntermediateField ℚ ℂ} {n g l : ℕ} {Φ : Raw K₀ n g} {K : IntermediateField ℚ ℂ}

variable (Φ)
def nu (s : Φ.ι ⊕ Fin g) (x : Fl g) (τ : Fin n → ℂ) : ℂ := Sum.elim (fun i => Φ.Ψ i x τ 0) (fun k => pd k (Φ.Ψ Φ.o x τ) 0) s
def thetaQuotientCoordinate (s : Φ.ι ⊕ Fin g) (x : Fl g) (τ : Fin n → ℂ) : ℂ := nu Φ s x τ / Φ.Ψ Φ.o x τ 0
def ad (ε : ℤˣ) (s : Φ.ι ⊕ Fin g) (x x' : Fl g) (τ : Fin n → ℂ) : ℂ :=
  nu Φ s (x + ε • x') τ * Φ.Ψ Φ.o (x - ε • x') τ 0 / (Φ.Ψ Φ.o x τ 0 ^ 2 * Φ.Ψ Φ.o x' τ 0 ^ 2)
def Chr {σ Λ : Type} [AddCommGroup Λ] (χ : σ → Λ → ℂ) : Prop := ∀ s a b, χ s (a + b) = χ s a * χ s b ∧ χ s a ^ 8 = 1
def Inv {σ Λ : Type} [Fintype σ] (χ : σ → Λ → ℂ) := {μ : σ → Fin 9 // ∀ a, ∏ s, χ s a ^ (μ s : ℕ) = 1}
def mon {σ Λ : Type} [Fintype σ] {χ : σ → Λ → ℂ} (c : Inv χ → ℤ) (v : σ → ℂ) (μ : Inv χ) : ℂ := ∏ s, v s ^ (μ.1 s : ℕ) + c μ

end MumfordTateTateForms.LG
