import Mathlib

noncomputable section

namespace PadicSections
namespace G
namespace BrumerPadicLogarithms

open NumberField Filter

def ForCompleteUltrametricFields (X : ∀ (p : ℕ) (Ω : Type) [NontriviallyNormedField Ω], Prop) : Prop := ∀ (p : ℕ) (Ω : Type) [NontriviallyNormedField Ω] [CompleteSpace Ω] [IsUltrametricDist Ω] [CharZero Ω], p.Prime → ‖(p : Ω)‖ = (p : ℝ)⁻¹ → X p Ω
def IsPadicLogLimit (p : ℕ) {Ω : Type} [NontriviallyNormedField Ω] (u x : Ω) : Prop := Tendsto (fun k : ℕ => (u ^ p ^ k - 1) / (p : Ω) ^ k) atTop (nhds x)
def BrS : Prop := ForCompleteUltrametricFields fun p Ω _ => ∀ (L : Type) [Field L] [NumberField L] (σ : L →+* Ω) (n : ℕ) (u : Fin n → Lˣ) (β : Fin n → L) (x : Fin n → Ω), (∀ i, IsPadicLogLimit p (σ (u i)) (x i)) →
  (∀ e : Fin n → ℤ, ∏ i, u i ^ e i = 1 → e = 0) → ∑ i, σ (β i) * x i = 0 → β = 0

end BrumerPadicLogarithms
end G
end PadicSections
