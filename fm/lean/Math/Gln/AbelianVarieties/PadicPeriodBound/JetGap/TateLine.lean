import Gln.AbelianVarieties.PadicPeriodBound.JetGap.DeRhamLine

open Matrix Polynomial

noncomputable section
namespace MumfordTateTateForms.T
open MumfordTateTateForms.Q
variable {K : IntermediateField ℚ ℂ} {n : ℕ} (Δ : Cusped K n)
variable {J : Type} [Fintype J] (j : J → ℕ)
def TateLine (l : ℕ) (u : Idx n j → ℤ) : Prop :=
  ∃ c, Δ.Within j l {γ | Δ.r (l ^ c) γ = 1} u (Submodule.span ℚ {fun x => (u x : ℚ)})

def Gap : Prop := All fun {K n} Δ l _ => ∃ A : ℝ, ∀ (J : Type) [Fintype J] (j : J → ℕ) (u : Idx n j → ℤ),
  Δ.Within j l Set.univ u (Submodule.span ℚ {fun x => (u x : ℚ)}) → ∀ R : ℝ, ∃ (I : ℕ) (ρ₀ : ℝ), ∀ ρ ≥ ρ₀, ∃ i < I,
    ∀ a : Idx n j → ℂ, (∀ x, a x ∈ K ∧ IsIntegral ℤ (a x) ∧ ∀ τ : ℂ ≃+* ℂ, ‖τ (a x)‖ ≤ Real.exp (2 ^ i * ρ)) →
      ‖deRhamFrameForm Δ j (fun x => u x) ⬝ᵥ a‖ ≤ Real.exp (-A * (2 ^ i * ρ)) → ‖deRhamFrameForm Δ j (fun x => u x) ⬝ᵥ a‖ ≤ Real.exp (-R * (2 ^ i * ρ))
def Line : Prop := All fun {_ n} Δ l _ => Crys Δ (fun _ => True) → ∀ (J : Type) [Fintype J] (j : J → ℕ)
  (u : Idx n j → ℤ), TateLine Δ j l u ↔ IsAlgebraicDeRhamLine Δ j u
def Level : Prop := All fun {K n} Δ l _ => ∀ F : Fil K n, Crys Δ F.Div → ∀ (J : Type) [Fintype J] (j : J → ℕ)
  (u : Idx n j → ℤ), TateLine Δ j l u → ∀ i i' b, (∃ s, u ⟨i', s⟩ ≠ 0) →
    Kills Δ j F (fun x => u x) i' b → Kills Δ j F (fun x => u x) i b

def TateLineStatement : Prop := Gap ∧ Line ∧ Level

end MumfordTateTateForms.T
