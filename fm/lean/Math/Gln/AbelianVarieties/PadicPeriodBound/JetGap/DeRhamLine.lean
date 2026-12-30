import Gln.AbelianVarieties.MumfordTate.TateForms.NumberFields.PlacesFrobenius.Defs

open Matrix Polynomial

noncomputable section
namespace MumfordTateTateForms.T
open MumfordTateTateForms.Q
variable {K : IntermediateField ℚ ℂ} {n : ℕ} (Δ : Cusped K n)
variable {J : Type} [Fintype J] (j : J → ℕ)
def deRhamFrameForm (w : Idx n j → ℂ) : Idx n j → ℂ := MumfordTateTateForms.tensorPowerAction j Δ.Ω⁻¹ᵀ w
def IsAlgebraicDeRhamLine (u : Idx n j → ℤ) : Prop := ∃ c : ℂ, c ≠ 0 ∧ ∀ x, IsAlgebraic ℚ (c * deRhamFrameForm Δ j (fun x => u x) x)
def Kills (F : Fil K n) (w : Idx n j → ℂ) (i : J) (b : ℕ) : Prop :=
  ∀ s : Fin (j i) → Fin n, b ≤ ∑ t, F.h (s t) → MumfordTateTateForms.tensorPowerAction j F.βᵀ (deRhamFrameForm Δ j w) ⟨i, s⟩ = 0

def Eigen : Prop := All fun {_ n} Δ _ _ => ∀ p : ∀ {v q C}, Phi Δ v q C → Prop, Crys Δ p → ∀ (J : Type) [Fintype J] (j : J → ℕ)
  (u : Idx n j → ℤ) (c : ℂ), (∀ x, IsAlgebraic ℚ (c * deRhamFrameForm Δ j (fun x => u x) x)) → ∀ e q₀, ∃ q v C, ∃ φ : Phi Δ v q C, q₀ < q ∧
    Over q v ∧ p φ ∧ ∀ σ, Frob q v σ → ∀ θ η, θ = c • deRhamFrameForm Δ j (fun x => u x) → η = MumfordTateTateForms.tensorPowerAction j (φ.φ.top e)ᵀ θ →
      ∀ x y, v (η x * σ (θ y) - η y * σ (θ x)) ≤ (q : ℝ)⁻¹ ^ e
def Graded : Prop := All fun {K n} Δ _ _ => ∀ F : Fil K n, Crys Δ F.Div → ∀ (J : Type) [Fintype J] (j : J → ℕ)
  (u : Idx n j → ℤ), IsAlgebraicDeRhamLine Δ j u → ∀ i i' b, (∃ s, u ⟨i', s⟩ ≠ 0) →
    Kills Δ j F (fun x => u x) i' b → Kills Δ j F (fun x => u x) i b
def Member : Prop := ∀ (K : IntermediateField ℚ ℂ) [NumberField K] (Δ : Cusped K 4), Δ.S = {0, 1} → (∀ a, Δ.f a = ser a) →
  ∃ F : Fil K 4, F.β = 1 ∧ (∀ a, F.h a = a) ∧ Crys Δ F.Div
def PiPow : Prop := ∀ x : ℂ, IsAlgebraic ℚ x → x ≠ 0 → ‖x‖ < 1 → ∀ r : ℚ, r ≠ 0 →
  ∃ k < 4, Transcendental ℚ ((Real.pi ^ (r : ℝ) : ℝ) * val k x)

def HeadA : Prop := Eigen ∧ Graded ∧ Member ∧ PiPow

end MumfordTateTateForms.T
