import Gln.GaussianModel.FormsAsCovers.MainTheorem.ExactTests.Height.Flags.HeightRing

noncomputable section
namespace FormsAsCovers.Summit.Height
open Filter
open FormsAsCovers.Near.Copy (whole)
open Grand.Limit (Divisors)
open scoped Matrix
variable {P I : Type} [Divisors P] {k : ℕ} {S : Scope P I} {c : ℝ} {G : P → ℝ} {g : P → Matrix (Fin k) (Fin k) ℂ} {Θ : Tests.Poly P}

structure Flags.Frozen (F : Flags c S.z S.W {q | 0 < G q} g Θ) (N : Fin k → Fin k → I → P → ℂ) (y : P → ℝ) : Prop where
  shows : ∃ η, F.Shows N η ∧ S.Small fun i => η i - y
  tiny (a b) : S.Tiny fun i q => N a b i q - ray ((g q)⁻¹ *ᵥ F.p q) a b
  div : y ∈ (whole P).Div
  le (j) : F.X j ≤ y
  close : ∃ C, Near.Within S.z S.W {q | 0 < G q} C (y - F.η)
  near (j) : ∀ ε > 0, ∀ᶠ L : ℕ in atTop, ∀ q, 0 < G q → 0 < S.z q → L * S.z q < S.W q → letI r := ‖((g q)⁻¹ *ᵥ F.p q) j‖ ^ 2 / sqLen ((g q)⁻¹ *ᵥ F.p q)
    |Real.exp ((F.X j q - y q) / S.z q) - r| ≤ ε * r + Real.exp (-(S.W q / S.z q) / 2)

end FormsAsCovers.Summit.Height
