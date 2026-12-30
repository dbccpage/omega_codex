import Gln.GaussianModel.FormsAsCovers.MainTheorem.ExactTests.Defs
import Gln.GaussianModel.FormsAsCovers.FormsAtInfinity.CuspFormClass.Main

noncomputable section
namespace FormsAsCovers.Summit.Exact
open FormsAsCovers.Tests Filter
open Grand.Limit (Divisors IsConvex)
open FormsAsCovers.Near.Copy (whole)
open MvPolynomial (X rename)
variable {P : Type}

def NormNear (T : Sheaves P) (Q C : P → ℝ) (θ : Tests.Poly P) (a : ℝ) : Prop :=
  ∀ ⦃c c' χ⦄, T.IsTest (fun _ => True) c' χ → T.IsTest (T.LiesOn Q) c χ → T.IsTest (T.LiesOn C) (a * c) (T.op θ χ)

def NormLocal (T : Sheaves P) (C : P → ℝ) (θ : Tests.Poly P) (a b : ℝ) : Prop :=
  ∀ ⦃c c' χ M⦄, T.IsTest (fun _ => True) c' χ → T.IsTest (T.LiesOn C) c χ → T.LiesOn C M → |T.op θ χ M| ≤ (a * c + b * c') * T.mass M

def wall (z V : P → ℝ) (l : ℕ) (x : P × ℝ) : ℝ := min (min x.2 (V x.1 - x.2)) (V x.1 - l * z x.1)

def inside (z V : P → ℝ) (l : ℕ) (x : P × ℝ) : ℝ := min (min (x.2 - z x.1) (V x.1 - z x.1 - x.2)) (V x.1 - l * z x.1)

variable [Divisors P]

def Class.IsSmallOnWall (ζ : Class P) (z V : P → ℝ) (H Z : P × ℝ → ℝ) (κ : TheoryConstantsCost) (m : ℕ) (B : ℝ) : Prop :=
  ∀ l : ℕ, 1 ≤ l → ∀ R ≥ (1 : ℝ), ∃ θ ∈ Set.Ioc (0 : ℝ) 1, ∃ A N₀ : ℝ, ∀ (Y : Type) [Divisors Y] (σ : Y → P × ℝ), Pulls σ → ∀ᶠ T in (whole Y).rich,
    Fit κ T → R • T.H - H ∘ σ ∈ T.Nef → ∀ N ≥ N₀, T.H - N • Z ∘ σ ∈ T.Nef → letI D := point (V ∘ Prod.fst) Prod.snd ∘ σ
    ∀ᶠ j in atTop, ∀ χ, T.IsTest (fun _ => True) 1 χ → ∀ M, T.LiesOn (wall z V l ∘ σ) M →
      N * |T.op ((ζ.pull (σ · |>.1)).poly D j) χ M| ≤ B * R ^ (m + 1) * Real.exp (-l / 4) * T.mass M + A * T.mass (T.cone (θ • D) M)

def IsSlim (Q : P → ℝ) (Ω : Set (P × ℝ)) (θ : ℕ → Tests.Poly (P × ℝ)) (H Z : P × ℝ → ℝ) (κ : TheoryConstantsCost) (d : ℕ) (a b : ℝ) : Prop :=
  ∀ (Y : Type) [Divisors Y] (σ : Y → P × ℝ), Pulls σ → ∀ C : Y → ℝ, IsConvex (-C) → (∀ y, 0 < C y → C y ≤ Q (σ y).1 ∧ σ y ∈ Ω) → ∀ᶠ T in (whole Y).rich,
    Fit κ T → ∀ R ≥ (1 : ℝ), R • T.H - H ∘ σ ∈ T.Nef → ∀ N ≥ (1 : ℝ), T.H - N • Z ∘ σ ∈ T.Nef →
      ∀ ε > 0, ∀ᶠ j in atTop, NormNear T C C (rename (· ∘ σ) (θ j)) (R ^ d * (a / N + b) + ε)

def IsSteady {n} [Grand.HasField n] (pr : P → Graph.Pair n) (Q : P → ℝ) (Ω : Set (P × ℝ)) (θ : ℕ → Tests.Poly (P × ℝ)) (H : P × ℝ → ℝ) (κ : TheoryConstantsCost) (d : ℕ) : Prop :=
  ∀ ε > 0, ∀ᶠ g in nhds 1, g ∈ Grand.linearGL n → ∀ (Y : Type) [Divisors Y] (ρ σ : Y → P × ℝ), Pulls ρ → Pulls σ →
    (∀ y, (pr (σ y).1).chain = g • (pr (ρ y).1).chain ∧ (pr (σ y).1).det = (pr (ρ y).1).det ∧ (σ y).2 = (ρ y).2 ∧ Q (σ y).1 = Q (ρ y).1) →
    ∀ C : Y → ℝ, IsConvex (-C) → (∀ y, 0 < C y → C y ≤ Q (ρ y).1 ∧ ρ y ∈ Ω ∧ σ y ∈ Ω) → ∀ᶠ T in (whole Y).rich,
      Fit κ T → ∀ R ≥ (1 : ℝ), R • T.H - H ∘ ρ ∈ T.Nef → R • T.H - H ∘ σ ∈ T.Nef →
        ∀ᶠ j in atTop, NormNear T (fun y => Q (ρ y).1) C (rename (· ∘ ρ) (θ j) - rename (· ∘ σ) (θ j)) (ε * R ^ d)

def IsLow (z V Q : P → ℝ) : Prop := Q ∈ (whole P).Div ∧ ∀ p, 0 < Q p → Q p ≤ z p ∧ 0 < V p

namespace Class
variable (ζ : Class P) {n : ℕ} [Grand.HasField n] (pr : P → Graph.Pair n) (z V : P → ℝ) (t : ℕ → Term P) (graph : P → ℂ) (H Z : P × ℝ → ℝ) (κ : TheoryConstantsCost) (m : ℕ)

def line : ℕ → Tests.Poly (P × ℝ) := (ζ.pull Prod.fst).poly (point (V ∘ Prod.fst) Prod.snd)

structure IsDeep : Prop where
  walled : ∃ B, ζ.IsSmallOnWall z V H Z κ m B
  flat : ∃ B, ∀ Q, IsLow z V Q → ∀ l, IsSlim Q {x | 0 < inside z V l x} (ζ.line V) H Z κ (m + 1) (B * Real.exp (-l / 4)) 0
  tail : ∀ ε > 0, ∀ᶠ I in atTop, ∃ l : ℕ, ∀ Q, IsLow z V Q → IsSlim Q {x | l * z x.1 < V x.1}
    (ζ.line V · - ∑ i ∈ Finset.range I, ((t i).pull Prod.fst).poly (point (V ∘ Prod.fst) Prod.snd)) H Z κ (m + 1) 0 ε

structure IsLean : Prop where
  fat : ∃ B, ∀ R ≥ (1 : ℝ), ∀ ε > 0, ∃ s > 0, ∃ l : ℕ, ∀ (Y : Type) [Divisors Y] (σ : Y → P × ℝ), Pulls σ → ∀ C : Y → ℝ, IsConvex (-C) →
    (∀ y, 0 < C y → (σ y).2 < V (σ y).1 ∧ C y ≤ V (σ y).1 - l * z (σ y).1) → ∀ᶠ T in (whole Y).rich, Fit κ T → R • T.H - (H + Z) ∘ σ ∈ T.Nef → T.Dom s (fun y => z (σ y).1) →
      ∀ R₀ ≥ (1 : ℝ), R₀ • T.H - (fun y => H ((σ y).1, 0)) ∈ T.Nef → ∀ t > 0, T.Dom t (Near.Line.pt ∘ σ) →
        ∀ᶠ j in atTop, NormLocal T C (rename (· ∘ σ) (ζ.line V j)) (B * R₀ ^ m * t) ε
  thin : ∀ δ ∈ Set.Ioc (0 : ℝ) 1, ∀ R ≥ (1 : ℝ), ∀ ε > 0, ∀ (Y : Type) [Divisors Y] (σ : Y → P × ℝ), Pulls σ → ∀ᶠ T in (whole Y).rich, Fit κ T →
    R • T.H - (H + Z) ∘ σ ∈ T.Nef → R • T.H - (H + Z) ∘ thin δ ∘ σ ∈ T.Nef → ∀ᶠ j in atTop,
      Near.NormOn T (fun M => T.LiesOn ((δ • V ∘ Prod.fst - Near.Line.pt) ∘ σ) M ∧ T.LiesOn (fun y => z (σ y).1) M)
        (rename (· ∘ σ) (ζ.line V j) - δ • rename (· ∘ thin δ ∘ σ) (ζ.line V j)) ε
  long : ∃ B, ∀ R ≥ (1 : ℝ), ∀ ε > 0, ∃ k > (0 : ℕ), ∃ (l : ℕ) (b : ℝ), ∀ (Y : Type) [Divisors Y] (σ : Y → P × ℝ), Pulls σ → ∀ C : Y → ℝ, IsConvex (-C) →
    (∀ y, 0 < C y → C y ≤ V (σ y).1 - k * (σ y).2 ∧ C y ≤ V (σ y).1 - l * z (σ y).1) → ∀ᶠ T in (whole Y).rich, Fit κ T → R • T.H - (H + Z) ∘ σ ∈ T.Nef →
      R • T.H - Z ∘ Exact.thin (k : ℝ)⁻¹ ∘ σ ∈ T.Nef → ∀ N ≥ (1 : ℝ), T.H - N • Z ∘ σ ∈ T.Nef → ∀ t > 0, T.Dom t (Near.Line.pt ∘ σ) → ∀ᶠ j in atTop, ∃ μ,
        NormLocal T C (rename (· ∘ σ) (ζ.line V j) - μ) (B * R ^ (m + 1) * t) (ε / N) ∧ Near.NormOn T (fun _ => True) μ (b / N) ∧
        ∀ᶠ θ in nhdsWithin 0 (.Ioi 0), ∀ χ M, T.IsTest (fun _ => True) 1 χ → |T.op μ χ M| ≤ b / N * Near.slope T θ M (Near.Line.pt ∘ σ)
  cauchy : ∃ A, ∀ ε > 0, ∃ π : Tests.Poly (P × ℝ), ∀ (Y : Type) [Divisors Y] (σ : Y → P × ℝ), Pulls σ → ∀ᶠ T in (whole Y).rich, Fit κ T → ∀ R ≥ (1 : ℝ),
    R • T.H - (H + Z) ∘ σ ∈ T.Nef → Near.NormOn T (fun _ => True) (rename (· ∘ σ) π) (A * R ^ (m + 1)) ∧
      ∀ᶠ j in atTop, Near.NormOn T (fun M => T.mass (T.cone (fun y => z (σ y).1) M) = 0) (rename (· ∘ σ) (ζ.line V j - π)) (ε * R ^ (m + 1))

def HasGraphs : Prop := ∃ B > 0, ∀ β : ℂ, ‖β‖ ∈ Set.Icc 4⁻¹ 4 → ∃ ξ, ∀ Q, IsLow z V Q → ∀ w ≥ 0, ∀ l : ℕ, B * (w + Real.exp (-l / 4)) ≤ 1 →
  letI Ω := {x : P × ℝ | ‖graph x.1 - β‖ ≤ w ∧ l * z x.1 < V x.1}
  IsSlim Q Ω ξ H Z κ (m + 1) (B * (w + Real.exp (-l / 4))) 0 ∧ IsSlim Q (Ω ∩ {x | z x.1 < x.2 ∧ x.2 < 3 * z x.1}) (ζ.line V + ξ) H Z κ (m + 1) 0 0 ∧
    IsSlim Q (Ω ∩ {x | x.2 < 3 * z x.1}) (ζ.line V + ξ) (H + Z) Near.Line.pt κ (m + 1) B 0 ∧
    IsSteady pr Q (Ω ∩ {x | x.2 < 3 * z x.1}) (ζ.line V + ξ) (H + Z) κ (m + 1) ∧
    ∀ ε > 0, ∀ᶠ i in atTop, IsSlim Q (Ω ∩ {x | x.2 < 3 * z x.1}) ((ζ.line V + ξ) · - (ζ.line V + ξ) i) (H + Z) 0 κ (m + 1) 0 ε

end Class
end FormsAsCovers.Summit.Exact
