import Gln.GaussianModel.Arakelov.Statement.Heights
import Mathlib.Analysis.Analytic.Order

namespace Arakelov.Statement
open MvPolynomial GaussianVarieties GaussianVarieties.Statement

def Eigenvalues (X : Factor) (N : ℕ) (α : ℕ → ℕ → Multiset ℂ) : Prop := ∀ p ≥ N, p.Prime → (∀ j, ∀ a ∈ α j p, ‖a‖ ^ 2 = p ^ j) ∧
  ∀ (K : Type) [Field K] [Finite K] (m : ℕ), Nat.card K = p ^ m →
    ((X.points K).ncard : ℂ) = ∑ j ∈ .range (2 * X.d + 1), (-1) ^ j * ((α j p).map (· ^ m)).sum

def Continues (α : ℕ → Multiset ℂ) (N j : ℕ) (F : ℂ → ℂ) : Prop := DifferentiableOn ℂ F {s | (j : ℝ) / 2 < s.re} ∧ F (j / 2 + 1) ≠ 0 ∧
  ∃ m : ℕ, ∀ s : ℂ, (j : ℝ) / 2 + 1 < s.re →
    HasProd (fun p : {p : ℕ // p.Prime ∧ N ≤ p} => ((α p).map fun a => (1 - a * (p.1 : ℂ) ^ (-s))⁻¹).prod) (F s / (s - (j / 2 + 1)) ^ m)

def IsFibration {X Y : Factor} (π : Morphism Y X) : Prop := Function.Surjective π ∧
  ∃ (T : Factor) (g g' : Morphism T Y), T.d + X.d = 2 * Y.d ∧ ∀ y y', π y = π y' ↔ ∃ t, g t = y ∧ g' t = y'

def Agree {Y Y' : Factor} (𝒴 : Model Y) (𝒴' : Model Y') (ρ : Y.points Qbar → Y'.points Qbar → Prop) (Q : MvPolynomial 𝒴.ι ℝ) (P : MvPolynomial 𝒴'.ι ℝ) : Prop :=
  Relation ℚ (Sum.map Sigma.fst Sigma.fst)
    {Sum.elim (fun s : 𝒴.Var => (𝒴.map s.1 y).1.rep s.2) fun s : 𝒴'.Var => (𝒴'.map s.1 y').1.rep s.2 | (y) (y') (_ : ρ y y')} (rename .inl Q - rename .inr P)

def ClassicalCyclesInFibrations : Prop := ∀ (Y Y' : Factor) (𝒴 : Model Y) (𝒴' : Model Y') (g : Morphism Y' Y) (i), IsFibration (𝒴.map i) → Function.Surjective g →
  let Flat r P := 𝒴'.IsNull r P ∧ 𝒴'.IsFlat P ∧ ∃ Q, Agree 𝒴 𝒴' (· = g ·) Q P ∧ Agree 𝒴 𝒴 (𝒴.map i · = 𝒴.map i ·) Q Q
  ∃ deg N α, ∃ F : ℕ → ℂ → ℂ, 𝒴'.IsDegree deg ∧ Eigenvalues (𝒴.target i) N α ∧ (∀ j, Continues (α j) N j (F j)) ∧
    (∀ r r' n (P P' : Fin n → _), 0 < r → r + r' = Y'.d + 1 → (∀ a, Flat r (P a) ∧ 𝒴'.IsNull r' (P' a)) →
      Matrix.rank (.of fun a b => deg (P a * P' b)) ≤ analyticOrderNatAt (F (2 * r - 1)) r) ∧
    ∀ r l P ω, 2 * r + l = (𝒴.target i).d + 1 → Flat r P → Agree 𝒴 𝒴' (· = g ·) (X i) ω → Relation ℚ Sigma.fst (𝒴'.points Qbar) (ω ^ (l + 1) * P) →
      0 ≤ (-1) ^ r * deg (P * ω ^ l * P * (∑ j, X j) ^ (Y'.d - (𝒴.target i).d))

end Arakelov.Statement
