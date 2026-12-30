import Gln.AbelianVarieties.MumfordTate.TateForms.Algebra.DividedDerivatives.GaussianCentres

open MvPolynomial Filter Metric Complex Topology Asymptotics
noncomputable section
namespace MumfordTateTateForms.AS
local notation "ℤi" => GaussianInt
local notation "ιc" => GaussianInt.toComplex

def OneChartPerPath : Prop := ∀ (K : Set ℂ) (r : ℝ) (z₁ z₀ : {z : ℂ // z ∉ K ∧ z ≠ 0}) (γ : Path z₁ z₀), IsClosed K → Disjoint (ball 0 r) K → ‖z₁.1‖ < r →
  ∃ (Ψ : Polynomial ℤi) (a : ℕ) (R t₀ : ℝ) (y₀ : ℂ), Ψ.coeff 0 = 0 ∧ 1 < R ∧ y₀ ≠ 0 ∧ ‖y₀‖ < 1 ∧ 0 < t₀ ∧ t₀ < 1 ∧
    (∀ y ∈ ball (0 : ℂ) R, cv Ψ.derivative (2 ^ a) y ≠ 0 ∧ cv Ψ (2 ^ a) y ∉ K ∧ (cv Ψ (2 ^ a) y = 0 → y = 0)) ∧
    (∀ y ∈ closedBall (0 : ℂ) t₀, ‖cv Ψ (2 ^ a) y‖ < r) ∧
    ∃ (z₂ : _) (δ : Path z₁ z₂) (η : Path z₂ z₀), (∀ t, ‖(δ t).1‖ < r) ∧
      (∀ t, (η t).1 = cv Ψ (2 ^ a) ((t₀ + (1 - t₀) * t : ℝ) * y₀)) ∧ (δ.trans η).Homotopic γ

structure Ser (m : ℕ) (ρ : Type) where
  (c M : ℕ) (M_ne : M ≠ 0) (Ψ : Polynomial ℤi) (D : MvPolynomial (Fin m) ℤi) (f : ρ → ℕ → MvPolynomial (Fin m) ℤi)
  (R δ θ : ℝ) (G : ρ → ℂ × (Fin m → ℂ) → ℂ)
  Ψ_zero : Ψ.coeff 0 = 0
  imm : ∀ y ∈ ball (0 : ℂ) R, cv Ψ.derivative M y ≠ 0
  f_deg : ∀ p j, (f p j).totalDegree ≤ c * (j + 1)
  δ_pos : 0 < δ
  θ_lt : θ < R
  D_bd : ∀ v ∈ ball (0 : Fin m → ℂ) 2, δ ≤ ‖eval₂ ιc v D‖ ∧ ‖eval₂ ιc v D‖ ≤ θ * δ
  G_an : ∀ p, AnalyticOnNhd ℂ (G p) (ball 0 R ×ˢ ball 0 2)
  G_eq : ∀ p, ∀ v ∈ ball (0 : Fin m → ℂ) 2, ∀ᶠ y in 𝓝 (0 : ℂ),
    HasSum (fun j => eval₂ ιc v (f p j) / eval₂ ιc v D ^ (j + 1) * cv Ψ M y ^ j) (G p (y, v))

namespace Ser
variable {m : ℕ} {ρ : Type} (S : Ser m ρ)
def Jet (w : ℕ) (p : ρ) (y : ℂ) (v : Fin m → ℂ) (J : MvPolynomial (Option (Fin m)) ℂ) : Prop :=
  (fun t : ℂ × (Fin m → ℂ) => S.G p ((y, v) + t) - eval (fun i => i.elim (cv S.Ψ S.M (y + t.1) - cv S.Ψ S.M y) t.2) J) =O[𝓝 0] fun t => ‖t‖ ^ w
def pt (B κ β l L : ℕ) (y : ℂ) (v : Fin m → ℂ) : CentreVariables m B → ℂ :=
  Sum.elim (fun i => i.elim (cv S.Ψ S.M y) v) (cen B κ l L y I (β : ℂ)⁻¹ (eval₂ ιc v S.D)⁻¹ v)
def Alg (w B κ β l L : ℕ) (p : ρ) (F : MvPolynomial (CentreVariables m B) ℤ) : Prop :=
  ∀ (A : Type) [CommRing A] (ι : ℤi →+* A) (𝔪 : Ideal A) (b d : A) (x : CentreVariables m B → A) (n : ℕ), β * b - 1 ∈ 𝔪 ^ w →
    eval₂ ι (fun ν => x (.inl (some ν))) S.D * d - 1 ∈ 𝔪 ^ w → AtCen κ l L ι 𝔪 b d x →
    S.M * x (.inl none) - S.Ψ.eval₂ ι (x (.inr (.inl 0))) ∈ 𝔪 → x (.inr (.inl 0)) ^ κ ^ (B + 2) ∈ 𝔪 ^ w → κ ^ (B + 2) + w ≤ n →
    aeval x F - ∑ j ∈ Finset.range n, eval₂ ι (fun ν => x (.inl (some ν))) (S.f p j) * d ^ (j + 1) * x (.inl none) ^ j ∈ 𝔪 ^ w
end Ser

def SeriesStatement : Prop := ∀ (w m : ℕ) (ρ : Type) [Fintype ρ] (S : Ser m ρ) (β₀ : ℕ) (ϱ : ℝ), β₀ ≠ 0 → ϱ < S.R → ∃ (β l L : ℕ) (c : ℝ), β ≠ 0 ∧ β₀ ∣ β ∧ 0 < c ∧
  (∀ B κ y v k, ‖y‖ ≤ 1 → ‖v‖ ≤ 1 → ‖S.pt B κ β l L y v (.inr (.inr k))‖ ≤ 1) ∧
  ∀ B, ∀ᶠ κ : ℕ in atTop, ∀ p, ∃ F : MvPolynomial (CentreVariables m B) ℤ, HasSmallDegreeAndCoefficients (κ ^ 3) F ∧ S.Alg w B κ β l L p F ∧
    ∀ y v J (α : CentreVariables m B →₀ ℕ), ‖y‖ ≤ ϱ → ‖v‖ ≤ 1 → S.Jet w p y v J → α.degree < w →
      ‖aeval (S.pt B κ β l L y v) (hd α F) - (rename Sum.inl J).coeff α‖ ≤ Real.exp (-c * κ ^ (B + 2))
def JetProperty : Prop := ∀ (w m : ℕ) (ρ : Type) (S : Ser m ρ) p y v, ‖y‖ < S.R → ‖v‖ < 2 → ∃ J, S.Jet w p y v J

end MumfordTateTateForms.AS
