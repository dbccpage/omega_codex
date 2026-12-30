import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SecondMomentCircles.Defs

namespace AbsoluteGrothendieck.SecondMomentDistributions
open Polynomial
noncomputable section
variable (p : ℕ) [Fact p.Prime]

def U1_Cut : Prop :=
  ∀ u ∈ U2 p, ∀ t : ℕ, ‖u ^ t - 1‖ = ‖(t : ℤ_[p])‖ * ‖u - 1‖

def U2_Cut : Prop :=
  ∃ lg : ℤ_[p] → ℤ_[p], (∀ u ∈ U2 p, ∀ v ∈ U2 p, lg (u * v) = lg u + lg v) ∧
    (∀ u ∈ U2 p, ‖lg u‖ = (p : ℝ) ^ 2 * ‖u - 1‖) ∧
    ∀ u ∈ U2 p, ∀ v ∈ U2 p, ‖lg u - lg v‖ = (p : ℝ) ^ 2 * ‖u - v‖

def PrincipalUnitUniqueExponent : Prop :=
  ∀ (b : ℤ_[p]) (N m : ℕ), ‖b - 1‖ = InvPrimePow₂ p N → 2 ≤ N → N ≤ m →
    ∀ c : ℤ_[p], ‖c - 1‖ ≤ InvPrimePow₂ p N → ∃! s : ℕ, s < p ^ (m - N) ∧ ‖b ^ s - c‖ ≤ InvPrimePow₂ p m

def SeparationProperty : Prop :=
  ∀ (b u₁ u₂ : ℤ_[p]) (N κ m s t : ℕ), b ∈ U2 p → u₁ ∈ U2 p → u₂ ∈ U2 p →
    ‖b - 1‖ = InvPrimePow₂ p N → ‖u₁ - u₂‖ = InvPrimePow₂ p κ →
    ‖b ^ s * u₁ ^ t - 1‖ ≤ InvPrimePow₂ p m → ‖b ^ s * u₂ ^ t - 1‖ ≤ InvPrimePow₂ p m →
    p ^ (m - κ) ∣ t ∧ p ^ (m - κ - N) ∣ s

def AuxiliaryLinearStatement : Prop :=
  ∀ (ι : Type) (Φ : Module.End ℤ_[p] (Lat p ι)) (S : Finset ℤ_[p]),
    (∀ v ∈ S, v ∈ U2 p) → aeval Φ (∏ v ∈ S, (X - C v)) = 0 →
    ∃ e : ℕ, ∀ (n : ℕ) (x : Lat p ι) (i : ι), ‖(Φ ^ p ^ (e + n)) x i - x i‖ ≤ InvPrimePow₂ p (n + 1)

end
end AbsoluteGrothendieck.SecondMomentDistributions
