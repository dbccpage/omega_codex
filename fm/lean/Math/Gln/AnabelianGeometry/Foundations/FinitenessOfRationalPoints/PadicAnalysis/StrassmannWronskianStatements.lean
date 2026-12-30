import Mathlib
import Gln.AnabelianGeometry.Foundations.FinitenessOfRationalPoints.LimitSections.UnramifiedLimit


open Matrix

namespace PadicSections
namespace B

def StrassmannFiniteZeros : Prop := ∀ (q : ℕ) [Fact q.Prime] (a : ℕ → ℂ_[q]),
  Filter.Tendsto (fun n => ‖a n‖) Filter.atTop (nhds 0) → (∃ n, a n ≠ 0) →
  {z : ℂ_[q] | ‖z‖ ≤ 1 ∧ HasSum (fun n => a n * z ^ n) 0}.Finite

def PadicSeriesEqOfNatValues : Prop := ∀ (q : ℕ) [Fact q.Prime] (a b : ℕ → ℂ_[q]),
  Filter.Tendsto (fun n => ‖a n‖) Filter.atTop (nhds 0) →
  Filter.Tendsto (fun n => ‖b n‖) Filter.atTop (nhds 0) →
  (∀ s : ℕ, ∑' n, a n * (s : ℂ_[q]) ^ n = ∑' n, b n * (s : ℂ_[q]) ^ n) → a = b

def WronskianNeZeroOfIndependent : Prop := ∀ (K : Type) [Field K] [CharZero K] (r : ℕ)
  (f : Fin r → PowerSeries K), LinearIndependent K f →
  (Matrix.of fun (i j : Fin r) => (⇑(PowerSeries.derivative (R := K)))^[(i : ℕ)] (f j)).det ≠ 0

def PowCongrNegOnePrimePower : Prop := ∀ (p q m : ℕ), q.Prime → q ≠ 2 → 1 ≤ m → ((p : ZMod q) = -1) →
  (p : ZMod (q ^ m)) ^ (q ^ (m - 1)) = -1

def PowerSeriesPrimePowTendstoOne : Prop := ∀ (q : ℕ) [Fact q.Prime] (f : PowerSeries ℂ_[q]),
  PowerSeries.constantCoeff f = 1 → (∀ n, ‖PowerSeries.coeff n f‖ ≤ 1) →
  ∀ n, Filter.Tendsto (fun m : ℕ => PowerSeries.coeff n (f ^ (q ^ m))) Filter.atTop
    (nhds (if n = 0 then 1 else 0))

section K84
variable {p : ℕ} [Fact p.Prime] {g : ℕ} {Fg : Type} [Group Fg] [TopologicalSpace Fg]
  {Γ : Type} [Group Γ]

def IsInnerAtSecondStep (α : Γ →* MulAut Fg) (ab : Fg → (Fin g × Bool → ℤ_[p]))
    (u : Fin g × Bool → ℤ_[p]) : Prop :=
  ∃ γ : Γ, ∃ t : Fg, ab t = u ∧
    ∀ f, (t * f * t⁻¹)⁻¹ * α γ f ∈ closure (((⊤ : Subgroup Fg).lowerCentralSeries 2) : Set Fg)

def IsFirstOrderLogarithm (ρ : Γ →* Matrix (Fin g × Bool) (Fin g × Bool) ℤ_[p]) (h : Γ)
    (A : Matrix (Fin g × Bool) (Fin g × Bool) ℤ_[p]) : Prop :=
  (∃ M, ρ h = 1 + (p : ℤ_[p]) • M) ∧
    ∀ n, 1 ≤ n → ∃ M, ρ (h ^ p ^ n) = 1 + (p : ℤ_[p]) ^ n • A + (p : ℤ_[p]) ^ (2 * n) • M

end K84

def InnerModuleRankThreePencil : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (g : ℕ) (Fg : Type) [Group Fg] [TopologicalSpace Fg]
    (x : Fin g × Bool → Fg) (Γ : Type) [Group Γ] (α : Γ →* MulAut Fg)
    (ab : Fg → (Fin g × Bool → ℤ_[p])) (ρ : Γ →* Matrix (Fin g × Bool) (Fin g × Bool) ℤ_[p]),
    Continuous ab → (∀ a b, ab (a * b) = ab a + ab b) → (∀ i, ab (x i) = Pi.single i 1) →
    (∀ γ f, ab (α γ f) = ρ γ *ᵥ ab f) →
  ∀ Wl : Submodule ℤ_[p] (Fin g × Bool → ℤ_[p]), (∀ u ∈ Wl, IsInnerAtSecondStep α ab u) →
    (∃ u : Fin 3 → (Fin g × Bool → ℤ_[p]), (∀ k, u k ∈ Wl) ∧ LinearIndependent ℤ_[p] u) →
  ∀ (h : Fin 2 → Γ) (A : Fin 2 → Matrix (Fin g × Bool) (Fin g × Bool) ℤ_[p]),
    (∀ k, IsFirstOrderLogarithm ρ (h k) (A k)) →
    (∃ c : ℤ_[p], c ≠ 0 ∧ ∀ u ∈ Wl, A 0 *ᵥ u = c • u) →
    (∃ u ∈ Wl, LinearIndependent ℤ_[p] ![A 0 *ᵥ u, A 1 *ᵥ u]) →
    PureGroupHypothesis p g Fg x Γ α

end B
end PadicSections
