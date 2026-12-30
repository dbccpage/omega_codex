import Gln.GaussianModel.FormsAsCovers.MainTheorem.Robustness.SideComparison.ThetaUnits.Defs
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Robustness.Assembly.TotalSpace.ExactSections
import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.Wild.Square.InductiveStep.GeometricData

set_option backward.isDefEq.respectTransparency false

noncomputable section

namespace FormsAsCovers.Summit.Robustness.Whole.SquareSetting.Data

open GaussianFoundations GaussianFoundations.Galois GaussianFoundations.Laurent Grand Grand.Limit Filter Topology Set Join
open Diagonal (Native)
open Diagonal.Seeds (twice)
open scoped ENNReal NNReal Grand.Volume

variable {P I : Type} [Divisors P] {d n : ℕ} {X : Summit.Model P d} {L : Lin} [World L] [Arith L] [HasField n] [NeZero n] [NeZero (2 * frank n - 2)] {c : Polytopes.Ready L n}
  (D : Data X c)

local notation "𝔤" => Grand.ParametrisedFamilies.gauge _

def shared (E : P → ℝ) : Set X.self.Fn := X.self.secs E ∩ termsIn D.covered

abbrev others (A : D.P₀ → ℝ) : P → ℝ := ∑ i ∈ {D.o}ᶜ, A ∘ D.projectionDatum i

def pole (φ : Grand.Test (Fin n) ℝ) (p : P) : ℝ := (D.χ (D.pr p)).G (c.Θ.γ 0 - φ)

abbrev tilt (κ : ℚ) (k : ℕ) (g : c.𝔾) : P → ℝ := (κ : ℝ) • D.pole (c.γ k) - D.pole (g.1 • (c.γ 0).1)

def IsInscribed : Prop := D.total.NearlyContainsPolytopes ∧ ∀ m φ, ∃ ψ : D.outline.E, ∀ i, D.footed.Comes fun p => |D.total.val m (D.projectionDatum i p) φ - -(D.χ (D.projectionDatum i p)).val ψ|

structure HasMargin (U R : P → ℝ) (κ : ℚ) : Prop where
  rich : D.IsInscribed
  other : ∃ A, IsConvex A ∧ Diagonal.IsLarge A ∧ R = D.others A
  low : ∃ b ∈ Ioo (0 : ℝ) 1, ∃ m, D.slow.ExcessTendstoZero D.footed.size atTop (fun k => U + (κ : ℝ) • D.pole (c.γ k)) fun _ => b • D.π (c.Θ.Q D.χ m) + R

structure Keeps (R : P → ℝ) (γ : ℝ) (g : c.𝔾) (𝓐 : Finset (Op (Sht (matrices L) n))) (e₀ : ℚ) (l : Filter I) {A : I → Native D.slow}
    (φ : ∀ i, X.self.Fn × X.self.Fn →+* Module.End (A i).R (A i).N) (term : I → ℕ) (δ B : ℝ≥0) (𝓢 : Finset ℚ) (Φ : ℚ → ℚ → Bool → ∀ i, (A i).Sub) : Prop where
  acts (i s) : (A i).y s = φ i (s, twice (D.label (D.lift g⁻¹)) s)
  full : ∀ t ∈ 𝓢, ∀ ρ ∈ 𝓢, ∀ b i, (A i).Full (Φ t ρ b i)
  near : ∀ t ∈ 𝓢, ∀ᶠ i in l, 𝔤 (Φ t t false i) ⊥ ≤ B ∧ 𝔤 (Φ t t true i) (Φ t t false i) ≤ δ
  steps : ∀ t ∈ 𝓢, ∀ ρ ∈ 𝓢, ∀ ρ' ∈ 𝓢, ρ ≤ ρ' → ∀ u, D.footed.Comes u → ∀ s ∈ D.shared ((ρ' - ρ + γ : ℝ) • R + u),
    ∀ᶠ i in l, Φ t ρ false i ≤ (Φ t ρ' true i).comap (φ i (s, s))
  ratios : letI := D.hosts.consts; ∀ r ∈ 𝓢, ∀ t ∈ 𝓢, r ≤ t → ∀ ρ ∈ 𝓢, ∀ b,
    HasRatios (c := c.toSetup) D.hosts.Z (D.π ∘ c.Θ.Q D.χ) D.hosts.fn g 𝓐 e₀ l φ term δ (t - r) (Φ r ρ b) (Φ t ρ b)

end FormsAsCovers.Summit.Robustness.Whole.SquareSetting.Data
