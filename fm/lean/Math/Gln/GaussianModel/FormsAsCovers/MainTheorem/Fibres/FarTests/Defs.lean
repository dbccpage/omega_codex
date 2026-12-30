import Gln.GaussianModel.FormsAsCovers.MainTheorem.Fibres.FarTests.FarDivisors
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Fibres.FarTests.HilbertPolynomial
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Fibres.Base.Defs
import Gln.GaussianModel.FormsAsCovers.Correspondence.Defs

noncomputable section
namespace FormsAsCovers.Summit.Fibres
open FormsAsCovers.Graph FormsAsCovers.Summit.Cover NumberField Real
open Grand (HasField Fld Chain fdeg)
open Grand.Limit (Divisors units)
open FormsAsCovers.Near.Copy (whole)
open GaussianFoundations.Ideles (Place DegOne)
open scoped ContDiff

variable {n : ℕ} [HasField n] [IsPrincipalIdealRing (𝓞 (Fld n))] {P : Type} [Divisors P] {Y : GaussianFoundations.Flow} {Fr : DegOne (Fld n) → Y} {c : P → Chain n}
  {S : Finset (Place (Fld n))}

variable (c S) in
structure NestedBandPair where
  (V W : ℝ → P → ℝ)
  (ψ β : ℝ → ℝ)
  η : ℝ
  small : η < 1 / 16
  smooth : ContDiff ℝ ∞ ψ ∧ ContDiff ℝ ∞ β
  nonneg : 0 ≤ ψ ∧ 0 ≤ β
  pos : 0 < ψ 0
  narrow {t} : ψ t ≠ 0 → |t| ≤ η
  one {t} : |t| ≤ 1 / 10 → β t = 1
  wide {t} : β t ≠ 0 → |t| ≤ 1 / 5
  div (s) : V s ∈ (whole P).Div ∧ W s ∈ (whole P).Div
  le (s) : 0 ≤ V s ∧ V s ≤ W s
  finite (s) {p} : (c p).z = 0 → 0 < V s p → IsFinite (c p)
  eq (s) {𝔭 p} : 𝔭 ∉ S → 0 < Cover.leg c 𝔭 p → IsFinite (c p) → V s p = band (c p) (fun t => ψ (t + s)) ∧ W s p = band (c p) fun t => β (t + s)

def thetas (G : Graphs Fr c) : Submodule ℝ ((Y → ℝ) × (ℤ → P → ℝ)) := .span ℝ {x | Early (-1) x.1 ∧
  ∃ M > 0, ∀ j : ℤ, IsSized c (M * exp (-j)) M (x.2 j) ∧ ∀ p, IsFinite (c p) → G.order p (Y.shift (Y.real j) x.1) = x.2 j p}

namespace NestedBandPair
variable (R : NestedBandPair c S) (y : ℝ) (u : ℤ → P → ℝ)

def part (j : ℕ) : P → ℝ := blend (R.V (y + j)) (R.W (y + j)) (exp (y + j) • u j)

def window (e x : ℝ) : ℝ := R.ψ (-x) * exp (e * x)

variable {M : Type} [AddCommGroup M] [Module ℝ M] (t : ℝ → (P → ℝ) → M)

def plain (s : ℝ) : M := exp (-s) • t s (R.V s)

def signed (ε : ℝ) (j : ℕ) : M := ε⁻¹ • ((2 * exp (-(y + j))) • t (y + j) (R.part y (ε • u) j) - R.plain t (y + j))

end NestedBandPair

def filtered {M : Type} [AddCommGroup M] [Module ℝ M] (w : Close.Weights) (t : ℕ → M) (L : ℕ) : M := ∑ j, w.c L j • t ((j.1 + 1) * L)

end FormsAsCovers.Summit.Fibres
