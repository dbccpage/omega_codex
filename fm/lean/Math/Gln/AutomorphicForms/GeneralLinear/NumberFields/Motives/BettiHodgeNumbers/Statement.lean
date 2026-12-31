import Gln.AutomorphicForms.GeneralLinear.NumberFields.Motives.VarietiesAutomorphy.AlgebraicityStatement
import Mathlib.Analysis.Calculus.DifferentialForm.Basic

noncomputable section
namespace GeneralLinearForms.DeRham
open ComplexConjugate Topology
open scoped ContDiff
variable {ι : Type} [Fintype ι] {n : ℕ} (Z : Set (ι → ℂ))

abbrev ComplexDifferentialForm (ι : Type) [Fintype ι] (n : ℕ) := (ι → ℂ) → (ι → ℂ) [⋀^Fin n]→L[ℝ] ℂ

def IsForm (α : ComplexDifferentialForm ι n) : Prop := ContDiffOn ℝ ∞ α {0}ᶜ ∧ ∀ x ≠ 0, ∀ t ≠ (0 : ℂ), ∀ (c : Fin n → ℂ) v, α (t • x) (fun i => t • v i + c i • x) = α x v

def Tangent (x : ι → ℂ) (v : Fin n → ι → ℂ) : Prop := x ∈ Z ∧ ∀ i, ∃ γ : ℝ → ι → ℂ, γ 0 = x ∧ HasDerivAt γ (v i) 0 ∧ ∀ᶠ t in 𝓝 0, γ t ∈ Z

def IsZeroOnTangents (α : ComplexDifferentialForm ι n) : Prop := ∀ x v, Tangent Z x v → α x v = 0
def Closed (α : ComplexDifferentialForm ι n) : Prop := IsForm α ∧ IsZeroOnTangents Z (extDeriv α)
def Exact : ∀ {n : ℕ}, ComplexDifferentialForm ι n → Prop
  | 0, α => IsZeroOnTangents Z α
  | m + 1, α => ∃ β : ComplexDifferentialForm ι m, IsForm β ∧ IsZeroOnTangents Z (α - extDeriv β)
def IsClosedOfBidegree (p q : ℕ) (α : ComplexDifferentialForm ι n) : Prop := p + q = n ∧ Closed Z α ∧ ∀ x v (z : ℂ), Tangent Z x v → α x (z • v) = z ^ p * conj z ^ q * α x v

def classes (s : Set (ComplexDifferentialForm ι n)) := Submodule.span ℂ ((Submodule.span ℂ {α : ComplexDifferentialForm ι n | Exact Z α}).mkQ '' s)
def cohomology (n : ℕ) := classes Z {α : ComplexDifferentialForm ι n | Closed Z α}
def piece (n p : ℕ) := classes Z {α : ComplexDifferentialForm ι n | IsClosedOfBidegree Z p (n - p) α}
def betti (n : ℕ) : ℕ := Module.finrank ℂ (cohomology Z n)
def hodge (n p : ℕ) : ℕ := Module.finrank ℂ (piece Z n p)
def exponents (n : ℕ) : Multiset ℂ := ∑ p ∈ Finset.range (n + 1), .replicate (hodge Z n p) ((p : ℂ) - (n : ℂ) / 2)

def Decomposes (n : ℕ) : Prop := FiniteDimensional ℂ (cohomology Z n) ∧ cohomology Z n = ⨆ p, piece Z n p ∧ betti Z n = ∑ p ∈ Finset.range (n + 1), hodge Z n p
end GeneralLinearForms.DeRham

namespace GeneralLinearForms.Link
open NumberField Filter RamanujanSelberg MvPolynomial GeneralLinearForms.SatakeSystemBackground LanglandsGroupStatements

def coneAt {K ι : Type} [Field K] (S : Set (MvPolynomial ι (𝓞 K))) (τ : K →+* ℂ) : Set (ι → ℂ) := {x | x ≠ 0 ∧ ∀ f ∈ S, eval₂ (τ.comp (algebraMap (𝓞 K) K)) x f = 0}

def VarietiesBetti : Prop := ∀ (K : Type) [Field K] [NumberField K] (d c : ℕ) (S : Set (MvPolynomial (Fin (d + c + 1)) (𝓞 K))),
  GaussianCohomology.Weil.SmoothEquations (map (algebraMap (𝓞 K) K) '' S) c → ∀ α : Pl K → ℕ → Multiset ℂ, (∀ᶠ v in cofinite, CountsAt K d S v (α v)) → ∀ j ≤ 2 * d, ∀ τ : K →+* ℂ,
    DeRham.Decomposes (coneAt S τ) j ∧ ∀ᶠ v in cofinite, (α v j).card = DeRham.betti (coneAt S τ) j

def VarietiesHodge : Prop := ∀ (K : Type) [Field K] [NumberField K] (d c : ℕ) (S : Set (MvPolynomial (Fin (d + c + 1)) (𝓞 K))),
  GaussianCohomology.Weil.SmoothEquations (map (algebraMap (𝓞 K) K) '' S) c → ∀ α : Pl K → ℕ → Multiset ℂ, (∀ᶠ v in cofinite, CountsAt K d S v (α v)) → ∀ j ≤ 2 * d,
    let a : Sys K := fun v => (α v j).map (· / (√(Ideal.absNorm v.asIdeal : ℝ) ^ j : ℝ))
    (∃ Y : RealIsobaricSum K, Y.Unitary ∧ (∀ᶠ v in cofinite, Y.HasIsobaricSatakeParameters v (a v)) ∧ ∀ τ, Y.rank = DeRham.betti (coneAt S τ) j ∧ Y.HasIsobaricInfinitesimalCharacter τ (DeRham.exponents (coneAt S τ) j)) ∧
      ∀ l, GeneralLinearForms.ExactTransfers.HasIsobaricInfinitesimalCharacter₂ a l → ∀ τ, l τ = DeRham.exponents (coneAt S τ) j

def JoinVarietiesHodge : Prop := AdelicTransferComparison.Transfers → VarietiesHodge

end GeneralLinearForms.Link
