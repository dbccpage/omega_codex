import Gln.ArtinConjecture.SolubleLayers.CharacterMainConjecture.ExplicitReciprocity.Polydiscs.Defs
import Gln.ArtinConjecture.SolubleLayers.PadicPeriods.Polydisc
noncomputable section
open Filter Topology
open scoped Nat
namespace ArtinSoluble.C.Rec
variable (p : ℕ) [Fact p.Prime] (K : Type) [NormedField K] [NormedAlgebra ℚ_[p] K] [FiniteDimensional ℚ_[p] K]

abbrev Emb : Type := K →ₐ[ℚ_[p]] ℂ_[p]

instance : DecidableEq (Emb p K) := Classical.decEq _

def CompletedUnramifiedField : Subring ℂ_[p] :=
  (Subring.closure {x | (∃ (τ : Emb p K) (a : K), τ a = x) ∨ ∃ n > 0, x ^ p ^ n = x}).topologicalClosure

def CompletedUnramifiedIntegers : Subring ℂ_[p] := CompletedUnramifiedField p K ⊓ padicComplexIntegers₄ p

structure Unif where
  π : K
  ne : π ≠ 0
  lt : ‖π‖ < 1
  max : ∀ a : K, ‖a‖ < 1 → ‖a‖ ≤ ‖π‖
  f : ℕ
  norm_pow : ‖π‖ ^ Module.finrank ℚ_[p] K * p ^ f = 1
  d : Emb p K → ℕ
  residue : ∀ (σ τ : Emb p K) (a : K), ‖a‖ ≤ 1 → ‖σ a ^ p ^ d τ - τ a ^ p ^ d σ‖ < 1

def rootDisc : ℝ := ⨆ b : Emb p K → {a : K // ‖a‖ ≤ 1}, ‖(Matrix.of fun σ τ : Emb p K => σ (b τ)).det‖

variable {p K}

def algChar (k : Emb p K → ℤ) (a : K) : ℂ_[p] := ∏ τ : Emb p K, τ a ^ k τ

def HasIntegerWeights (χ : K → ℂ_[p]) (k : Emb p K → ℤ) : Prop := χ =ᶠ[𝓝 1] algChar k

def smooth (χ : K → ℂ_[p]) (k : Emb p K → ℤ) (a : K) : ℂ_[p] := χ a / algChar k a

def onUnits (η : K → ℂ_[p]) (a : K) : ℂ_[p] := if ‖a‖ = 1 then (η a)⁻¹ else 0

def psi (z : P.Roots p) (a : K) : ℂ_[p] := ((z.e (.ofAdd (Algebra.trace ℚ_[p] K a)) : PadicAlgCl p) : ℂ_[p])

structure IsSchwartz (Ψ : K → ℂ_[p]) : Prop where
  smooth : IsLocallyConstant Ψ
  compact : HasCompactSupport Ψ

variable (p K) in
def haar : (K → ℂ_[p]) →ₗ[ℂ_[p]] ℂ_[p] := Classical.epsilon fun I =>
  I (Set.indicator {a | ‖a‖ ≤ 1} 1) = 1 ∧ ∀ Ψ, IsSchwartz Ψ → ∀ b, I (fun a => Ψ (a + b)) = I Ψ

def fourier (z : P.Roots p) (Ψ : K → ℂ_[p]) (y : K) : ℂ_[p] := haar p K fun x => Ψ x * psi z (-(x * y))

def shell (z : P.Roots p) (U : Unif p K) (η : K → ℂ_[p]) (j : ℤ) : ℂ_[p] :=
  η U.π ^ j * fourier z (onUnits η⁻¹) (U.π ^ j)

def invGamma (z : P.Roots p) (U : Unif p K) (η : K → ℂ_[p]) : ℂ_[p] :=
  ∑ᶠ j : ℕ, shell z U η (-(j + 1)) + shell z U η 0 / (1 - η U.π)

def gammaStar (z : P.Roots p) (U : Unif p K) (χ : K → ℂ_[p]) (k : Emb p K → ℤ) : ℂ_[p] :=
  invGamma z U (smooth χ k) * ∏ τ, ((k τ - 1).toNat ! : ℂ_[p]) / (-k τ).toNat !

end ArtinSoluble.C.Rec
