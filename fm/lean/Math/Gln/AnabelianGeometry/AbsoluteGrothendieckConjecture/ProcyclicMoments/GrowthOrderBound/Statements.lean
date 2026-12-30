import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ProcyclicMoments.GrowthStatement
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ProcyclicMoments.WeightedBounds.Main

namespace AbsoluteGrothendieck.ScaledProcyclicMoments.O
open Polynomial AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ScaledProcyclicMoments.W
noncomputable section
variable (p : ℕ) [Fact p.Prime]

def wk (e k : ℕ) : ℝ := ∑ b ∈ Finset.Icc 1 k, rho p (e - padicValNat p b)

def TensorMassWeightBound : Prop :=
  ∀ (ι : Type) [Fintype ι] (μ : Dist p (Lat p ι)) (e : ℕ) (ζ : ℂ_[p]), 1 ≤ e →
    IsPrimitiveRoot ζ (p ^ e) → FT p μ 1 → TensorWeightedMassBound p μ (gam p e ζ) (fun k => P p (wk p e k)) (p ^ e) 1

def TensorMassCellBound : Prop :=
  ∀ (ι : Type) [Fintype ι] (μ : Dist p (Lat p ι)) (e : ℕ) (ζ : ℂ_[p]) (c : ℝ), 1 ≤ e →
    IsPrimitiveRoot ζ (p ^ e) → 0 ≤ c → (∀ a f, IsInd p f (cell p e a) → ‖μ f‖ ≤ c) →
    TensorWeightedMassBound p μ (gam p e ζ) (fun _ => 1) (p ^ e) c

def CoeffModCyclotomicShiftBound : Prop :=
  ∀ (e : ℕ) (ζ : ℂ_[p]), 2 ≤ e → IsPrimitiveRoot ζ (p ^ e) → ∀ k i : ℕ, k < p ^ e →
    ‖((CyclotomicNewtonPolynomial p ζ k) %ₘ ((1 + X) ^ p - 1)).coeff i‖ ≤ P p (wk p e k - 2 * k / (p : ℝ) ^ e)

def LevelOneClassCoeff (ζ : ℂ_[p]) (k b : ℕ) : ℂ_[p] :=
  ∑ i ∈ Finset.range p, (((-1 : ℤ) ^ (i - b) * (i.choose b : ℤ) : ℤ) : ℂ_[p]) *
    ((CyclotomicNewtonPolynomial p ζ k) %ₘ ((1 + X) ^ p - 1)).coeff i

def ClassesModPInDualBasis : Prop :=
  ∀ (e : ℕ) (ζ : ℂ_[p]), 1 ≤ e → IsPrimitiveRoot ζ (p ^ e) → ∀ b x,
    del p 1 b x = ∑ k ∈ Finset.range (p ^ e), LevelOneClassCoeff p ζ k b * gam p e ζ k x

def WeightLowerBound₂ : Prop :=
  ∀ e k : ℕ, 1 ≤ e → k < p ^ e →
    ((e : ℝ) - 1 + p / ((p : ℝ) - 1)) * k / (p : ℝ) ^ e - 1 / ((p : ℝ) - 1) ≤ wk p e k

end
end AbsoluteGrothendieck.ScaledProcyclicMoments.O
