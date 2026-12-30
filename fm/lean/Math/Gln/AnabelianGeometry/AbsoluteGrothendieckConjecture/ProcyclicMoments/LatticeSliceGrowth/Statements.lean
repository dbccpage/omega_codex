import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ProcyclicMoments.Statement
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ProcyclicMoments.OrbitSums.Statement

namespace AbsoluteGrothendieck.ScaledProcyclicMoments.LatticeSliceGrowth
open AbsoluteGrothendieck.SecondMomentDistributions
noncomputable section
variable (p : ℕ) [Fact p.Prime]

def SL {ι : Type} (s s'' : Lat p ι →ₗ[ℤ_[p]] ℤ_[p]) (k C₀ m : ℕ) (y₀ : ℤ_[p]) : Set (Lat p ι) :=
  {y | ‖s y - 1‖ ≤ (p : ℝ) ^ (-((k + m : ℕ) : ℤ)) ∧ ‖s'' y - y₀‖ ≤ (p : ℝ) ^ (-((C₀ + m : ℕ) : ℤ))}

def SliceOrbitPartitionTrace : Prop :=
  ∀ (ι : Type) [Fintype ι] (μ : Dist p (Lat p ι)) (Ψ : Module.End ℤ_[p] (Lat p ι))
    (s s'' : Lat p ι →ₗ[ℤ_[p]] ℤ_[p]) (k C₀ : ℕ), LatticePassData p μ Ψ s s'' k C₀ →
    AbsoluteGrothendieck.ScaledProcyclicMoments.CharacterOrbitSums.ScalarOrbitSumBound p →
    ∀ (y₀ : ℤ_[p]) (m : ℕ) (x : Lat p ι) (f g : LocallyConstant (Lat p ι) ℂ_[p]),
      IsInd p f (SL p s s'' k C₀ 0 y₀ ∩ cell p 1 x) →
      IsInd p g (SL p s s'' k C₀ m y₀ ∩ cell p 1 x) →
      ‖μ f‖ ≤ (p : ℝ) * (p : ℝ) ^ (-(2 * (m : ℤ))) * ‖μ g‖

def Split_Cut : Prop :=
  ∀ (ι : Type) [Fintype ι] (μ : Dist p (Lat p ι)) (s s'' : Lat p ι →ₗ[ℤ_[p]] ℤ_[p])
    (k C₀ : ℕ) (x : Lat p ι) (B : ℝ), 0 ≤ B →
    (∀ (y₀ : ℤ_[p]) g, IsInd p g (SL p s s'' k C₀ 0 y₀ ∩ cell p 1 x) → ‖μ g‖ ≤ B) →
    ∀ f, IsInd p f (FormCongruentOneSet p s k ∩ cell p 1 x) → ‖μ f‖ ≤ B

def Cells_Cut : Prop :=
  ∀ (ι : Type) [Fintype ι] (μ : Dist p (Lat p ι)) (S : Set (Lat p ι)) (N : ℕ) (B : ℝ), 0 ≤ B →
    (∀ y ∈ S, cell p N y ⊆ S) →
    (∀ a ∈ S, ∀ g, IsInd p g (cell p N a) → ‖μ g‖ ≤ B) →
    ∀ f, IsInd p f S → ‖μ f‖ ≤ B

def SliceFourierBound : Prop :=
  ∀ (ι : Type) [Fintype ι] (μ : Dist p (Lat p ι)) (s s'' : Lat p ι →ₗ[ℤ_[p]] ℤ_[p])
    (k C₀ m : ℕ) (y₀ : ℤ_[p]) (g : LocallyConstant (Lat p ι) ℂ_[p]), HasPadicIntFourier p μ →
    IsInd p g (SL p s s'' k C₀ m y₀) →
    ∀ ψ : LocallyConstant (Lat p ι) ℂ_[p], ψ 0 = 1 → (∀ x y, ψ (x + y) = ψ x * ψ y) →
      ‖(p : ℂ_[p]) ^ (2 * m + k + C₀) * μ (g * ψ)‖ ≤ 1

def SliceBoundHigherOrder : Prop :=
  WeightedBoundLemma p → ∀ (ι : Type) [Fintype ι] (μ : Dist p (Lat p ι)) (Ψ : Module.End ℤ_[p] (Lat p ι))
    (s s'' : Lat p ι →ₗ[ℤ_[p]] ℤ_[p]) (k C₀ : ℕ), LatticePassData p μ Ψ s s'' k C₀ →
    ∀ i : ℕ, OrdOn p μ (FormCongruentOneSet p s k) (i + 2) →
      ∃ m : ℕ, ∀ (y₀ : ℤ_[p]) (x : Lat p ι) g, IsInd p g (SL p s s'' k C₀ m y₀ ∩ cell p 1 x) →
        ‖μ g‖ ≤ (p : ℝ) ^ (2 * m + k + C₀ + i + 2) * (Fintype.card ι : ℝ) ^ i

def SliceBoundOrderOne : Prop :=
  ∀ (ι : Type) [Fintype ι] (μ : Dist p (Lat p ι)) (Ψ : Module.End ℤ_[p] (Lat p ι))
    (s s'' : Lat p ι →ₗ[ℤ_[p]] ℤ_[p]) (k C₀ : ℕ), LatticePassData p μ Ψ s s'' k C₀ →
    OrdOn p μ (FormCongruentOneSet p s k) 1 →
      ∃ (C : ℝ) (m₀ : ℕ), ∀ m ≥ m₀, ∀ (y₀ : ℤ_[p]) (x : Lat p ι) g,
        IsInd p g (SL p s s'' k C₀ m y₀ ∩ cell p 1 x) → ‖μ g‖ ≤ C * (p : ℝ) ^ (m + k)

end
end AbsoluteGrothendieck.ScaledProcyclicMoments.LatticeSliceGrowth
