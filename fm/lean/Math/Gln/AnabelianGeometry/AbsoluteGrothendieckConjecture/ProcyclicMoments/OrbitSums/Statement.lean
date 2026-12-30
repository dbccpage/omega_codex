import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ProcyclicMoments.Statement

namespace AbsoluteGrothendieck.ScaledProcyclicMoments.CharacterOrbitSums
open AbsoluteGrothendieck.SecondMomentDistributions
noncomputable section
variable (p : ℕ) [Fact p.Prime]

def ScalarOrbitSumBound : Prop :=
  ∀ (ι : Type) [Fintype ι] (μ : Dist p (Lat p ι)) (k m : ℕ) (b : ℤ_[p])
    (f : LocallyConstant (Lat p ι) ℂ_[p]) (S : Set (Lat p ι)),
    HasPadicIntFourier p μ → 2 ≤ k → ‖b - 1‖ = (p : ℝ) ^ (-(k : ℤ)) → IsInd p f S →
    (∀ x, f (b ^ p ^ m • x) = f x) →
    ∀ F : ℕ → LocallyConstant (Lat p ι) ℂ_[p], (∀ β x, F β x = f (b ^ β • x)) →
      ‖∑ β ∈ Finset.range (p ^ m), μ (F β)‖ ≤ p * (p : ℝ) ^ (-(m : ℤ)) * ‖μ f‖

end
end AbsoluteGrothendieck.ScaledProcyclicMoments.CharacterOrbitSums
