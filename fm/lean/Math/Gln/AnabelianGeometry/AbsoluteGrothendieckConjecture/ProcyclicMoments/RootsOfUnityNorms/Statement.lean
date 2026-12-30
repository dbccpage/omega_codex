import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ProcyclicMoments.Statement

namespace AbsoluteGrothendieck.ScaledProcyclicMoments.RootsOfUnityNorms
noncomputable section
variable (p : ℕ) [Fact p.Prime]

def RhoProperty : Prop :=
  ∀ (e : ℕ) (ζ : ℂ_[p]), IsPrimitiveRoot ζ (p ^ e) → ∀ u : ℕ, 0 < u → u < p ^ e →
    ‖ζ ^ u - 1‖ = (p : ℝ) ^ (-(1 : ℝ) / ((p ^ (e - padicValNat p u)).totient : ℝ))

def RootOfUnityProductNormBound : Prop :=
  ∀ (e : ℕ) (ζ : ℂ_[p]), IsPrimitiveRoot ζ (p ^ e) → 2 ≤ e → ∀ u : ℕ, u < p ^ e →
    (p : ℝ) ^ (-((u : ℝ) / ((p ^ e).totient : ℝ) + ((e : ℝ) - 1) * u / ((p : ℝ) ^ e))) ≤
      ‖∏ a ∈ Finset.Icc 1 u, (ζ ^ a - 1)‖

end
end AbsoluteGrothendieck.ScaledProcyclicMoments.RootsOfUnityNorms
