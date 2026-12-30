import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.MarkedGroupsManyCusps.Statement


namespace AbsoluteGrothendieck.MagnusFoxCusps
open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SenOperatorDepthTwo AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SecondMomentModules AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.GenusZeroAndOpenSubgroups

noncomputable section
variable (p : ℕ) [Fact p.Prime]

def MarkedGroupHypothesesAtEveryPrime (H0 : Subgroup (padicInertiaSubgroup p)) (V : Type) [Group V] [TopologicalSpace V] [IsTopologicalGroup V]
    (ρ : H0 →* MulAut V) {g m : ℕ} (α β : Fin g → V) (x : Fin (m + 1) → V)
    (e : Multiplicative ℤ_[p] →* V) : Prop :=
  2 ≤ p ∧ IsOpen (H0 : Set (padicInertiaSubgroup p)) ∧ ProP p V ∧ MarkSys p α β x ∧ isJointlyContinuousAction p H0 V ρ ∧
    Marked p ρ x ∧ Continuous e ∧ e (Multiplicative.ofAdd 1) = x (Fin.last m) ∧
    (∀ σ : H0, ρ σ (x (Fin.last m)) = e (Multiplicative.ofAdd (inertiaCyclotomicCharVal p (σ : padicInertiaSubgroup p)))) ∧
    homSpannedByWeightsZeroOne p H0 V ρ ∧ TwistN p H0 V ρ x (g + m)

end

end AbsoluteGrothendieck.MagnusFoxCusps
