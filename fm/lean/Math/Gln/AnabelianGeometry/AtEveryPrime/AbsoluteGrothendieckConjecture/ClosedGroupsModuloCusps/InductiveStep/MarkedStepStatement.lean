import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ClosedGroupsModuloCusps.InductiveStep.MarkedStepStatement
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.ClosedGroupsModuloCusps.SurfaceGroupClasses.MarkedGroups

namespace AbsoluteGrothendieck.ClosedSurfaceClasses.EigensectionInduction
open AbsoluteGrothendieck.ClosedSurfaceClasses.Up.L0 Filter

noncomputable section
variable {p : ℕ} [Fact p.Prime]

open Classical in
def IsFineMarkedStepAtEveryPrime {X : CtxAtEveryPrime p} {M M' : ModAtEveryPrime X} {z : PtAtEveryPrime M} {z' : PtAtEveryPrime M'} (s : StepAtEveryPrime z z') (μ C : ℝ) : Prop :=
  0 < μ ∧ z.Sep s.k μ ∧ (∀ l, l ∉ Set.range s.ι → ∀ i, ‖z'.c l i‖ ≤ μ) ∧
  (∀ x', z'.RepresentsMarkedClass₂ x' → ∃ κ, s.Near x' κ ∧ ‖x' - s.φ κ‖ ≤ μ) ∧
  (∀ XX', z'.Reps XX' → ∀ κ, z.RepresentsMarkedClass₂ κ →
    ∑ x' ∈ XX'.filter (fun x' => s.Clu x' κ), z'.m x' = z.m κ ∧ True) ∧
  ∀ x' x, z'.RepresentsMarkedClass₂ x' → s.Par x' x →
    (∀ i j, ‖s.πC (fun i' => z'.eta x' i' (s.ι j)) i - s.φ (z.eta x i j)‖ ≤ μ) ∧
    (∀ i l, l ∉ Set.range s.ι → ‖s.πC (fun i' => z'.eta x' i' l) i‖ ≤ μ) ∧ ∀ i' l, ‖z'.eta x' i' l‖ ≤ C
variable (p)

def StepZeroStatementAtEveryPrime : Prop := ∀ (X : CtxAtEveryPrime p) (M M' : ModAtEveryPrime X) (z : PtAtEveryPrime M) (z' : PtAtEveryPrime M') (s : StepAtEveryPrime z z'),
    (∃ μ0 : ℝ, 0 < μ0 ∧ z.Sep s.k μ0) ∧
    (∃ C : ℝ, ∀ μ : ℝ, 0 < μ → z.Sep s.k μ → ∀ᶠ N in atTop, IsFineMarkedStepAtEveryPrime (s.scale N) μ C) ∧
    (z.Level → ∀ᶠ N in atTop, (s.pt N).Level)

end

end AbsoluteGrothendieck.ClosedSurfaceClasses.EigensectionInduction
