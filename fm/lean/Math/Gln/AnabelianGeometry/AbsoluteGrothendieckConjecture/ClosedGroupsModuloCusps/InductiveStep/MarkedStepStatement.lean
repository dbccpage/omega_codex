import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ClosedGroupsModuloCusps.SurfaceGroupClasses.MarkedGroupStatements

namespace AbsoluteGrothendieck.ClosedSurfaceClasses.EigensectionInduction
open AbsoluteGrothendieck.ClosedSurfaceClasses.Up.L0 Filter
noncomputable section
variable {p : ℕ} [Fact p.Prime]

open Classical in
def IsFineMarkedStep {X : Ctx p} {M M' : Mod X} {z : Pt M} {z' : Pt M'} (s : Step z z') (μ C : ℝ) : Prop :=
  0 < μ ∧ z.Sep s.k μ ∧ (∀ l, l ∉ Set.range s.ι → ∀ i, ‖z'.c l i‖ ≤ μ) ∧
  (∀ x', z'.RepresentsMarkedClass₂ x' → ∃ κ, s.Near x' κ ∧ ‖x' - s.φ κ‖ ≤ μ) ∧
  (∀ XX', z'.Reps XX' → ∀ κ, z.RepresentsMarkedClass₂ κ →
    ∑ x' ∈ XX'.filter (fun x' => s.Clu x' κ), z'.m x' = z.m κ ∧ True) ∧
  ∀ x' x, z'.RepresentsMarkedClass₂ x' → s.Par x' x →
    (∀ i j, ‖s.πC (fun i' => z'.eta x' i' (s.ι j)) i - s.φ (z.eta x i j)‖ ≤ μ) ∧
    (∀ i l, l ∉ Set.range s.ι → ‖s.πC (fun i' => z'.eta x' i' l) i‖ ≤ μ) ∧ ∀ i' l, ‖z'.eta x' i' l‖ ≤ C

variable (p)
def StepZeroStatement : Prop := ∀ (X : Ctx p) (M M' : Mod X) (z : Pt M) (z' : Pt M') (s : Step z z'),
    (∃ μ0 : ℝ, 0 < μ0 ∧ z.Sep s.k μ0) ∧
    (∃ C : ℝ, ∀ μ : ℝ, 0 < μ → z.Sep s.k μ → ∀ᶠ N in atTop, IsFineMarkedStep (s.scale N) μ C) ∧
    (z.Level → ∀ᶠ N in atTop, (s.pt N).Level)

end
end AbsoluteGrothendieck.ClosedSurfaceClasses.EigensectionInduction
