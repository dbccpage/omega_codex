import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.AffineAction.RootMultiplicityStatements

noncomputable section
namespace ProPGrothendieck.SO.A.B
open ProPGrothendieck.SO.U (FrattiniTowerStep FrattiniTowerIntersection)
open Subgroup (zpowers)
section
variable {p : ℕ} [Fact p.Prime] {Y : SurfaceActionWeightCriterion.ClosedProPSurfaceGroup p} (X : Subgroup Y.Q → Subgroup Y.Q) (O : Subgroup Y.Q) (t u : MulAut Y.Q)
abbrev saturatedLogImage (i : ℕ) : Subgroup Y.Q := SaturatedLogarithmImage (zpowers t) (FrattiniTowerStep X O i)
def isInverseRootOnFloors (a : Y.Q) : Prop := a ∈ FrattiniTowerIntersection X O ∧ ∀ i r (c : Fin r → FrattiniTowerStep X O i), SO.U.HasRootsOnCharacters (FrattiniTowerStep X O i) u (saturatedLogImage X O t i) c → saturatedLogImage X O t i ≠ FrattiniTowerStep X O i → ∃ b, (c b : Y.Q) * a ∈ saturatedLogImage X O t i
def rlE (a a' : Y.Q) : Prop := ∀ i, a⁻¹ * a' ∈ saturatedLogImage X O t i
end
def FiniteRootOrbitsStatement : Prop := ForallTowerHomologyModules fun _ _ _ X O _ _ _ t u _ => ∃ (r : ℕ) (a : Fin (r + 1) → FrattiniTowerIntersection X O), FinitelyManyRootOrbits t u a ∧ (∀ j, isInverseRootOnFloors X O t u (a j)) ∧ ∀ x, isInverseRootOnFloors X O t u x → ∃ j, ∃ y ∈ O, rlE X O t x (y * a j * (u y)⁻¹)
def RootsMovedToRoots : Prop := ForallTowerHomologyModules fun _ _ _ X O _ k Γ t u π => (∀ a, isInverseRootOnFloors X O t u a → ∃ a', isInverseRootOnFloors X O t u a' ∧ Γ.PowerKillsAffineDifference (π a) (π a')) ∧ ∀ a ∈ FrattiniTowerIntersection X O, ∀ a' ∈ FrattiniTowerIntersection X O, rlE X O t a a' → (Γ.D ^ k) (π a - π a') = 0
end ProPGrothendieck.SO.A.B
