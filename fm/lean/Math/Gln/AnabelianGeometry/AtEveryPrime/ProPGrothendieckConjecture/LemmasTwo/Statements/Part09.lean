import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.Statements.Part09


noncomputable section

namespace ProPGrothendieck.MotivicMarkedExtensions.W
open Multiplicative Filter Topology Function AbsoluteGrothendieck AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions ProPGrothendieck.SurfaceActionWeightCriterion ProPGrothendieck.SurfaceActionLimitTower.M Matrix
open ProPGrothendieck.MeasureValuedCocycles (Pf)
open ProPGrothendieck.SurfaceGroupOuterActions.C (IsZeroExtendedHom)
open ProPGrothendieck.SurfaceGroupOuterActions.K (HasWeightsZeroOneAlong)
open AbsoluteGrothendieck.ProcyclicUniformWeights (Cyc)
open AbsoluteGrothendieck.MarkedGraphOfGroups (CuspidalGraphOfGroups)
open Subgroup (centralizer)

section
variable {p : ℕ} [Fact p.Prime] {Q E : Type} [Group Q] [TopologicalSpace Q] [IsTopologicalGroup Q] [Group E] [TopologicalSpace E] (j : Q →* E) (κ : E →* MulAut Q) (r : E →* padicAbsGaloisGroup p)

def IsFiniteIndexLocalActionAtEveryPrime : Prop := 2 ≤ p ∧ ProP p Q ∧ Continuous j ∧ Injective j ∧ Continuous r ∧ IsOpen (r.range : Set (padicAbsGaloisGroup p)) ∧ r.comp j = 1 ∧ (∀ e q, j (κ e q) = e * j q * e⁻¹) ∧
  (∀ᶠ e in 𝓝 1, r e = 1 → e ∈ j.range) ∧ ∀ e, r e = 1 → ∃ k, e ^ p ^ k ∈ j.range

end

end ProPGrothendieck.MotivicMarkedExtensions.W
