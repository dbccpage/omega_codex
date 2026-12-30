import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.RepresentationDeformations.Eigenfunctions.ExtensionByZero
import Gln.AnabelianGeometry.AtEveryPrime.ProPGrothendieckConjecture.SurfaceGroupActions.Statements.FrattiniTrivialAction


noncomputable section

namespace ProPGrothendieck.SurfaceGroupOuterActions.C
open AbsoluteGrothendieck AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions Filter Matrix NormedSpace
open scoped Topology

section
variable {p : ℕ} [Fact p.Prime] {X : FrAtEveryPrime p}

theorem polynomial_two_of_isZeroExtendedHom_atEveryPrime (U : Subgroup X.Q) (f : X.F) (hf : IsZeroExtendedHom U f) : IsKilledByAugmentationPowerAtEveryPrime U 2 f := by
  refine ⟨hf.1, fun l hl hlU => ?_⟩
  obtain ⟨x1, x2, rfl⟩ := List.length_eq_two.1 hl
  have h1 : x1 ∈ U := hlU x1 (by simp)
  have h2 : x2 ∈ U := hlU x2 (by simp)
  funext y
  simp only [IteratedDifference₂, Pi.zero_apply]
  by_cases hy : y ∈ U
  · rw [hf.2.2 _ h2 _ (U.mul_mem h1 hy), hf.2.2 _ h1 _ hy, hf.2.2 _ h2 _ hy]; ring
  · have a1 : x1 * y ∉ U := fun h => hy ((U.mul_mem_cancel_left h1).1 h)
    have a2 : x2 * (x1 * y) ∉ U := fun h => a1 ((U.mul_mem_cancel_left h2).1 h)
    have a3 : x2 * y ∉ U := fun h => hy ((U.mul_mem_cancel_left h2).1 h)
    rw [hf.2.1 _ a1, hf.2.1 _ a2, hf.2.1 _ a3, hf.2.1 _ hy]; ring

end

end ProPGrothendieck.SurfaceGroupOuterActions.C
