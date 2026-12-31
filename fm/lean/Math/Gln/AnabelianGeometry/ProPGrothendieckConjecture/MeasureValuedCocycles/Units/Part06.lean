import Gln.AnabelianGeometry.ProPGrothendieckConjecture.MeasureValuedCocycles.Statements.TestFunctions
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.MeasureValuedCocycles.Measures.PadicContinuity

noncomputable section
namespace ProPGrothendieck.MeasureValuedCocycles
open Multiplicative NumberField

theorem thH6 : H6 := by
  intro F L _ _ _ _ _ _ _
  have : IsUnramifiedAtInfinitePlaces F L := ⟨fun w => InfinitePlace.isUnramified_iff.2 (Or.inr (IsTotallyComplex.isComplex _))⟩
  refine ⟨fun g w h => ?_, ?_⟩
  · have h1 : g ∈ MulAction.stabilizer (L ≃ₐ[F] L) w := h
    rwa [(w.isUnramified F).stabilizer_eq_bot] at h1
  · rw [IsUnramifiedAtInfinitePlaces.card_infinitePlace F L, mul_comm]
end ProPGrothendieck.MeasureValuedCocycles
