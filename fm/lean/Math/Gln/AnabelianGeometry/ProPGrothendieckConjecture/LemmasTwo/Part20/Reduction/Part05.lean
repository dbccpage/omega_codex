import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.Part20.Reduction.Part06

namespace ProPGrothendieck.MotivicMarkedExtensions.CurveAtEachPlace.S
open AbsoluteGrothendieck.ProcyclicUniformWeights (Cyc)
open ProPGrothendieck.SurfaceGroupOuterActions.C (IsZeroExtendedHom)
def MR' : Prop := SO.FiniteOrbits₃.ForallSurfaceGroupGraphs fun p _ Y _ G => ∀ (O N : Subgroup Y.Q) (z : Y.Q), IsOpen (N : Set Y.Q) → N ≤ O → (∀ y ∈ O, ∀ x ∈ N, y * x * y⁻¹ ∈ N) → z ∈ O → z ^ p ∈ N → (∀ i g, ∃ x ∈ N, g * (z * x) * g⁻¹ ∈ Cyc (G.c i)) →
  (∀ l : Y.Q → ℚ_[p], IsZeroExtendedHom N l → (∀ x, ∑ i ∈ Finset.range p, l (z ^ i * x * (z ^ i)⁻¹) = 0) → (∀ A ∈ LayerVertexGroups G O, ∀ x ∈ A, l x = 0) → l = 0) ∧ ∀ D ∈ LayerVertexGroups G O, O ≤ D ⊔ N → ∀ y ∈ D, z⁻¹ * y ∈ N → ∀ l : Y.Q → ℚ_[p], ContinuousOn l (D ⊓ N : Subgroup _) → (∀ x ∉ D ⊓ N, l x = 0) →
    (∀ x ∈ D ⊓ N, ∀ x' ∈ D ⊓ N, l (x * x') = l x + l x') →
    (∀ x, ∑ i ∈ Finset.range p, l (y ^ i * x * (y ^ i)⁻¹) = 0) → ∃ l', IsZeroExtendedHom N l' ∧ (∀ x, ∑ i ∈ Finset.range p, l' (z ^ i * x * (z ^ i)⁻¹) = 0) ∧ (∀ x ∈ D, l' x = l x) ∧ ∀ A ∈ OtherVertexGroups G O D, ∀ x ∈ A, l' x = 0
def NewFormImplications : Prop := MR' → PointsToValuations → CutOutDescentToPadics → L7 → L8 → AllTailsAndMotivesGiveMember
end ProPGrothendieck.MotivicMarkedExtensions.CurveAtEachPlace.S
