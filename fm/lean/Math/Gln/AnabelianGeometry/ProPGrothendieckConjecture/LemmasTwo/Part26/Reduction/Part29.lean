import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.Part26.Reduction.Part28

noncomputable section
namespace ProPGrothendieck.MotivicMarkedExtensions.T1.Z
open AbsoluteGrothendieck.L0 (Qb)
def ForallSubfieldWithAbsoluteValue (R : ∀ (p : ℕ) [Fact p.Prime] (F : Type) [Field F] [Algebra (Qb p) F], IntermediateField (Qb p) F → AbsoluteValue F ℝ → Prop) : Prop := ∀ (p : ℕ) [Fact p.Prime] (F : Type) [Field F] [Algebra (Qb p) F] L v, Cv L ∅ → SubfieldAbsoluteValueCondition p L v → R p F L v
def PointsHaveParameterAndValues : Prop := ForallSubfieldWithAbsoluteValue fun p _ F _ _ L v => ∀ W, CurveTowers.G.IsSpecialFibrePoint₂ p v W → (∀ a ∈ W, ∃ c : Qb p, W.valuation (a - algebraMap _ F c) < 1) ∧ ∃ s, CurveTowers.G.IsParameterAt L W s ∧ ∀ f ∈ L, f ≠ 0 → ∃ (e : Qb p) (a : ℤ), W.valuation (e • f) = W.valuation s ^ a
end ProPGrothendieck.MotivicMarkedExtensions.T1.Z
