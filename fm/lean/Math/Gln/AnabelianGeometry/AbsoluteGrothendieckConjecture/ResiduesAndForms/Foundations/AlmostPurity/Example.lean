import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ResiduesAndForms.Foundations.AlmostPurity.CharacteristicTwoExample

open scoped NNReal

namespace AbsoluteGrothendieck.ResiduesAndForms.C.AlmostPurity

theorem almostPure_hyp_witness2_thm :
    ∃ (L : Type) (_ : Field L) (_ : CharP L 2) (_ : PerfectRing L 2)
      (G : Type) (_ : Group G) (_ : Fintype G) (_ : MulSemiringAction G L)
      (_ : FaithfulSMul G L) (v : Valuation L ℝ≥0),
      Fintype.card G = 2 ∧ (∃ x : L, 0 < v x ∧ v x < 1) ∧ ∀ (g : G) (x : L), v (g • x) = v x :=
  exists_perfect_charTwo_invariant_valuation_involution

end AbsoluteGrothendieck.ResiduesAndForms.C.AlmostPurity
