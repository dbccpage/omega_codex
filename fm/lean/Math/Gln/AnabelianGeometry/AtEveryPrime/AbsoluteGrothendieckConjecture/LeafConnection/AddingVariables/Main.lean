import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.LeafConnection.AddingVariables.Main
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.LeafConnection.LeafModuleStatements

namespace AbsoluteGrothendieck.LeafAlmostInvariantDescent.AddingVariables
open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.L0 AbsoluteGrothendieck.T0 Filter Topology

noncomputable section

theorem leaf_radius_nonneg_atEveryPrime {p : ℕ} [Fact p.Prime] {m : ℕ} (Z : LeafData₂AtEveryPrime p m) (n : ℕ) (a : Fin m → ℕ∞) (i : Fin (m + 1)) :
    0 ≤ rd p Z.R Z.δ n a i := by
  have hR : 0 < Z.R := by simpa [pr, rd] using (Z.gen 0 0).1
  refine Fin.cases ?_ (fun i => ?_) i
  · simp only [rd, Fin.cons_zero]; positivity
  · have h : 0 < Z.δ i * Z.R := by simpa [pr, rd] using (Z.gen 0 i.succ).1
    have := pos_of_mul_pos_left h hR.le
    simp only [rd, Fin.cons_succ]; positivity

end

end AbsoluteGrothendieck.LeafAlmostInvariantDescent.AddingVariables
