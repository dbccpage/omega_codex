import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.AbelRelationChowForm.GenusZeroDeterminant.GroupStatements
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.AbelRelationChowForm.GenusZeroLemmas.ClearingDenominators

namespace AbsoluteGrothendieck.PointsSpecialisationsForms.GenusZeroLemmas
open Matrix
noncomputable section
variable (p : ℕ) [Fact p.Prime]

theorem genusZero_dualVectors_holds : AbsoluteGrothendieck.PointsSpecialisationsForms.GenusZeroDeterminant.LinearFormsSeparateSumZeroFamily p := by
  intro h N x h0 hx
  cases N with
  | zero => exact ⟨0, fun t _ => ⟨0, fun i => i.elim0⟩⟩
  | succ n => exact exists_pow_dotProduct_eq_of_sum_zero n h x h0 hx

end
end AbsoluteGrothendieck.PointsSpecialisationsForms.GenusZeroLemmas
