import Analysis.MutuallyUnbiased.Certificate.Comparison
import Analysis.MutuallyUnbiased.MixedData.Main
import Analysis.MutuallyUnbiased.MixedSemantics.Canonical296
import Analysis.MutuallyUnbiased.MixedSemantics.Canonical299
import Analysis.MutuallyUnbiased.MixedSemantics.Canonical300
import Analysis.MutuallyUnbiased.MixedSemantics.Canonical301
import Analysis.MutuallyUnbiased.MixedSemantics.Canonical302
import Analysis.MutuallyUnbiased.MixedSemantics.Canonical303
import Analysis.MutuallyUnbiased.MixedSemantics.Canonical304
import Analysis.MutuallyUnbiased.MixedSemantics.Canonical305
import Analysis.MutuallyUnbiased.MixedSemantics.Canonical306
import Analysis.MutuallyUnbiased.MixedSemantics.Canonical307
import Analysis.MutuallyUnbiased.MixedSemantics.GroupedColumns4
import Analysis.MutuallyUnbiased.PairData.Main
import Analysis.MutuallyUnbiased.PairSemantics.Boundaries
import Analysis.MutuallyUnbiased.Results.Bounds

namespace OAI

namespace MUB6

theorem fourier_and_family_bound :
    (∀ H : CMatrix, IsHadamard H → ¬Equivalent H tao →
      ∀ π : Equiv.Perm Coord, g H (permuteCharge π alpha) = 0) ∧
    (∀ n : ℕ, Attainable n → n ≤ 5) := by
  constructor
  · intro H hH hTao π
    exact fourier_vanishing hH hTao π
  · exact family_size_le_five

end MUB6

end OAI
