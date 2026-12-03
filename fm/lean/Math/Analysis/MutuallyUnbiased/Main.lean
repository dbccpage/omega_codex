import analysis.mutually_unbiased.certificate.Comparison
import analysis.mutually_unbiased.mixed_data.Main
import analysis.mutually_unbiased.mixed_semantics.Canonical296
import analysis.mutually_unbiased.mixed_semantics.Canonical299
import analysis.mutually_unbiased.mixed_semantics.Canonical300
import analysis.mutually_unbiased.mixed_semantics.Canonical301
import analysis.mutually_unbiased.mixed_semantics.Canonical302
import analysis.mutually_unbiased.mixed_semantics.Canonical303
import analysis.mutually_unbiased.mixed_semantics.Canonical304
import analysis.mutually_unbiased.mixed_semantics.Canonical305
import analysis.mutually_unbiased.mixed_semantics.Canonical306
import analysis.mutually_unbiased.mixed_semantics.Canonical307
import analysis.mutually_unbiased.mixed_semantics.GroupedColumns4
import analysis.mutually_unbiased.pair_data.Main
import analysis.mutually_unbiased.pair_semantics.Boundaries
import analysis.mutually_unbiased.results.Bounds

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
