import Mathlib

set_option autoImplicit false

namespace MainClauses.AnabelianReciprocity.PadicSection

theorem mul_mem_nonunits {L : Type} [Field L] {v : ValuationSubring L} {f g : L}
    (hf : f ∈ v.nonunits) (hg : g ∈ v) : f * g ∈ v.nonunits := by
  rw [v.mem_nonunits_iff, map_mul]
  exact (mul_le_of_le_one_right' ((v.valuation_le_one_iff g).2 hg)).trans_lt hf

theorem norm_add_le_of_both {E : Type*} [SeminormedAddGroup E] [IsUltrametricDist E] {a b : E}
    {r : ℝ} (ha : ‖a‖ ≤ r) (hb : ‖b‖ ≤ r) : ‖a + b‖ ≤ r :=
  (IsUltrametricDist.norm_add_le_max a b).trans (max_le ha hb)

end MainClauses.AnabelianReciprocity.PadicSection
