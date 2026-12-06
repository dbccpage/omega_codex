import GeneralPieces.Series.Rings

/-! Check with the pinned ETH package (Lean 4.33.1).
    The powers below are the original ω₁ and ω₂ coordinates in both orders. -/

namespace ComputationReview.External.ExpansionOrders

open GeneralPieces.Series

theorem inverse_diagonal (j : ℤ) :
    cfP epsP (-j - 1) j = (if 0 ≤ j then 1 else 0) ∧
    cfM epsM (-j - 1) j = (if j < 0 then -1 else 0) := by
  simp only [cfP, cfM, epsP, epsM, eps, cf_neg, cf_diag]
  split_ifs <;> first | rfl | omega | norm_num

theorem no_common_laurent_polynomial :
    ¬ ∃ F : L, toP F = epsP ∧ toM F = epsM := by
  rintro ⟨F, plus, minus⟩
  have same : cfP epsP (-1) 0 = cfM epsM (-1) 0 := by
    rw [← plus, ← minus, cfP_toP, cfM_toM]
  have pair := inverse_diagonal 0
  norm_num at pair same
  linarith [pair.1, pair.2]

theorem common_after_clearing :
    toP dW * epsP = toP (1 : L) ∧ toM dW * epsM = toM (1 : L) := by
  simp only [map_one, dW_mul_epsP, dW_mul_epsM, and_self]

end ComputationReview.External.ExpansionOrders

#print axioms ComputationReview.External.ExpansionOrders.inverse_diagonal
#print axioms ComputationReview.External.ExpansionOrders.no_common_laurent_polynomial
#print axioms ComputationReview.External.ExpansionOrders.common_after_clearing
