import Mathlib

noncomputable section

namespace PadicSections
namespace G

theorem isSeparable_of_not_ringChar_dvd_finrank {K L : Type} [Field K] [Field L] [Algebra K L] [FiniteDimensional K L]
    (h : ¬ ringChar K ∣ Module.finrank K L) : Algebra.IsSeparable K L := by
  haveI : ExpChar K (ringExpChar K) := ringExpChar.of_eq rfl
  obtain ⟨n, hn⟩ := finInsepDegree_eq_pow K L (ringExpChar K)
  rw [isSeparable_iff_finInsepDegree_eq_one, hn]
  have hdvd : ringExpChar K ^ n ∣ Module.finrank K L :=
    ⟨Field.finSepDegree K L, by rw [← hn, mul_comm, Field.finSepDegree_mul_finInsepDegree]⟩
  by_cases hc : ringChar K = 0
  · have : ringExpChar K = 1 := by simp [ringExpChar, hc]
    rw [this, one_pow]
  · have he : ringExpChar K = ringChar K := by
      unfold ringExpChar
      omega
    cases n with
    | zero => rfl
    | succ n =>
      exfalso
      exact h (dvd_trans (he ▸ dvd_pow_self _ (Nat.succ_ne_zero n)) hdvd)

end G
end PadicSections
