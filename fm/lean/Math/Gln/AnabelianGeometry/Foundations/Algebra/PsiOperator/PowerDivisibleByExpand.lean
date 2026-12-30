import Gln.AnabelianGeometry.Foundations.Algebra.PsiOperator.ExpandPowerDivisible

noncomputable section

namespace PadicSections
namespace G
namespace Hzk
namespace PowerDivisibleByExpand

open FrobeniusLevelData Polynomial

variable {X : FrobeniusLevelData}

theorem key2 (hX : X.IsFrobeniusLevelData) (P : Polynomial X.Wk) (k : ℕ) :
    ∃ w : Polynomial X.Wk, P ^ (X.q * (k + X.κ)) = (expand X.Wk X.q P) ^ k * w := by
  set Q := expand X.Wk X.q P - P ^ X.q with hQ
  have hQm : Q ∈ Ideal.map C (IsLocalRing.maximalIdeal X.Wk) := by
    rw [Ideal.mem_map_C_iff]
    intro i
    rw [← IsLocalRing.residue_eq_zero_iff, ← Polynomial.coeff_map]
    have : Q.map (IsLocalRing.residue X.Wk) = 0 := by
      have h1 := PolynomialExpandPowCard.expand_pow_card hX 1 (P.map (IsLocalRing.residue X.Wk))
      rw [pow_one] at h1
      rw [hQ, Polynomial.map_sub, Polynomial.map_expand, Polynomial.map_pow, h1, sub_self]
    rw [this, coeff_zero]
  have hQk : Q ^ X.κ = 0 := by
    have h1 := Ideal.pow_mem_pow hQm X.κ
    rw [← Ideal.map_pow, PAdicIdealPowers.maxI hX, Ideal.span_singleton_pow, PAdicIdealPowers.pk_pow_kappa_eq_zero hX,
      Ideal.span_singleton_eq_bot.2 rfl, Ideal.map_bot] at h1
    exact (Submodule.mem_bot _).1 h1
  have hmem : P ^ (X.q * (k + X.κ)) ∈ Ideal.span {(expand X.Wk X.q P) ^ k} := by
    rw [← Ideal.Quotient.eq_zero_iff_mem, pow_mul, map_pow (Ideal.Quotient.mk _)]
    have e : P ^ X.q = expand X.Wk X.q P + (-Q) := by rw [hQ]; ring
    rw [e, map_add]
    refine (Commute.all _ _).add_pow_eq_zero_of_add_le_succ_of_pow_eq_zero (m := k) (n := X.κ)
      ?_ ?_ (by omega)
    · rw [← map_pow (Ideal.Quotient.mk _), Ideal.Quotient.eq_zero_iff_mem]
      exact Ideal.mem_span_singleton_self _
    · rw [← map_pow (Ideal.Quotient.mk _), neg_pow, hQk, mul_zero, map_zero]
  obtain ⟨w, hw⟩ := Ideal.mem_span_singleton.1 hmem
  exact ⟨w, hw⟩

end PowerDivisibleByExpand
end Hzk
end G
end PadicSections
