import Gln.AnabelianGeometry.Foundations.Algebra.PsiOperator.FrobeniusOnPowers

noncomputable section

namespace PadicSections
namespace G
namespace Hzk
namespace PolynomialExpandPowCard

open FrobeniusLevelData Polynomial

variable {X : FrobeniusLevelData}

theorem expand_pow_card (hX : X.IsFrobeniusLevelData) (n : ℕ) (f : Polynomial X.k) :
    expand X.k (X.q ^ n) f = f ^ (X.q ^ n) := by
  have := PAdicIdealPowers.finite_residue_field hX
  let _ : Fintype X.k := Fintype.ofFinite X.k
  have hq : X.q = Fintype.card X.k := Nat.card_eq_fintype_card
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, expand_mul, hq, FiniteField.expand_card, ← hq, map_pow, ih, ← pow_mul]

theorem key (hX : X.IsFrobeniusLevelData) (P : Polynomial X.Wk) (n m : ℕ) :
    ∃ w : Polynomial X.Wk, (expand X.Wk (X.q ^ n) P) ^ (m + X.κ) = P ^ m * w := by
  set Q := expand X.Wk (X.q ^ n) P - P ^ (X.q ^ n) with hQ
  have hQm : Q ∈ Ideal.map C (IsLocalRing.maximalIdeal X.Wk) := by
    rw [Ideal.mem_map_C_iff]
    intro i
    rw [← IsLocalRing.residue_eq_zero_iff, ← Polynomial.coeff_map]
    have : Q.map (IsLocalRing.residue X.Wk) = 0 := by
      rw [hQ, Polynomial.map_sub, Polynomial.map_expand, Polynomial.map_pow,
        expand_pow_card hX, sub_self]
    rw [this, coeff_zero]
  have hQk : Q ^ X.κ = 0 := by
    have h1 := Ideal.pow_mem_pow hQm X.κ
    rw [← Ideal.map_pow, PAdicIdealPowers.maxI hX, Ideal.span_singleton_pow, PAdicIdealPowers.pk_pow_kappa_eq_zero hX,
      Ideal.span_singleton_eq_bot.2 rfl, Ideal.map_bot] at h1
    exact (Submodule.mem_bot _).1 h1
  have hmem : (expand X.Wk (X.q ^ n) P) ^ (m + X.κ) ∈ Ideal.span {P ^ m} := by
    rw [← Ideal.Quotient.eq_zero_iff_mem, map_pow]
    have e : expand X.Wk (X.q ^ n) P = P ^ (X.q ^ n) + Q := by rw [hQ]; ring
    rw [e, map_add]
    refine (Commute.all _ _).add_pow_eq_zero_of_add_le_succ_of_pow_eq_zero (m := m) (n := X.κ)
      ?_ ?_ (by omega)
    · rw [← map_pow, Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton, ← pow_mul]
      exact pow_dvd_pow _ (Nat.le_mul_of_pos_left m (Nat.one_le_pow _ _
        (Nat.pos_of_ne_zero (NeZero.ne _))))
    · rw [← map_pow, hQk, map_zero]
  obtain ⟨w, hw⟩ := Ideal.mem_span_singleton.1 hmem
  exact ⟨w, hw⟩

end PolynomialExpandPowCard
end Hzk
end G
end PadicSections
