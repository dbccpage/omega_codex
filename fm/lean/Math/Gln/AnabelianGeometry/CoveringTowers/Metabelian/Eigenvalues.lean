import Mathlib

set_option autoImplicit false

namespace MainClauses.AnabelianReciprocity.Tower.Metabelian

open Polynomial

theorem eq_one_of_spectrum_pow_sq {K ι : Type*} [Field K] [IsAlgClosed K] [CharZero K] [Fintype ι]
    [DecidableEq ι] [Nonempty ι] {p k : ℕ} (hp : p.Prime) (hι : 2 * Fintype.card ι + 2 < p)
    {U : Matrix ι ι K} (hU : U ^ p ^ k = 1)
    (h : ∀ a ∈ Finset.Icc 1 (Fintype.card ι + 1), spectrum K (U ^ a ^ 2) = spectrum K U) : U = 1 := by
  classical
  have one (z : K) (hz : z ∈ spectrum K U) : z = 1 := by
    by_contra hne
    have hpow : z ^ p ^ k = 1 := by simpa [hU] using spectrum.pow_mem_pow U (p ^ k) hz
    have hdvd : p ∣ orderOf z := by
      obtain ⟨_ | j, -, e⟩ := (Nat.dvd_prime_pow hp).1 (orderOf_dvd_of_pow_eq_one hpow)
      · exact (hne (orderOf_eq_one_iff.1 e)).elim
      · exact e ▸ dvd_pow_self p j.succ_ne_zero
    have hfin : IsOfFinOrder z := isOfFinOrder_iff_pow_eq_one.2 ⟨_, pow_pos hp.pos k, hpow⟩
    have := Finset.card_le_card_of_injOn (s := Finset.Icc 1 (Fintype.card ι + 1))
      (t := U.charpoly.roots.toFinset) (fun a => z ^ a ^ 2)
      (fun a ha => Multiset.mem_toFinset.2 <| (mem_roots U.charpoly_monic.ne_zero).2 <|
        Matrix.mem_spectrum_iff_isRoot_charpoly.1 (h a ha ▸ spectrum.pow_mem_pow U _ hz))
      fun a ha b hb e => by
        have := ((hfin.pow_eq_pow_iff_modEq.1 e).of_dvd hdvd).dvd
        rw [Nat.cast_pow, Nat.cast_pow, sq_sub_sq] at this
        rw [Finset.mem_coe, Finset.mem_Icc] at ha hb
        rcases (Nat.prime_iff_prime_int.1 hp).dvd_or_dvd this with h | h <;>
          have := Int.eq_zero_of_dvd_of_natAbs_lt_natAbs h (by omega) <;> omega
    have := this.trans ((Multiset.toFinset_card_le _).trans (card_roots' _))
    simp at this
  have unit : IsUnit (aeval U (∑ i ∈ Finset.range (p ^ k), X ^ i : K[X])) := by
    rw [← spectrum.zero_notMem_iff K, spectrum.map_polynomial_aeval_of_nonempty _ _
      (spectrum.nonempty_of_isAlgClosed_of_finiteDimensional K U)]
    rintro ⟨z, hz, e⟩
    simp [one z hz, hp.ne_zero] at e
  rw [← sub_eq_zero, ← unit.mul_right_eq_zero]
  simp [geom_sum_mul, hU]

end MainClauses.AnabelianReciprocity.Tower.Metabelian
