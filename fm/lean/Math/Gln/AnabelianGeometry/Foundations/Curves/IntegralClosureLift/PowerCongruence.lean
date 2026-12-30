import Gln.AnabelianGeometry.Foundations.Curves.IntegralClosureLift.Defs

noncomputable section

namespace PadicSections
namespace G
namespace Hzk
namespace PowerCongruenceModPrime

open FrobeniusLevelData

variable {X : FrobeniusLevelData}

theorem pIdeal_pow_eq_bot (hX : X.IsFrobeniusLevelData) : X.pA ^ X.κ = ⊥ := by
  obtain ⟨-, -, hpk, -⟩ := hX
  unfold FrobeniusLevelData.pA
  rw [Ideal.span_singleton_pow, ← map_pow, hpk, map_zero, Ideal.span_singleton_eq_bot]

theorem isNilpotent_of_mem_pIdeal (hX : X.IsFrobeniusLevelData) {n : X.A} (hn : n ∈ X.pA) : IsNilpotent n := by
  refine ⟨X.κ, ?_⟩
  have := Ideal.pow_mem_pow hn X.κ
  rw [pIdeal_pow_eq_bot hX] at this
  simpa using this

theorem natCast_p_mem_pIdeal (hX : X.IsFrobeniusLevelData) : (X.p : X.A) ∈ X.pA := by
  obtain ⟨-, hmax, -, -, hchar, -⟩ := hX
  have h0 : IsLocalRing.residue X.Wk (X.p : X.Wk) = 0 := by
    rw [map_natCast]; exact CharP.cast_eq_zero X.k X.p
  rw [IsLocalRing.residue_eq_zero_iff, hmax, Ideal.mem_span_singleton] at h0
  obtain ⟨c, hc⟩ := h0
  have : (X.p : X.A) = algebraMap X.Wk X.A X.pk * algebraMap X.Wk X.A c := by
    rw [← map_mul, ← hc, map_natCast]
  rw [this]
  exact Ideal.mul_mem_right _ _ (Ideal.subset_span rfl)

theorem pow_sub_pow_mem_ideal_pow_succ {R : Type*} [CommRing R] (I : Ideal R) (p : ℕ) (hI : (p : R) ∈ I)
    {x y : R} (n : ℕ) (h : x - y ∈ I ^ (n + 1)) : x ^ p - y ^ p ∈ I ^ (n + 2) := by
  rw [← geom_sum₂_mul]
  have hxy : Ideal.Quotient.mk I x = Ideal.Quotient.mk I y := by
    rw [Ideal.Quotient.eq]
    exact Ideal.pow_le_self (Nat.succ_ne_zero n) h
  have hs : (∑ i ∈ Finset.range p, x ^ i * y ^ (p - 1 - i)) ∈ I := by
    rw [← Ideal.Quotient.eq_zero_iff_mem, map_sum]
    have : ∀ i ∈ Finset.range p, Ideal.Quotient.mk I (x ^ i * y ^ (p - 1 - i)) =
        Ideal.Quotient.mk I (y ^ (p - 1)) := by
      intro i hi
      rw [map_mul, map_pow, map_pow, hxy, ← map_pow, ← map_pow, ← map_mul, ← pow_add]
      congr 2
      have := Finset.mem_range.1 hi
      omega
    rw [Finset.sum_congr rfl this, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
      ← map_natCast (Ideal.Quotient.mk I), ← map_mul, Ideal.Quotient.eq_zero_iff_mem]
    exact Ideal.mul_mem_right _ _ hI
  rw [pow_succ' I (n + 1)]
  exact Ideal.mul_mem_mul hs h

theorem pow_pow_sub_mem_ideal_pow_succ {R : Type*} [CommRing R] (I : Ideal R) (p : ℕ) (hI : (p : R) ∈ I)
    {x y : R} (h : x - y ∈ I) : ∀ n : ℕ, x ^ (p ^ n) - y ^ (p ^ n) ∈ I ^ (n + 1)
  | 0 => by simpa using h
  | n + 1 => by
    rw [show p ^ (n + 1) = p ^ n * p from pow_succ p n, pow_mul, pow_mul]
    exact pow_sub_pow_mem_ideal_pow_succ I p hI n (pow_pow_sub_mem_ideal_pow_succ I p hI h n)

theorem exists_q_eq_p_pow (hX : X.IsFrobeniusLevelData) : ∃ f : ℕ, 1 ≤ f ∧ X.q = X.p ^ f := by
  obtain ⟨-, -, -, hfin, hchar, -⟩ := hX
  letI := Fintype.ofFinite X.k
  have := hchar
  obtain ⟨n, -, hn⟩ := FiniteField.card X.k X.p
  refine ⟨n, n.2, ?_⟩
  rw [FrobeniusLevelData.q, Nat.card_eq_fintype_card, hn]

theorem pow_q_pow_congr_of_sub_mem_pIdeal (hX : X.IsFrobeniusLevelData) {a a' : X.A} (h : a - a' ∈ X.pA) :
    a ^ (X.q ^ (X.κ - 1)) = a' ^ (X.q ^ (X.κ - 1)) := by
  obtain ⟨f, hf, hq⟩ := exists_q_eq_p_pow hX
  have hκ : 1 ≤ X.κ := hX.1
  rw [hq, ← pow_mul]
  have h1 := pow_pow_sub_mem_ideal_pow_succ X.pA X.p (natCast_p_mem_pIdeal hX) h (f * (X.κ - 1))
  have h2 : X.pA ^ (f * (X.κ - 1) + 1) ≤ X.pA ^ X.κ := Ideal.pow_le_pow_right (by
    have : X.κ - 1 ≤ f * (X.κ - 1) := Nat.le_mul_of_pos_left _ hf
    omega)
  rw [pIdeal_pow_eq_bot hX] at h2
  have := h2 h1
  rw [Ideal.mem_bot, sub_eq_zero] at this
  exact this

theorem one_le_q_pow_kappa_sub_one (hX : X.IsFrobeniusLevelData) : 1 ≤ X.q ^ (X.κ - 1) := by
  obtain ⟨f, -, hq⟩ := exists_q_eq_p_pow hX
  have : 0 < X.p := hX.2.2.2.2.2.1.pos
  rw [hq]; exact Nat.one_le_pow _ _ (pow_pos this _)

end PowerCongruenceModPrime
end Hzk
end G
end PadicSections
