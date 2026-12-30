import Mathlib

noncomputable section

namespace PadicSections
namespace G
namespace PrimaryPartCard

variable {G : Type*} [AddCommGroup G]

def prim (p : ℕ) (G : Type*) [AddCommGroup G] : AddSubgroup G where
  carrier := {x | ∃ n : ℕ, p ^ n • x = 0}
  zero_mem' := ⟨0, smul_zero _⟩
  add_mem' := by
    rintro x y ⟨a, ha⟩ ⟨b, hb⟩
    have h1 : p ^ (a + b) • x = 0 := by rw [pow_add, mul_comm, mul_smul, ha, smul_zero]
    have h2 : p ^ (a + b) • y = 0 := by rw [pow_add, mul_smul, hb, smul_zero]
    exact ⟨a + b, by rw [smul_add, h1, h2, add_zero]⟩
  neg_mem' := by
    rintro x ⟨n, hn⟩
    exact ⟨n, by rw [smul_neg, hn, neg_zero]⟩

theorem mem_prim (p : ℕ) (x : G) : x ∈ prim p G ↔ ∃ n : ℕ, p ^ n • x = 0 := Iff.rfl

theorem card_prim (p : ℕ) (hp : p.Prime) [Finite G] :
    Nat.card (prim p G) = p ^ (Nat.card G).factorization p := by
  have := Fact.mk hp
  have hP : ∀ {q : ℕ}, q.Prime → q ∣ Nat.card (prim p G) → q = p := by
    intro q hq hqd
    have := Fact.mk hq
    obtain ⟨y, hy⟩ := exists_prime_addOrderOf_dvd_card' q hqd
    obtain ⟨n, hn⟩ := y.2
    have h3 : addOrderOf y ∣ p ^ n :=
      addOrderOf_dvd_of_nsmul_eq_zero (Subtype.ext (by rw [AddSubgroup.coe_nsmul]; exact hn))
    rw [hy] at h3
    exact (Nat.prime_dvd_prime_iff_eq hq hp).1 (hq.dvd_of_dvd_pow h3)
  have hPpos : Nat.card (prim p G) ≠ 0 := Nat.card_pos.ne'
  have e1 := Nat.eq_prime_pow_of_unique_prime_dvd hPpos hP
  set k := (Nat.card (prim p G)).primeFactorsList.length
  have hQ : ¬ p ∣ Nat.card (G ⧸ prim p G) := by
    intro hd
    haveI : Finite (G ⧸ prim p G) := Finite.of_surjective _ QuotientAddGroup.mk_surjective
    obtain ⟨z, hz⟩ := exists_prime_addOrderOf_dvd_card' p hd
    obtain ⟨x, rfl⟩ := QuotientAddGroup.mk_surjective z
    have h1 : p • (x : G ⧸ prim p G) = 0 := by
      have h9 := addOrderOf_nsmul_eq_zero (x : G ⧸ prim p G)
      rwa [hz] at h9
    rw [← QuotientAddGroup.mk_nsmul, QuotientAddGroup.eq_zero_iff] at h1
    obtain ⟨n, hn⟩ := h1
    have hx : x ∈ prim p G := ⟨n + 1, by rw [pow_succ, mul_smul]; exact hn⟩
    have h2 : ((x : G ⧸ prim p G)) = 0 := (QuotientAddGroup.eq_zero_iff x).2 hx
    rw [h2, addOrderOf_zero] at hz
    exact hp.one_lt.ne hz
  have hG := AddSubgroup.card_eq_card_quotient_mul_card_addSubgroup (prim p G)
  have hG0 : Nat.card G ≠ 0 := Nat.card_pos.ne'
  have hQ0 : Nat.card (G ⧸ prim p G) ≠ 0 := by
    intro h0; rw [h0, zero_mul] at hG; exact hG0 hG
  have hk : (Nat.card (prim p G)).factorization p = k := by
    rw [e1, Nat.factorization_pow, Finsupp.smul_apply, hp.factorization_self, smul_eq_mul, mul_one]
  rw [hG, Nat.factorization_mul hQ0 hPpos, Finsupp.add_apply,
    Nat.factorization_eq_zero_of_not_dvd hQ, zero_add, hk]
  exact e1

end PrimaryPartCard
end G
end PadicSections
