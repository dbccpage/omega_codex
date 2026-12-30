import Mathlib

namespace PadicSections
namespace G
namespace GreenBrauerCharacters

theorem pow_eq_pow_mod_of_pow_eq_one {G : Type} [Group G] (a : G) (M n : ℕ) (h : a ^ M = 1) :
    a ^ n = a ^ (n % M) := by
  conv_lhs => rw [← Nat.div_add_mod n M, pow_add, pow_mul, h, one_pow, one_mul]

theorem exists_primary_decomposition_exponents (G : Type) [Group G] [Finite G] (q : ℕ) (hq : q.Prime) :
    ∃ (k M e f : ℕ), q ^ k * M = Nat.card G ∧ Nat.Coprime q M ∧
      (∀ a : G, a ^ M = 1 → a ^ e = a) ∧ (∀ b : G, b ^ (q ^ k) = 1 → b ^ e = 1) ∧
      (∀ y : G, (y ^ e) ^ M = 1) ∧ (∀ y : G, (y ^ f) ^ (q ^ k) = 1) ∧
      (∀ y : G, y ^ e * y ^ f = y) := by
  set N := Nat.card G with hNdef
  have hN : N ≠ 0 := Nat.card_pos.ne'
  refine ⟨N.factorization q, N / q ^ N.factorization q, ?_⟩
  set k := N.factorization q
  set M := N / q ^ k
  have hKM : q ^ k * M = N := Nat.ordProj_mul_ordCompl_eq_self N q
  have hcq : Nat.Coprime q M := Nat.coprime_ordCompl hq hN
  have hc : Nat.Coprime (q ^ k) M := Nat.Coprime.pow_left _ hcq
  obtain ⟨e, he1, he2⟩ := Nat.chineseRemainder hc 0 1
  obtain ⟨f, hf1, hf2⟩ := Nat.chineseRemainder hc 1 0
  have hyN : ∀ y : G, y ^ N = 1 := fun y => pow_card_eq_one'
  refine ⟨e, f, hKM, hcq, ?_, ?_, ?_, ?_, ?_⟩
  · intro a ha
    have h1 : e % M = 1 % M := he2
    calc a ^ e = a ^ (e % M) := pow_eq_pow_mod_of_pow_eq_one a M e ha
      _ = a ^ (1 % M) := by rw [h1]
      _ = a ^ 1 := (pow_eq_pow_mod_of_pow_eq_one a M 1 ha).symm
      _ = a := pow_one a
  · intro b hb
    have h1 : e % (q ^ k) = 0 % (q ^ k) := he1
    rw [pow_eq_pow_mod_of_pow_eq_one b _ e hb, h1, Nat.zero_mod, pow_zero]
  · intro y
    have hd : q ^ k ∣ e := (Nat.modEq_zero_iff_dvd).1 he1
    obtain ⟨t, ht⟩ := hd
    rw [← pow_mul, ht, show q ^ k * t * M = N * t by rw [← hKM]; ring, pow_mul, hyN, one_pow]
  · intro y
    have hd : M ∣ f := (Nat.modEq_zero_iff_dvd).1 hf2
    obtain ⟨t, ht⟩ := hd
    rw [← pow_mul, ht, show M * t * q ^ k = N * t by rw [← hKM]; ring, pow_mul, hyN, one_pow]
  · intro y
    have h1 : e + f ≡ 0 + 1 [MOD q ^ k] := Nat.ModEq.add he1 hf1
    have h2 : e + f ≡ 1 + 0 [MOD M] := Nat.ModEq.add he2 hf2
    have h3 : e + f ≡ 1 [MOD q ^ k * M] :=
      (Nat.modEq_and_modEq_iff_modEq_mul hc).1 ⟨by simpa using h1, by simpa using h2⟩
    rw [hKM] at h3
    rw [← pow_add]
    calc y ^ (e + f) = y ^ ((e + f) % N) := pow_eq_pow_mod_of_pow_eq_one y N _ (hyN y)
      _ = y ^ (1 % N) := by rw [h3]
      _ = y ^ 1 := (pow_eq_pow_mod_of_pow_eq_one y N 1 (hyN y)).symm
      _ = y := pow_one y

end GreenBrauerCharacters
end G
end PadicSections
