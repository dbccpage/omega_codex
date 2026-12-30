import Mathlib

namespace PadicSections
namespace G

theorem card_le_card_mul_card_torsion {A B : Type} [AddCommGroup A] [AddCommGroup B] [Finite A] [Finite B]
    (φ : B →+ A) (m : ℕ) (hφ : ∀ x : A, ∃ y : B, φ y = m • x) (T : AddSubgroup A)
    (hT : ∀ x : A, m • x = 0 → x ∈ T) : Nat.card A ≤ Nat.card B * Nat.card T := by
  let μ : A →+ A :=
    { toFun := fun x => m • x, map_zero' := smul_zero m, map_add' := fun x y => smul_add m x y }
  have h1 : Nat.card A = Nat.card (A ⧸ μ.ker) * Nat.card μ.ker :=
    AddSubgroup.card_eq_card_quotient_mul_card_addSubgroup μ.ker
  have h2 : Nat.card (A ⧸ μ.ker) = Nat.card μ.range :=
    Nat.card_congr (QuotientAddGroup.quotientKerEquivRange μ).toEquiv
  have h3 : Nat.card μ.range ≤ Nat.card B := by
    have hle : μ.range ≤ φ.range := by
      rintro _ ⟨x, rfl⟩
      obtain ⟨y, hy⟩ := hφ x
      exact ⟨y, hy⟩
    calc Nat.card μ.range ≤ Nat.card φ.range := AddSubgroup.card_le_of_le hle
      _ ≤ Nat.card B := by
        exact Nat.card_le_card_of_surjective φ.rangeRestrict φ.rangeRestrict_surjective
  have h4 : Nat.card μ.ker ≤ Nat.card T := AddSubgroup.card_le_of_le fun x hx => hT x hx
  rw [h1, h2]
  exact Nat.mul_le_mul h3 h4

theorem torsion_prime_smul_eq_zero_of_pow_smul_of_prime_smul {A : Type} [AddCommGroup A] (l r c : ℕ) (hl : l.Prime) (hr : r.Prime)
    (x : A) (hc : l ^ c • x = 0) (hrx : r • x = 0) : l • x = 0 := by
  by_cases he : r = l
  · rw [← he]; exact hrx
  · have hco : Nat.Coprime r (l ^ c) := Nat.Coprime.pow_right c ((Nat.coprime_primes hr hl).2 he)
    have d1 : addOrderOf x ∣ r := addOrderOf_dvd_of_nsmul_eq_zero hrx
    have d2 : addOrderOf x ∣ l ^ c := addOrderOf_dvd_of_nsmul_eq_zero hc
    have h1 : addOrderOf x = 1 := by
      have hg := Nat.dvd_gcd d1 d2
      rw [Nat.Coprime.gcd_eq_one hco] at hg
      exact Nat.dvd_one.mp hg
    rw [AddMonoid.addOrderOf_eq_one_iff] at h1
    rw [h1, smul_zero]

end G
end PadicSections
