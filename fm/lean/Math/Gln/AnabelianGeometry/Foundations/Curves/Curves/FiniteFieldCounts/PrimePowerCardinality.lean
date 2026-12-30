import Mathlib

namespace PadicSections
namespace K

theorem card_prime_torsion_eq_pow (A : Type) [AddCommGroup A] (l : ℕ) (hl : l.Prime)
    (hf : {x : A | l • x = 0}.Finite) : ∃ k : ℕ, Nat.card {x : A | l • x = 0} = l ^ k := by
  let G : AddSubgroup A :=
    { carrier := {x | l • x = 0}
      zero_mem' := by simp
      add_mem' := fun {a b} ha hb => by simp_all
      neg_mem' := fun {a} ha => by simp_all }
  have hG : Nat.card G = Nat.card {x : A | l • x = 0} := rfl
  have : Finite G := hf.to_subtype
  let _ : Fintype G := Fintype.ofFinite G
  have h0 : Nat.card G ≠ 0 := Nat.card_pos.ne'
  refine ⟨(Nat.card G).primeFactorsList.length, ?_⟩
  rw [← hG]
  refine Nat.eq_prime_pow_of_unique_prime_dvd h0 ?_
  intro d hd hdvd
  have : Fact d.Prime := ⟨hd⟩
  rw [Nat.card_eq_fintype_card] at hdvd
  obtain ⟨x, hx⟩ := exists_prime_addOrderOf_dvd_card d hdvd
  have hx0 : l • x = 0 := Subtype.ext (by rw [AddSubgroup.coe_nsmul]; exact x.2)
  have h := addOrderOf_dvd_of_nsmul_eq_zero hx0
  rw [hx] at h
  exact (Nat.prime_dvd_prime_iff_eq hd hl).mp h

end K
end PadicSections
