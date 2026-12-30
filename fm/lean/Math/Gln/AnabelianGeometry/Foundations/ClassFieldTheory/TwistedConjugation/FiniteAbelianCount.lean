import Mathlib

namespace PadicSections
namespace G

theorem exists_map_eq_pow_of_card_ker_le {X : Type} [CommGroup X] [Finite X] (T : X →* X) (r c C : ℕ)
    (hr : r.Prime) (hC : Nat.card T.ker ≤ C) (hx : ∀ g : X, g ^ (r ^ c) = 1) (g : X) :
    ∃ y : X, T y = g ^ (r ^ C) := by
  have h1 := Subgroup.card_eq_card_quotient_mul_card_subgroup T.range
  have h2 := Subgroup.card_eq_card_quotient_mul_card_subgroup T.ker
  have h3 : Nat.card T.range = Nat.card (X ⧸ T.ker) :=
    Nat.card_congr (QuotientGroup.quotientKerEquivRange T).toEquiv.symm
  have hpos : 0 < Nat.card T.range := Nat.card_pos
  have hcard : Nat.card (X ⧸ T.range) = Nat.card T.ker := by
    rw [h3] at h1
    have : Nat.card (X ⧸ T.range) * Nat.card (X ⧸ T.ker) = Nat.card T.ker * Nat.card (X ⧸ T.ker) := by
      rw [← h1, mul_comm, ← h2]
    rw [h3] at hpos
    exact Nat.eq_of_mul_eq_mul_right hpos this
  set q : X ⧸ T.range := (g : X ⧸ T.range) with hq
  have hq1 : q ^ (r ^ c) = 1 := by
    rw [hq, ← QuotientGroup.mk_pow, hx g]; rfl
  obtain ⟨i, hi, hoi⟩ := (Nat.dvd_prime_pow hr).mp (orderOf_dvd_of_pow_eq_one hq1)
  have hdc : orderOf q ∣ Nat.card (X ⧸ T.range) := orderOf_dvd_natCard q
  have hQPositive : 0 < Nat.card (X ⧸ T.range) := Nat.card_pos
  have hle : r ^ i ≤ C := by
    rw [← hoi]; exact (Nat.le_of_dvd hQPositive hdc).trans (hcard ▸ hC)
  have hiC : i ≤ C := by
    have := Nat.lt_pow_self hr.one_lt (n := i)
    omega
  have hqC : q ^ (r ^ C) = 1 := by
    apply orderOf_dvd_iff_pow_eq_one.mp
    rw [hoi]; exact Nat.pow_dvd_pow r hiC
  have hmem : g ^ (r ^ C) ∈ T.range := by
    rw [← QuotientGroup.eq_one_iff]
    rw [QuotientGroup.mk_pow]; exact hqC
  obtain ⟨y, hy⟩ := hmem
  exact ⟨y, hy⟩

end G
end PadicSections
