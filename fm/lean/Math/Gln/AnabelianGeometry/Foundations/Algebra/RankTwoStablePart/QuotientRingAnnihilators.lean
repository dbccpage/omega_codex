import Gln.AnabelianGeometry.Foundations.Algebra.FrobeniusModels.Defs

noncomputable section

namespace PadicSections
namespace G
namespace Hzk

open TruncatedWittModel

variable {W : Type} [CommRing W] [IsDomain W] {p : W}

theorem exists_eq_pow_sub_mul_of_pow_mul_eq_zero (hp : p ≠ 0) (κ j : ℕ) (hj : j ≤ κ) (r : PowerQuotientRing W p κ)
    (h : (Ideal.Quotient.mk _ (p ^ j) : PowerQuotientRing W p κ) * r = 0) :
    ∃ s : PowerQuotientRing W p κ, r = Ideal.Quotient.mk _ (p ^ (κ - j)) * s := by
  obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective r
  rw [← map_mul, Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton] at h
  obtain ⟨t, ht⟩ := h
  refine ⟨Ideal.Quotient.mk _ t, ?_⟩
  rw [← map_mul]
  congr 1
  have hpj : p ^ j ≠ 0 := pow_ne_zero _ hp
  apply mul_left_cancel₀ hpj
  rw [ht, ← mul_assoc, ← pow_add, Nat.add_sub_cancel' hj]

variable (hnu : ¬ IsUnit p) (hdv : ∀ x : W, IsUnit x ∨ p ∣ x)
include hnu hdv

theorem isLocalRing_base : IsLocalRing W := by
  refine IsLocalRing.of_nonunits_add ?_
  intro a b ha hb
  rcases hdv a with h | ⟨a', rfl⟩
  · exact absurd h ha
  rcases hdv b with h | ⟨b', rfl⟩
  · exact absurd h hb
  rw [← mul_add]
  intro hu
  exact hnu (isUnit_of_mul_isUnit_left hu)

theorem span_singleton_prime_isMaximal : (Ideal.span {p}).IsMaximal := by
  have := isLocalRing_base hnu hdv
  have : Ideal.span {p} = IsLocalRing.maximalIdeal W := by
    apply le_antisymm
    · rw [Ideal.span_le, Set.singleton_subset_iff]; exact hnu
    · intro x hx
      rcases hdv x with h | h
      · exact absurd h hx
      · exact Ideal.mem_span_singleton.mpr h
  rw [this]; exact IsLocalRing.maximalIdeal.isMaximal W

theorem isLocalRing_quotient_pow (κ : ℕ) (hκ : 1 ≤ κ) : IsLocalRing (PowerQuotientRing W p κ) := by
  have := isLocalRing_base hnu hdv
  have hne : Ideal.span {p ^ κ} ≠ ⊤ := by
    rw [Ne, Ideal.span_singleton_eq_top]
    intro h
    apply hnu
    obtain ⟨k, rfl⟩ : ∃ k, κ = k + 1 := ⟨κ - 1, by omega⟩
    rw [pow_succ] at h
    exact isUnit_of_mul_isUnit_right h
  haveI : Nontrivial (PowerQuotientRing W p κ) := Ideal.Quotient.nontrivial_iff.mpr hne
  exact IsLocalRing.of_surjective' (Ideal.Quotient.mk _) Ideal.Quotient.mk_surjective

theorem isField_quotient_pow_one : IsField (PowerQuotientRing W p 1) := by
  have := span_singleton_prime_isMaximal hnu hdv
  exact (Ideal.Quotient.maximal_ideal_iff_isField_quotient (Ideal.span {p ^ 1})).mp (by rw [pow_one]; exact this)

end Hzk
end G
end PadicSections
