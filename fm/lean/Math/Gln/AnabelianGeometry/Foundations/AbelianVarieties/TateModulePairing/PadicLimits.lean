import Mathlib

noncomputable section

open Classical

namespace PadicSections
namespace G
namespace PadicSpanTelescoping

variable {l : ℕ} [hl : Fact l.Prime]

theorem span_eq (m : ℕ) : ((IsLocalRing.maximalIdeal ℤ_[l]) ^ m • ⊤ : Submodule ℤ_[l] ℤ_[l]) =
    Ideal.span {(l : ℤ_[l]) ^ m} := by
  rw [PadicInt.maximalIdeal_eq_span_p, Ideal.span_singleton_pow, Ideal.smul_eq_mul]
  exact Ideal.mul_top _

theorem pow_dvd_sub_of_telescoping (k : ℕ → ℤ) (hk : ∀ j, (l : ℤ) ^ j ∣ k (j + 1) - k j) (m d : ℕ) :
    (l : ℤ) ^ m ∣ k (m + d) - k m := by
  induction d with
  | zero => simp
  | succ d ih =>
    have h2 : (l : ℤ) ^ m ∣ k (m + d + 1) - k (m + d) :=
      (pow_dvd_pow _ (Nat.le_add_right m d)).trans (hk (m + d))
    have : k (m + (d + 1)) - k m = (k (m + d + 1) - k (m + d)) + (k (m + d) - k m) := by
      rw [← add_assoc]; ring
    rw [this]
    exact dvd_add h2 ih

theorem padicInt_exists_limit_of_int_compatible (k : ℕ → ℤ) (hk : ∀ j, (l : ℤ) ^ j ∣ k (j + 1) - k j) :
    ∃ x : ℤ_[l], ∀ j, x - (k j : ℤ_[l]) ∈ Ideal.span {(l : ℤ_[l]) ^ j} := by
  have hpre : IsPrecomplete (IsLocalRing.maximalIdeal ℤ_[l]) ℤ_[l] := inferInstance
  obtain ⟨L, hL⟩ := hpre.prec (f := fun j => (k j : ℤ_[l])) (by
    intro m n hmn
    rw [SModEq.sub_mem, span_eq]
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hmn
    obtain ⟨c, hc⟩ := pow_dvd_sub_of_telescoping k hk m d
    refine Ideal.mem_span_singleton.2 ⟨-(c : ℤ_[l]), ?_⟩
    have := congrArg (fun z : ℤ => (z : ℤ_[l])) hc
    push_cast at this
    linear_combination -this)
  refine ⟨L, fun j => ?_⟩
  have := hL j
  rw [SModEq.sub_mem, span_eq] at this
  have h2 := (Ideal.neg_mem_iff _).2 this
  simpa using h2

theorem eq_zero_of_all (x : ℤ_[l]) (h : ∀ j, x ∈ Ideal.span {(l : ℤ_[l]) ^ j}) : x = 0 := by
  by_contra hx
  have := (PadicInt.mem_span_pow_iff_le_valuation x hx (x.valuation + 1)).1 (h _)
  omega

theorem int_mem_span (z : ℤ) (j : ℕ) (h : (l : ℤ) ^ j ∣ z) :
    (z : ℤ_[l]) ∈ Ideal.span {(l : ℤ_[l]) ^ j} := by
  obtain ⟨c, rfl⟩ := h
  refine Ideal.mem_span_singleton.2 ⟨(c : ℤ_[l]), ?_⟩
  push_cast
  ring

end PadicSpanTelescoping
end G
end PadicSections
