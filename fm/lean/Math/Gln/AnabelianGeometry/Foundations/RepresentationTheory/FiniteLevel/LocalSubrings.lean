import Mathlib

noncomputable section

namespace PadicSections
namespace G
namespace Hzk

variable {p : ℕ} [Fact p.Prime]

def IsLocalIntegralPadicSubring (R : Subring (PadicAlgCl p)) : Prop :=
  (∀ x : R, ‖(x : PadicAlgCl p)‖ ≤ 1) ∧ ∀ x : R, IsUnit x ∨ (p : R) ∣ x

theorem norm_p_padicAlgCl_pos_and_lt_one : 0 < ‖(p : PadicAlgCl p)‖ ∧ ‖(p : PadicAlgCl p)‖ < 1 := by
  have : ((p : ℚ_[p]) : PadicAlgCl p) = (p : PadicAlgCl p) := map_natCast _ _
  rw [← this, PadicAlgCl.norm_extends]
  refine ⟨?_, Padic.norm_p_lt_one⟩
  rw [norm_pos_iff]
  exact_mod_cast (Fact.out : p.Prime).ne_zero

theorem norm_eq_one_of_isUnit_localIntegral {R : Subring (PadicAlgCl p)} (hR : IsLocalIntegralPadicSubring R) (u : R) (hu : IsUnit u) :
    ‖(u : PadicAlgCl p)‖ = 1 := by
  obtain ⟨v, rfl⟩ := hu
  have h1 := hR.1 (v : R)
  have h2 := hR.1 ((v⁻¹ : Rˣ) : R)
  have h3 : ((v : R) : PadicAlgCl p) * (((v⁻¹ : Rˣ) : R) : PadicAlgCl p) = 1 := by
    rw [← Subring.coe_mul, Units.mul_inv, Subring.coe_one]
  have h4 := congrArg norm h3
  rw [norm_mul, norm_one] at h4
  have h5 := mul_le_mul_of_nonneg_left h2 (norm_nonneg ((v : R) : PadicAlgCl p))
  linarith

theorem norm_le_of_p_pow_dvd_localIntegral {R : Subring (PadicAlgCl p)} (hR : IsLocalIntegralPadicSubring R) (κ : ℕ) (x : R)
    (h : (p : R) ^ κ ∣ x) : ‖(x : PadicAlgCl p)‖ ≤ ‖(p : PadicAlgCl p)‖ ^ κ := by
  obtain ⟨y, rfl⟩ := h
  rw [Subring.coe_mul, norm_mul, Subring.coe_pow, norm_pow, Subring.coe_natCast]
  have := hR.1 y
  have h0 : 0 ≤ ‖(p : PadicAlgCl p)‖ ^ κ := by positivity
  nlinarith

theorem exists_p_pow_dvd_and_norm_eq {R : Subring (PadicAlgCl p)} (hR : IsLocalIntegralPadicSubring R) (x : R) (hx : x ≠ 0) :
    ∃ m : ℕ, (p : R) ^ m ∣ x ∧ ‖(x : PadicAlgCl p)‖ = ‖(p : PadicAlgCl p)‖ ^ m := by
  have hex : ∃ m, ¬ (p : R) ^ (m + 1) ∣ x := by
    by_contra hc
    push Not at hc
    apply hx
    have hx0 : ‖(x : PadicAlgCl p)‖ = 0 := by
      apply le_antisymm _ (norm_nonneg _)
      obtain ⟨h0, h1⟩ := norm_p_padicAlgCl_pos_and_lt_one (p := p)
      apply le_of_forall_pos_le_add
      intro ε hε
      obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one hε h1
      have := norm_le_of_p_pow_dvd_localIntegral hR (n + 1) x (hc n)
      have : ‖(p : PadicAlgCl p)‖ ^ (n + 1) ≤ ‖(p : PadicAlgCl p)‖ ^ n :=
        pow_le_pow_of_le_one h0.le h1.le (Nat.le_succ n)
      linarith
    have : (x : PadicAlgCl p) = 0 := norm_eq_zero.mp hx0
    exact Subtype.ext this
  classical
  let m := Nat.find hex
  have hm : ¬ (p : R) ^ (m + 1) ∣ x := Nat.find_spec hex
  have hdm : (p : R) ^ m ∣ x := by
    rcases Nat.eq_zero_or_pos m with h0 | h0
    · rw [h0, pow_zero]; exact one_dvd _
    · have := Nat.find_min hex (Nat.sub_lt h0 Nat.one_pos)
      push Not at this
      rwa [Nat.sub_add_cancel h0] at this
  obtain ⟨y, hy⟩ := hdm
  refine ⟨m, ⟨y, hy⟩, ?_⟩
  have hyu : IsUnit y := by
    rcases hR.2 y with h | ⟨z, hz⟩
    · exact h
    · exact absurd ⟨z, by rw [hy, hz, pow_succ]; ring⟩ hm
  rw [hy, Subring.coe_mul, norm_mul, norm_eq_one_of_isUnit_localIntegral hR y hyu, Subring.coe_pow, norm_pow,
    Subring.coe_natCast, mul_one]

theorem p_pow_dvd_iff_norm_le_localIntegral {R : Subring (PadicAlgCl p)} (hR : IsLocalIntegralPadicSubring R) (κ : ℕ) (x : R) :
    (p : R) ^ κ ∣ x ↔ ‖(x : PadicAlgCl p)‖ ≤ ‖(p : PadicAlgCl p)‖ ^ κ := by
  refine ⟨norm_le_of_p_pow_dvd_localIntegral hR κ x, fun h => ?_⟩
  by_cases hx : x = 0
  · rw [hx]; exact dvd_zero _
  obtain ⟨m, hm, hn⟩ := exists_p_pow_dvd_and_norm_eq hR x hx
  obtain ⟨h0, h1⟩ := norm_p_padicAlgCl_pos_and_lt_one (p := p)
  have : κ ≤ m := by
    by_contra hc
    push Not at hc
    rw [hn] at h
    have := pow_lt_pow_right_of_lt_one₀ h0 h1 hc
    linarith
  exact (pow_dvd_pow _ this).trans hm

theorem dvd_iff_lt {R : Subring (PadicAlgCl p)} (hR : IsLocalIntegralPadicSubring R) (κ : ℕ) (x : R) :
    (p : R) ^ (κ + 1) ∣ x ↔ ‖(x : PadicAlgCl p)‖ < ‖(p : PadicAlgCl p)‖ ^ κ := by
  obtain ⟨h0, h1⟩ := norm_p_padicAlgCl_pos_and_lt_one (p := p)
  refine ⟨fun h => lt_of_le_of_lt ((p_pow_dvd_iff_norm_le_localIntegral hR _ x).1 h)
    (pow_lt_pow_right_of_lt_one₀ h0 h1 (by omega : κ < κ + 1)), fun h => ?_⟩
  by_cases hx : x = 0
  · rw [hx]; exact dvd_zero _
  obtain ⟨m, hm, hn⟩ := exists_p_pow_dvd_and_norm_eq hR x hx
  have : κ + 1 ≤ m := by
    by_contra hc
    push Not at hc
    rw [hn] at h
    have := pow_le_pow_of_le_one h0.le h1.le (Nat.lt_succ_iff.mp hc)
    linarith
  exact (pow_dvd_pow _ this).trans hm

theorem isClosed_setOf_p_pow_dvd {R : Subring (PadicAlgCl p)} (hR : IsLocalIntegralPadicSubring R) (κ : ℕ) :
    IsClosed {x : R | (p : R) ^ κ ∣ x} := by
  have : {x : R | (p : R) ^ κ ∣ x} = (fun x : R => ‖(x : PadicAlgCl p)‖) ⁻¹' Set.Iic (‖(p : PadicAlgCl p)‖ ^ κ) := by
    ext x; exact p_pow_dvd_iff_norm_le_localIntegral hR κ x
  rw [this]
  exact isClosed_Iic.preimage (continuous_norm.comp continuous_subtype_val)

theorem isOpen_setOf_p_pow_dvd {R : Subring (PadicAlgCl p)} (hR : IsLocalIntegralPadicSubring R) (κ : ℕ) :
    IsOpen {x : R | (p : R) ^ κ ∣ x} := by
  rcases κ with _ | κ
  · simp
  have : {x : R | (p : R) ^ (κ + 1) ∣ x} = (fun x : R => ‖(x : PadicAlgCl p)‖) ⁻¹' Set.Iio (‖(p : PadicAlgCl p)‖ ^ κ) := by
    ext x; exact dvd_iff_lt hR κ x
  rw [this]
  exact isOpen_Iio.preimage (continuous_norm.comp continuous_subtype_val)

theorem eq_zero_of_forall_p_pow_dvd_localIntegral {R : Subring (PadicAlgCl p)} (hR : IsLocalIntegralPadicSubring R) (x : R)
    (h : ∀ κ, (p : R) ^ κ ∣ x) : x = 0 := by
  by_contra hx
  obtain ⟨m, -, hn⟩ := exists_p_pow_dvd_and_norm_eq hR x hx
  have := norm_le_of_p_pow_dvd_localIntegral hR (m + 1) x (h (m + 1))
  obtain ⟨h0, h1⟩ := norm_p_padicAlgCl_pos_and_lt_one (p := p)
  rw [hn] at this
  have := pow_lt_pow_right_of_lt_one₀ h0 h1 (by omega : m < m + 1)
  linarith

end Hzk
end G
end PadicSections
