import Mathlib
noncomputable section
open Classical
namespace PadicSections.G.PadicUnitBallPreimage

theorem lt_one_iff {F : Type} [Field F] (A : ValuationSubring F) (x : F) (hx : x ≠ 0) :
    A.valuation x < 1 ↔ x⁻¹ ∉ A := by
  rw [← A.valuation_le_one_iff, map_inv₀, not_le]
  have h0 : A.valuation x ≠ 0 := (Valuation.ne_zero_iff _).mpr hx
  constructor
  · intro h; exact one_lt_inv_iff₀.mpr ⟨zero_lt_iff.mpr h0, h⟩
  · intro h; exact (one_lt_inv_iff₀.mp h).2

theorem int_iff {F : Type} [Field F] (A : ValuationSubring F) (p : ℕ) (hp : p.Prime)
    (h : A.valuation (p : F) < 1) (n : ℤ) : A.valuation (n : F) < 1 ↔ (p : ℤ) ∣ n := by
  constructor
  · intro hn
    by_contra hd
    have hc : IsCoprime n (p : ℤ) := by
      rw [Int.isCoprime_iff_gcd_eq_one]
      have := Int.gcd_dvd_right n (p : ℤ)
      rcases (Nat.dvd_prime hp).mp (by exact_mod_cast this) with h1 | h1
      · exact h1
      · exfalso; apply hd
        have h2 := Int.gcd_dvd_left n (p : ℤ)
        rw [h1] at h2; exact_mod_cast h2
    obtain ⟨a, b, hab⟩ := hc
    have e : ((a : F) * n + (b : F) * p) = 1 := by exact_mod_cast congrArg (fun z : ℤ => (z : F)) hab
    have ha : A.valuation (a : F) ≤ 1 := (A.valuation_le_one_iff _).mpr (intCast_mem A a)
    have hb : A.valuation (b : F) ≤ 1 := (A.valuation_le_one_iff _).mpr (intCast_mem A b)
    have h1 : A.valuation ((a : F) * n) < 1 := by
      rw [map_mul]; exact lt_of_le_of_lt (mul_le_of_le_one_left' ha) hn
    have h2 : A.valuation ((b : F) * p) < 1 := by
      rw [map_mul]; exact lt_of_le_of_lt (mul_le_of_le_one_left' hb) h
    have := (A.valuation).map_add_lt h1 h2
    rw [e, map_one] at this; exact lt_irrefl _ this
  · rintro ⟨k, rfl⟩
    have hk : A.valuation (k : F) ≤ 1 := (A.valuation_le_one_iff _).mpr (intCast_mem A k)
    push_cast; rw [map_mul]
    exact lt_of_le_of_lt (mul_le_of_le_one_right' hk) h

def ball {F : Type} [Field F] (p : ℕ) [Fact p.Prime] (j : F →+* PadicAlgCl p) : ValuationSubring F where
  carrier := {c | ‖j c‖ ≤ 1}
  mul_mem' := by
    intro a b ha hb
    show ‖j (a * b)‖ ≤ 1
    rw [map_mul, norm_mul]; exact mul_le_one₀ ha (norm_nonneg _) hb
  one_mem' := by show ‖j 1‖ ≤ 1; simp
  add_mem' := by
    intro a b ha hb
    show ‖j (a + b)‖ ≤ 1
    rw [map_add]; exact (PadicAlgCl.isNonarchimedean p (j a) (j b)).trans (max_le ha hb)
  zero_mem' := by show ‖j 0‖ ≤ 1; simp
  neg_mem' := by intro a ha; show ‖j (-a)‖ ≤ 1; rw [map_neg, norm_neg]; exact ha
  mem_or_inv_mem' := by
    intro x
    by_cases h : ‖j x‖ ≤ 1
    · exact Or.inl h
    · right; show ‖j x⁻¹‖ ≤ 1
      rw [map_inv₀, norm_inv]; exact inv_le_one_of_one_le₀ (le_of_lt (not_le.mp h))

theorem mem_ball {F : Type} [Field F] (p : ℕ) [Fact p.Prime] (j : F →+* PadicAlgCl p) (c : F) :
    c ∈ ball p j ↔ ‖j c‖ ≤ 1 := Iff.rfl

theorem norm_p (p : ℕ) [Fact p.Prime] : ‖(p : PadicAlgCl p)‖ < 1 := by
  have : (p : PadicAlgCl p) = algebraMap ℚ_[p] (PadicAlgCl p) (p : ℚ_[p]) := by simp
  rw [this, norm_algebraMap', Padic.norm_p]
  exact inv_lt_one_of_one_lt₀ (by exact_mod_cast (Fact.out : p.Prime).one_lt)

theorem p_ne (p : ℕ) [Fact p.Prime] : (p : PadicAlgCl p) ≠ 0 := by
  exact_mod_cast (Fact.out : p.Prime).ne_zero

theorem ball_p {F : Type} [Field F] (p : ℕ) [Fact p.Prime] (j : F →+* PadicAlgCl p) :
    (ball p j).valuation (p : F) < 1 := by
  have hp0 : (p : F) ≠ 0 := fun h0 => p_ne p (by have := congrArg j h0; simpa using this)
  rw [lt_one_iff _ _ hp0, mem_ball, map_inv₀, norm_inv, map_natCast, not_le]
  exact one_lt_inv_iff₀.mpr ⟨norm_pos_iff.mpr (p_ne p), norm_p p⟩
end PadicSections.G.PadicUnitBallPreimage
