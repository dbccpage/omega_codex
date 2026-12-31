import Mathlib

noncomputable section

namespace PadicSections
namespace G

def absOneWeil {X : Type} (τ : Equiv.Perm X) (Pr : AddSubgroup (X →₀ ℤ)) (q l : ℕ) : Prop :=
  ∃ h : ℕ, 1 ≤ h ∧ ∀ (c : ℕ) (D : X →₀ ℤ), l ^ c • D ∈ Pr →
    Finsupp.equivMapDomain τ D - q • D ∈ Pr → h • D ∈ Pr

theorem absOneAlg_iter {X : Type} (τ : Equiv.Perm X) (n : ℤ) (q : ℕ) (E : X →₀ ℤ)
    (h : ∀ x, n ∣ E (τ.symm x) - q * E x) :
    ∀ (d : ℕ) (x : X), n ∣ E ((τ ^ d).symm x) - (q : ℤ) ^ d * E x := by
  intro d
  induction d with
  | zero =>
    intro x
    have e0 : (τ ^ 0).symm x = x := rfl
    rw [e0]; simp
  | succ d ih =>
    intro x
    have e1 : (τ ^ (d + 1)).symm x = τ.symm ((τ ^ d).symm x) := by
      rw [pow_succ]; rfl
    rw [e1]
    have a1 := h ((τ ^ d).symm x)
    have a2 := ih x
    have : E (τ.symm ((τ ^ d).symm x)) - (q : ℤ) ^ (d + 1) * E x =
        (E (τ.symm ((τ ^ d).symm x)) - q * E ((τ ^ d).symm x)) +
          q * (E ((τ ^ d).symm x) - (q : ℤ) ^ d * E x) := by ring
    rw [this]
    exact dvd_add a1 (dvd_mul_of_dvd_right a2 _)

theorem absOneAlg_chain {X : Type} (l : ℕ) (E : ℕ → X →₀ ℤ)
    (h : ∀ c x, ((l : ℤ) ^ c) ∣ E c x - E (c + 1) x) :
    ∀ (c j : ℕ) (x : X), ((l : ℤ) ^ c) ∣ E c x - E (c + j) x := by
  intro c j
  induction j with
  | zero => intro x; simp
  | succ j ih =>
    intro x
    have a2 : ((l : ℤ) ^ c) ∣ E (c + j) x - E (c + j + 1) x :=
      dvd_trans (pow_dvd_pow _ (Nat.le_add_right c j)) (h (c + j) x)
    have : E c x - E (c + (j + 1)) x = (E c x - E (c + j) x) + (E (c + j) x - E (c + j + 1) x) := by
      rw [← add_assoc]; ring
    rw [this]
    exact dvd_add (ih x) a2

theorem absOneAlg_dvd {X : Type} (τ : Equiv.Perm X) (q l : ℕ) (hl : l.Prime) (hq : 2 ≤ q)
    (per : ∀ x, ∃ d : ℕ, 1 ≤ d ∧ (τ ^ d) x = x) (E : ℕ → X →₀ ℤ)
    (h1 : ∀ c x, ((l : ℤ) ^ c) ∣ E c (τ.symm x) - q * E c x)
    (h2 : ∀ c x, ((l : ℤ) ^ c) ∣ E c x - E (c + 1) x) :
    ∀ c x, ((l : ℤ) ^ c) ∣ E c x := by
  intro c x
  obtain ⟨d, hd, hx⟩ := per x
  have hN : 1 ≤ q ^ d - 1 := by
    have : 2 ≤ q ^ d := le_trans hq (Nat.le_self_pow (by omega) q)
    omega
  obtain ⟨e, w, hw, hNe⟩ := Nat.exists_eq_pow_mul_and_not_dvd (by omega : q ^ d - 1 ≠ 0) l
    hl.ne_one
  have hfix : (τ ^ d).symm x = x := by
    rw [Equiv.symm_apply_eq]; exact hx.symm
  have a1 := absOneAlg_iter τ _ q (E (c + e)) (h1 (c + e)) d x
  rw [hfix] at a1
  have hNz : ((q : ℤ) ^ d - 1) = ((l : ℤ) ^ e) * w := by
    have : ((q ^ d - 1 : ℕ) : ℤ) = (q : ℤ) ^ d - 1 := by
      rw [Nat.cast_sub (by omega), Nat.cast_pow, Nat.cast_one]
    rw [← this, hNe]; push_cast; ring
  have a2 : ((l : ℤ) ^ (c + e)) ∣ ((l : ℤ) ^ e) * (w * E (c + e) x) := by
    have : E (c + e) x - (q : ℤ) ^ d * E (c + e) x = -(((l : ℤ) ^ e) * (w * E (c + e) x)) := by
      have : (q : ℤ) ^ d = (l : ℤ) ^ e * w + 1 := by linarith [hNz]
      rw [this]; ring
    rw [this, dvd_neg] at a1
    exact a1
  rw [pow_add, mul_comm ((l : ℤ) ^ c)] at a2
  have hl0 : ((l : ℤ) ^ e) ≠ 0 := pow_ne_zero _ (by exact_mod_cast hl.ne_zero)
  have a3 : ((l : ℤ) ^ c) ∣ w * E (c + e) x := (mul_dvd_mul_iff_left hl0).1 a2
  have hcop : IsCoprime ((l : ℤ) ^ c) (w : ℤ) := by
    apply IsCoprime.pow_left
    rw [Int.isCoprime_iff_gcd_eq_one, Int.gcd_natCast_natCast]
    exact (Nat.Prime.coprime_iff_not_dvd hl).2 hw
  have a4 : ((l : ℤ) ^ c) ∣ E (c + e) x := hcop.dvd_of_dvd_mul_left a3
  have a5 := absOneAlg_chain l E h2 c e x
  have : E c x = (E c x - E (c + e) x) + E (c + e) x := by ring
  rw [this]
  exact dvd_add a5 a4

end G
end PadicSections

end
