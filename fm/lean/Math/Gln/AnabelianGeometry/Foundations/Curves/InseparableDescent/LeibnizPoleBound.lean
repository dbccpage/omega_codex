import Mathlib

noncomputable section

open Classical

namespace PadicSections.G.LeibnizPoleValuation

variable {F : Type} [Field F]

def LeibOn (S : Subfield F) (d : F → F) : Prop :=
  ∀ a ∈ S, ∀ b ∈ S, d (a + b) = d a + d b ∧ d (a * b) = a * d b + b * d a

variable {S : Subfield F} {d : F → F}

theorem lb_one (h : LeibOn S d) : d 1 = 0 := by
  have := (h 1 S.one_mem 1 S.one_mem).2
  simp only [mul_one, one_mul] at this
  exact left_eq_add.1 this

theorem lb_pow (h : LeibOn S d) {a : F} (ha : a ∈ S) (n : ℕ) :
    d (a ^ (n + 1)) = ((n + 1 : ℕ) : F) * a ^ n * d a := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, (h _ (S.pow_mem ha _) a ha).2, ih]
    push_cast; ring

theorem lb_inv (h : LeibOn S d) {a : F} (ha : a ∈ S) (h0 : a ≠ 0) :
    d a⁻¹ = -(a⁻¹ ^ 2) * d a := by
  have := (h a ha a⁻¹ (S.inv_mem ha)).2
  rw [mul_inv_cancel₀ h0, lb_one h] at this
  have h1 : a * d a⁻¹ = -(a⁻¹ * d a) := eq_neg_of_add_eq_zero_left this.symm
  calc d a⁻¹ = a⁻¹ * (a * d a⁻¹) := by rw [← mul_assoc, inv_mul_cancel₀ h0, one_mul]
    _ = -(a⁻¹ ^ 2) * d a := by rw [h1]; ring

variable {Γ : Type} [LinearOrderedCommGroupWithZero Γ] (v : Valuation F Γ)

theorem val_nat_le (n : ℕ) : v (n : F) ≤ 1 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.cast_succ]
    exact (v.map_add _ _).trans (max_le ih (by simp))

theorem val_pole (h : LeibOn S d) {t g : F} (ht : t ∈ S) (hg : g ∈ S) (ht0 : v t ≠ 0)
    (hgv : v g ≤ 1) (hdt : v (d t) ≤ 1) (hdg : v (d g) ≤ 1) (ht1 : v t < 1) (N : ℕ) :
    v (d (g * (t⁻¹) ^ (N + 1))) ≤ (v t) ^ (-((N + 2 : ℕ) : ℤ)) := by
  have htne : t ≠ 0 := fun h => ht0 (by rw [h, map_zero])
  have hti : t⁻¹ ∈ S := S.inv_mem ht
  rw [(h g hg _ (S.pow_mem hti _)).2, lb_pow h hti N, lb_inv h ht htne]
  have hvt : v t⁻¹ = (v t)⁻¹ := map_inv₀ v t
  have hpos : 0 < v t := zero_lt_iff.2 ht0
  have hle1 : (1 : Γ) ≤ (v t)⁻¹ := one_le_inv₀ hpos |>.2 ht1.le
  refine (v.map_add _ _).trans (max_le ?_ ?_)
  · simp only [map_mul, Valuation.map_neg, map_pow, hvt]
    have hz : (v t) ^ (-((N + 2 : ℕ) : ℤ)) = ((v t)⁻¹) ^ (N + 2) := by
      rw [zpow_neg, zpow_natCast, inv_pow]
    rw [hz]
    calc v g * (v ((N + 1 : ℕ) : F) * (v t)⁻¹ ^ N * ((v t)⁻¹ ^ 2 * v (d t)))
        ≤ 1 * (1 * (v t)⁻¹ ^ N * ((v t)⁻¹ ^ 2 * 1)) := by
          gcongr
          · exact val_nat_le v _
      _ = ((v t)⁻¹) ^ (N + 2) := by rw [one_mul, one_mul, mul_one, ← pow_add]
  · rw [map_mul, map_pow, hvt]
    have hz : (v t) ^ (-((N + 2 : ℕ) : ℤ)) = ((v t)⁻¹) ^ (N + 2) := by
      rw [zpow_neg, zpow_natCast, inv_pow]
    rw [hz]
    calc (v t)⁻¹ ^ (N + 1) * v (d g) ≤ (v t)⁻¹ ^ (N + 1) * 1 := by gcongr
      _ ≤ (v t)⁻¹ ^ (N + 1) * (v t)⁻¹ := by gcongr
      _ = ((v t)⁻¹) ^ (N + 2) := by rw [← pow_succ]

end PadicSections.G.LeibnizPoleValuation
