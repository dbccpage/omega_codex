import Mathlib.GroupTheory.Archimedean
import Mathlib.Analysis.Complex.Polynomial.Basic
set_option autoImplicit false
namespace ArtinGaloisProofs.xiExt

theorem deg_zpow {W : Type} [Group W] (d : W →* Multiplicative ℤ) (g : W) (j : ℤ) :
    (d (g ^ j)).toAdd = j * (d g).toAdd := by
  rw [map_zpow, toAdd_zpow, smul_eq_mul]

theorem ext_char {Wy Wx : Type} [Group Wy] [Group Wx] (ψ : Wy →* ℂˣ) (dY : Wy →* Multiplicative ℤ)
    (dX : Wx →* Multiplicative ℤ) (f : ℕ) (hf : 0 < f) (R : Wy → Wx → Prop)
    (hψ : ∀ g, dY g = 1 → ψ g = 1)
    (hR : ∀ g' g, R g' g → (dX g).toAdd = f * (dY g').toAdd) :
    ∃ t : ℂˣ, ∀ g' g, R g' g → ψ g' = t ^ (dX g).toAdd := by
  classical
  by_cases h0 : ∀ g, dY g = 1
  · exact ⟨1, fun g' g _ => by rw [one_zpow]; exact hψ g' (h0 g')⟩
  push Not at h0
  obtain ⟨g1, hg1⟩ := h0
  have hne : (dY g1).toAdd ≠ 0 := by
    intro h; apply hg1; rw [← ofAdd_toAdd (dY g1), h]; rfl
  have hex : ∃ n : ℕ, 0 < n ∧ ∃ g, (dY g).toAdd = n := by
    rcases lt_or_gt_of_ne hne with h | h
    · refine ⟨(-(dY g1).toAdd).toNat, by omega, g1⁻¹, ?_⟩
      rw [map_inv, toAdd_inv]; omega
    · exact ⟨(dY g1).toAdd.toNat, by omega, g1, by omega⟩
  obtain ⟨hd0, g0, hg0⟩ := Nat.find_spec hex
  set d := Nat.find hex with hd
  have hdiv : ∀ g, ∃ j : ℤ, (dY g).toAdd = j * d := by
    intro g
    refine ⟨(dY g).toAdd / d, ?_⟩
    by_contra hne'
    set k := (dY g).toAdd with hk
    have hdz : (d : ℤ) ≠ 0 := by exact_mod_cast hd0.ne'
    have hmod := Int.mul_ediv_add_emod k d
    have hr0 : 0 ≤ k % (d : ℤ) := Int.emod_nonneg k hdz
    have hr : 0 < k % (d : ℤ) := by
      rcases hr0.lt_or_eq with h | h
      · exact h
      · exfalso; apply hne'; rw [← h] at hmod; linarith
    have hrl : k % (d : ℤ) < d := Int.emod_lt_of_pos k (by exact_mod_cast hd0)
    have key : (dY (g * g0 ^ (-(k / d)))).toAdd = k % d := by
      rw [map_mul, toAdd_mul, deg_zpow, hg0, ← hk]; linarith
    have hmin := Nat.find_min hex (m := (k % d).toNat) (by omega)
    exact hmin ⟨by omega, _, by rw [key]; omega⟩
  obtain ⟨s, hs⟩ := IsAlgClosed.exists_pow_nat_eq ((ψ g0 : ℂˣ) : ℂ) (Nat.mul_pos hf hd0)
  have hs0 : s ≠ 0 := by
    rintro rfl; rw [zero_pow (Nat.mul_pos hf hd0).ne'] at hs; exact (ψ g0).ne_zero hs.symm
  have hu : ψ g0 = Units.mk0 s hs0 ^ (f * d) := Units.ext (by simp [hs])
  refine ⟨Units.mk0 s hs0, fun g' g hR' => ?_⟩
  obtain ⟨j, hj⟩ := hdiv g'
  have h1 : dY (g' * g0 ^ (-j)) = 1 := by
    apply Multiplicative.toAdd.injective
    rw [map_mul, toAdd_mul, deg_zpow, hg0, hj, toAdd_one]; ring
  have h2 : ψ g' = ψ g0 ^ j := by
    have := hψ _ h1
    rw [map_mul, map_zpow, zpow_neg, mul_inv_eq_one] at this
    exact this
  rw [h2, hR g' g hR', hj, hu, ← zpow_natCast, ← zpow_mul]
  congr 1
  push_cast; ring

end ArtinGaloisProofs.xiExt
