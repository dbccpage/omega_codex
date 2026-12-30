import Gln.AnabelianGeometry.Foundations.RepresentationTheory.SumsOfLinearCharacters.WeightedEnumeration

namespace PadicSections.G.FreeT1Aux

open Finset

theorem sum_units {n : ℕ} (w : Fin n → ℂ) (hw : ∀ i, ‖w i‖ = 1) (hs : ∑ i, w i = n) :
    ∀ i, w i = 1 := by
  have hre : ∀ i, (w i).re ≤ 1 := fun i => (Complex.re_le_norm _).trans (le_of_eq (hw i))
  have hsum : ∑ i, (w i).re = n := by
    have := congrArg Complex.re hs
    rw [Complex.re_sum] at this
    simpa using this
  have hre1 : ∀ i, (w i).re = 1 := by
    intro i
    by_contra h
    have hlt : (w i).re < 1 := lt_of_le_of_ne (hre i) h
    have : ∑ j, (w j).re < ∑ _j : Fin n, (1 : ℝ) :=
      Finset.sum_lt_sum (fun j _ => hre j) ⟨i, Finset.mem_univ _, hlt⟩
    rw [hsum] at this
    simp at this
  intro i
  have h2 : ‖w i‖ ^ 2 = (w i).re * (w i).re + (w i).im * (w i).im := by
    rw [Complex.sq_norm, Complex.normSq_apply]
  rw [hw i, hre1 i] at h2
  have him : (w i).im = 0 := by nlinarith
  exact Complex.ext (hre1 i) him

noncomputable def ec (ζ : ℂ) {r : ℕ} (a : Multiplicative (ZMod r)) : ℂ :=
  ζ ^ (Multiplicative.toAdd a).val

theorem rootOfUnityChar_mul {r : ℕ} [NeZero r] {ζ : ℂ} (hζ : IsPrimitiveRoot ζ r) (a b : Multiplicative (ZMod r)) :
    ec ζ (a * b) = ec ζ a * ec ζ b := by
  simp only [ec, toAdd_mul]
  rw [ZMod.val_add, ← PadicSections.G.FreeT1Hom.pow_mod_eq hζ, pow_add]

theorem rootOfUnityChar_one {r : ℕ} {ζ : ℂ} : ec ζ (1 : Multiplicative (ZMod r)) = 1 := by
  simp [ec]

theorem rootOfUnityChar_eq_one_iff₂ {r : ℕ} [NeZero r] {ζ : ℂ} (hζ : IsPrimitiveRoot ζ r)
    (a : Multiplicative (ZMod r)) : ec ζ a = 1 ↔ a = 1 := by
  constructor
  · intro h
    rw [ec, hζ.pow_eq_one_iff_dvd] at h
    have hlt := ZMod.val_lt (Multiplicative.toAdd a)
    have h0 : (Multiplicative.toAdd a).val = 0 := Nat.eq_zero_of_dvd_of_lt h hlt
    rw [ZMod.val_eq_zero] at h0
    exact h0
  · rintro rfl; exact rootOfUnityChar_one

theorem norm_ec_eq_one {r : ℕ} (hr : 0 < r) {ζ : ℂ} (hζ : IsPrimitiveRoot ζ r)
    (a : Multiplicative (ZMod r)) : ‖ec ζ a‖ = 1 := by
  rw [ec, norm_pow, hζ.norm'_eq_one hr.ne', one_pow]

theorem orth {r : ℕ} [NeZero r] {ζ : ℂ} (hζ : IsPrimitiveRoot ζ r) {H : Type} [Group H]
    [Fintype H] (la : H →* Multiplicative (ZMod r)) :
    ∑ h, ec ζ (la h) = if la = 1 then (Fintype.card H : ℂ) else 0 := by
  split_ifs with hl
  · subst hl; simp [rootOfUnityChar_one]
  · obtain ⟨h₀, hh₀⟩ : ∃ h₀, la h₀ ≠ 1 := by
      by_contra hc; push Not at hc; exact hl (MonoidHom.ext hc)
    have hne : ec ζ (la h₀) ≠ 1 := fun h => hh₀ ((rootOfUnityChar_eq_one_iff₂ hζ _).1 h)
    have hS : ∑ h, ec ζ (la h) = ec ζ (la h₀) * ∑ h, ec ζ (la h) := by
      rw [Finset.mul_sum]
      rw [← Equiv.sum_comp (Equiv.mulLeft h₀)]
      refine Finset.sum_congr rfl fun h _ => ?_
      simp only [Equiv.coe_mulLeft, map_mul, rootOfUnityChar_mul hζ]
    have : (1 - ec ζ (la h₀)) * ∑ h, ec ζ (la h) = 0 := by rw [sub_mul, one_mul, ← hS, sub_self]
    rcases mul_eq_zero.1 this with h | h
    · exact absurd (sub_eq_zero.1 h).symm hne
    · exact h

def cyc {P : Type} [Group P] (Z : Subgroup P) (hZ : Z ≤ Subgroup.center P) (y : P) : Subgroup P where
  carrier := {g | ∃ m : ℤ, ∃ z ∈ Z, g = y ^ m * z}
  mul_mem' := by
    rintro a b ⟨m, z, hz, rfl⟩ ⟨m', z', hz', rfl⟩
    refine ⟨m + m', z * z', Z.mul_mem hz hz', ?_⟩
    have hc := Subgroup.mem_center_iff.1 (hZ hz) (y ^ m')
    rw [zpow_add]
    calc y ^ m * z * (y ^ m' * z') = y ^ m * (z * y ^ m') * z' := by group
      _ = y ^ m * (y ^ m' * z) * z' := by rw [hc]
      _ = y ^ m * y ^ m' * (z * z') := by group
  one_mem' := ⟨0, 1, Z.one_mem, by simp⟩
  inv_mem' := by
    rintro a ⟨m, z, hz, rfl⟩
    refine ⟨-m, z⁻¹, Z.inv_mem hz, ?_⟩
    rw [mul_inv_rev, zpow_neg]
    exact (Subgroup.mem_center_iff.1 (hZ (Z.inv_mem hz)) (y ^ m)⁻¹).symm

theorem mul_form {P : Type} [Group P] (Z : Subgroup P) (hZ : Z ≤ Subgroup.center P) (y : P)
    (m m' : ℤ) {z z' : P} (hz : z ∈ Z) : y ^ m * z * (y ^ m' * z') = y ^ (m + m') * (z * z') := by
  have hc := Subgroup.mem_center_iff.1 (hZ hz) (y ^ m')
  rw [zpow_add]
  calc y ^ m * z * (y ^ m' * z') = y ^ m * (z * y ^ m') * z' := by group
    _ = y ^ m * (y ^ m' * z) * z' := by rw [hc]
    _ = y ^ m * y ^ m' * (z * z') := by group

theorem cyc_comm {P : Type} [Group P] (Z : Subgroup P) (hZ : Z ≤ Subgroup.center P) (y : P) :
    ∀ a ∈ cyc Z hZ y, ∀ b ∈ cyc Z hZ y, a * b = b * a := by
  rintro a ⟨m, z, hz, rfl⟩ b ⟨m', z', hz', rfl⟩
  rw [mul_form Z hZ y m m' hz, mul_form Z hZ y m' m hz', add_comm,
    Subgroup.mem_center_iff.1 (hZ hz) z']

theorem mem_cyc_of_mem {P : Type} [Group P] (Z : Subgroup P) (hZ : Z ≤ Subgroup.center P) (y : P)
    {z : P} (hz : z ∈ Z) : z ∈ cyc Z hZ y := ⟨0, z, hz, by simp⟩

theorem self_mem_cyc {P : Type} [Group P] (Z : Subgroup P) (hZ : Z ≤ Subgroup.center P) (y : P) :
    y ∈ cyc Z hZ y := ⟨1, 1, Z.one_mem, by simp⟩

end PadicSections.G.FreeT1Aux
