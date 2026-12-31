import Gln.AutomorphicForms.GeneralLinear.HighlyRamifiedCharacters.Statement

open Complex
open scoped Classical

noncomputable section
namespace GeneralLinearForms.Proofs₂.DeepCharacterExistence

section units
variable {R : Type*} [CommRing R] (Q : R) (hQ : Q * Q = 0)

def E (z : ℤ) : Rˣ :=
  ⟨1 + Q * z, 1 - Q * z, by linear_combination (-(z : R) ^ 2) * hQ,
    by linear_combination (-(z : R) ^ 2) * hQ⟩

theorem E_val (z : ℤ) : ((E Q hQ z : Rˣ) : R) = 1 + Q * z := rfl

theorem E_add (a b : ℤ) : E Q hQ (a + b) = E Q hQ a * E Q hQ b := by
  ext
  rw [Units.val_mul, E_val, E_val, E_val]
  push_cast
  linear_combination (-(a : R) * b) * hQ

theorem E_zero : E Q hQ 0 = 1 := by
  ext
  rw [E_val]
  simp

theorem E_zpow (z : ℤ) : E Q hQ z = E Q hQ 1 ^ z := by
  refine Int.induction_on z ?_ ?_ ?_
  · rw [E_zero, zpow_zero]
  · intro n ih
    rw [E_add, ih, zpow_add_one]
  · intro n ih
    have h := E_add Q hQ (-(n : ℤ) - 1) 1
    rw [sub_add_cancel, ih] at h
    rw [zpow_sub_one, h, mul_inv_cancel_right]

theorem E_eq_one (z : ℤ) : E Q hQ z = 1 ↔ Q * z = 0 := by
  rw [Units.ext_iff, E_val, Units.val_one]
  constructor
  · intro h
    linear_combination h
  · intro h
    rw [h, add_zero]

end units

section num
variable {q M N : ℕ}

theorem sq_zero (h : N ∣ q * q) : (q : ZMod N) * (q : ZMod N) = 0 := by
  obtain ⟨c, hc⟩ := h
  rw [← Nat.cast_mul, hc, Nat.cast_mul, ZMod.natCast_self, zero_mul]

theorem E_eq_one_iff (hN : N = q * M) (hq : 0 < q) (hQ : (q : ZMod N) * (q : ZMod N) = 0) (z : ℤ) :
    E (q : ZMod N) hQ z = 1 ↔ (M : ℤ) ∣ z := by
  rw [E_eq_one, show (q : ZMod N) * z = ((q * z : ℤ) : ZMod N) by push_cast; ring,
    ZMod.intCast_zmod_eq_zero_iff_dvd, hN, Nat.cast_mul]
  exact mul_dvd_mul_iff_left (by exact_mod_cast hq.ne')

theorem E_ne_neg_one (hN : N = q * M) (hq : 2 < q) (hQ : (q : ZMod N) * (q : ZMod N) = 0) (z : ℤ) :
    E (q : ZMod N) hQ z ≠ -1 := by
  intro h
  have h2 := congrArg (fun u : (ZMod N)ˣ => (u : ZMod N)) h
  simp only [E_val, Units.val_neg, Units.val_one] at h2
  have h3 : ((2 + q * z : ℤ) : ZMod N) = 0 := by
    push_cast
    linear_combination h2
  rw [ZMod.intCast_zmod_eq_zero_iff_dvd, hN, Nat.cast_mul] at h3
  have h4 : (q : ℤ) ∣ 2 := by
    have := (dvd_mul_right (q : ℤ) M).trans h3
    exact (dvd_add_left (dvd_mul_right (q : ℤ) z)).mp this
  have := Int.le_of_dvd (by norm_num) h4
  omega

def π (hd : q ∣ N) : (ZMod N)ˣ →* (ZMod q)ˣ := Units.map (ZMod.castHom hd (ZMod q)).toMonoidHom

def B (hd : q ∣ N) : Subgroup (ZMod N)ˣ := (Subgroup.zpowers (-1)).comap (π hd)

theorem π_val (hd : q ∣ N) (u : (ZMod N)ˣ) :
    ((π hd u : (ZMod q)ˣ) : ZMod q) = ZMod.cast (u : ZMod N) := by
  change ZMod.castHom hd (ZMod q) (u : ZMod N) = _
  rw [ZMod.castHom_apply]

theorem neg_one_mem_B (hd : q ∣ N) : (-1 : (ZMod N)ˣ) ∈ B hd := by
  rw [B, Subgroup.mem_comap]
  have : π hd (-1) = -1 := by
    ext
    rw [π_val, Units.val_neg, Units.val_neg, Units.val_one, Units.val_one]
    change ZMod.castHom hd (ZMod q) (-1) = -1
    rw [map_neg, map_one]
  rw [this]
  exact Subgroup.mem_zpowers _

theorem E_mem_B (hd : q ∣ N) (hQ : (q : ZMod N) * (q : ZMod N) = 0) (z : ℤ) :
    E (q : ZMod N) hQ z ∈ B hd := by
  rw [B, Subgroup.mem_comap]
  have : π hd (E (q : ZMod N) hQ z) = 1 := by
    ext
    rw [π_val, E_val, Units.val_one]
    change ZMod.castHom hd (ZMod q) (1 + (q : ZMod N) * (z : ZMod N)) = 1
    rw [map_add, map_one, map_mul, map_natCast, map_intCast, ZMod.natCast_self, zero_mul, add_zero]
  rw [this]
  exact Subgroup.one_mem _

theorem mem_B (hd : q ∣ N) (u : (ZMod N)ˣ) (hu : u ∈ B hd) (x : ℤ) (hx : (u : ZMod N) = (x : ZMod N)) :
    (q : ℤ) ∣ x - 1 ∨ (q : ℤ) ∣ x + 1 := by
  rw [B, Subgroup.mem_comap, Subgroup.mem_zpowers_iff] at hu
  obtain ⟨k, hk⟩ := hu
  have hv : ((π hd u : (ZMod q)ˣ) : ZMod q) = (x : ZMod q) := by
    rw [π_val, hx, ZMod.cast_intCast hd]
  rcases Int.even_or_odd k with he | ho
  · rw [he.neg_one_zpow] at hk
    rw [← hk, Units.val_one] at hv
    left
    exact (ZMod.intCast_eq_intCast_iff_dvd_sub 1 x q).mp (by exact_mod_cast hv)
  · rw [ho.neg_one_zpow] at hk
    rw [← hk, Units.val_neg, Units.val_one] at hv
    right
    have := (ZMod.intCast_eq_intCast_iff_dvd_sub (-1) x q).mp (by push_cast; exact hv)
    simpa using this

end num

section sum
variable {N : ℕ} [NeZero N] [Fintype (DirichletCharacter ℂ N)]

theorem sum_zero (B : Subgroup (ZMod N)ˣ) (χ₀ : DirichletCharacter ℂ N) (x : ZMod N)
    (hx : ∀ u ∈ B, (u : ZMod N) ≠ x) :
    ∑ χ ∈ Finset.univ.filter (fun χ : DirichletCharacter ℂ N => ∀ v ∈ B, χ v = χ₀ v), χ x = 0 := by
  by_cases hu : IsUnit x
  swap
  · exact Finset.sum_eq_zero fun χ _ => χ.map_nonunit hu
  obtain ⟨u, rfl⟩ := hu
  have hub : u ∉ B := fun h => hx u h rfl
  obtain ⟨ψ, hψB, hψu⟩ : ∃ ψ : (ZMod N)ˣ →* ℂˣ, (∀ y ∈ B, ψ y = 1) ∧ ψ u ≠ 1 := by
    by_contra hc
    push Not at hc
    exact hub ((CommGroup.forall_monoidHom_apply_eq_one_iff (M := ℂ) B u).mp hc)
  set Ψ : DirichletCharacter ℂ N := MulChar.ofUnitHom ψ with hΨdef
  have hΨ : ∀ y : (ZMod N)ˣ, Ψ y = ψ y := fun y => MulChar.ofUnitHom_coe ψ y
  have hinv : ∀ v ∈ B, Ψ⁻¹ (v : ZMod N) = 1 := by
    intro v hv
    have := congrArg (fun χ : DirichletCharacter ℂ N => χ (v : ZMod N)) (inv_mul_cancel Ψ)
    simp only [MulChar.mul_apply, MulChar.one_apply_coe, hΨ, hψB v hv, Units.val_one, mul_one] at this
    exact this
  set S := ∑ χ ∈ Finset.univ.filter (fun χ : DirichletCharacter ℂ N => ∀ v ∈ B, χ v = χ₀ v), χ u
  have hS : S = ∑ χ ∈ Finset.univ.filter (fun χ : DirichletCharacter ℂ N => ∀ v ∈ B, χ v = χ₀ v),
      (χ * Ψ) u := by
    refine Finset.sum_nbij' (· * Ψ⁻¹) (· * Ψ) ?_ ?_ ?_ ?_ ?_
    · intro a ha
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha ⊢
      intro v hv
      rw [MulChar.mul_apply, hinv v hv, mul_one, ha v hv]
    · intro a ha
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha ⊢
      intro v hv
      rw [MulChar.mul_apply, hΨ, hψB v hv, Units.val_one, mul_one, ha v hv]
    · intro a _
      simp
    · intro a _
      simp
    · intro a _
      simp
  rw [Finset.sum_congr rfl (fun χ _ => MulChar.mul_apply χ Ψ u), ← Finset.sum_mul, hΨ] at hS
  have h1 : ((ψ u : ℂˣ) : ℂ) ≠ 1 := by rwa [Ne, Units.val_eq_one]
  have h2 : S * (1 - (ψ u : ℂ)) = 0 := by linear_combination hS
  rcases mul_eq_zero.mp h2 with h | h
  · exact h
  · exact absurd (sub_eq_zero.mp h).symm h1

end sum

end GeneralLinearForms.Proofs₂.DeepCharacterExistence
