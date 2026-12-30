import Gln.AutomorphicForms.GeneralLinear.ArchimedeanRankinSelberg.Continuation

open Complex
open scoped Real
noncomputable section
namespace GeneralLinearForms.Proofs₂.BlockCharacterGammaIdentity₂
open GeneralLinearForms.ArchimedeanWhittaker GeneralLinearForms.ArchimedeanRankinSelberg

theorem tensor_pair_singleton (x1 x2 y : CharacterEntry) : entrySums (([x1, x2] : List CharacterEntry) : Multiset CharacterEntry) {y} = {x1 + y, x2 + y} := by
  have : (([x1, x2] : List CharacterEntry) : Multiset CharacterEntry) = x1 ::ₘ {x2} := rfl
  rw [this]
  simp [entrySums, Multiset.cons_product]

theorem ddR : dd ℝ = 1 := by simp [dd]

def G (w : ℂ) : ℂ := (Gammaℝ w)⁻¹

theorem R1 (w : ℂ) : G (1 - w) * G (1 + w) = cos (π * w / 2) := by
  unfold G; rw [← mul_inv, Gammaℝ_one_sub_mul_Gammaℝ_one_add, inv_inv]
theorem R2 (w : ℂ) : G w * G (2 - w) = sin (π * w / 2) := by
  have := R1 (1 - w)
  rw [show 1 - (1 - w) = w by ring, show 1 + (1 - w) = 2 - w by ring] at this
  rw [this, show π * (1 - w) / 2 = π / 2 - π * w / 2 by ring, cos_pi_div_two_sub]
theorem inv_gammaC_eq_mul_add_one (w : ℂ) : (Gammaℂ w)⁻¹ = G w * G (w + 1) := by
  unfold G; rw [← mul_inv, Gammaℝ_mul_Gammaℝ_add_one]

theorem c00 {A B σ : ℂ} (h : cos (π * B / 2) = σ * sin (π * A / 2)) :
    G (1 - A + ((0 : ℕ) : ℂ)) * G (1 - B + ((0 : ℕ) : ℂ)) * (Gammaℂ B)⁻¹ = σ * (G (A + ((0 : ℕ) : ℂ)) * G (B + ((0 : ℕ) : ℂ))) * (Gammaℂ (1 - A))⁻¹ := by
  simp only [Nat.cast_zero, add_zero]
  rw [inv_gammaC_eq_mul_add_one, inv_gammaC_eq_mul_add_one, show 1 - A + 1 = 2 - A by ring, show B + 1 = 1 + B by ring]
  linear_combination (G (1 - A) * G B) * R1 B - σ * G B * G (1 - A) * R2 A + G (1 - A) * G B * h
theorem c10 {A B σ : ℂ} (h : cos (π * B / 2) = σ * cos (π * A / 2)) :
    G (1 - A + ((1 : ℕ) : ℂ)) * G (1 - B + ((0 : ℕ) : ℂ)) * (Gammaℂ B)⁻¹ = σ * (G (A + ((1 : ℕ) : ℂ)) * G (B + ((0 : ℕ) : ℂ))) * (Gammaℂ (1 - A))⁻¹ := by
  simp only [Nat.cast_zero, add_zero, Nat.cast_one]
  rw [inv_gammaC_eq_mul_add_one, inv_gammaC_eq_mul_add_one, show 1 - A + 1 = 2 - A by ring, show B + 1 = 1 + B by ring, show A + 1 = 1 + A by ring]
  linear_combination (G (2 - A) * G B) * R1 B - σ * G B * G (2 - A) * R1 A + G (2 - A) * G B * h
theorem c01 {A B σ : ℂ} (h : sin (π * B / 2) = σ * sin (π * A / 2)) :
    G (1 - A + ((0 : ℕ) : ℂ)) * G (1 - B + ((1 : ℕ) : ℂ)) * (Gammaℂ B)⁻¹ = σ * (G (A + ((0 : ℕ) : ℂ)) * G (B + ((1 : ℕ) : ℂ))) * (Gammaℂ (1 - A))⁻¹ := by
  simp only [Nat.cast_zero, add_zero, Nat.cast_one]
  rw [inv_gammaC_eq_mul_add_one, inv_gammaC_eq_mul_add_one, show 1 - A + 1 = 2 - A by ring, show 1 - B + 1 = 2 - B by ring]
  linear_combination (G (1 - A) * G (B + 1)) * R2 B - σ * G (B + 1) * G (1 - A) * R2 A + G (1 - A) * G (B + 1) * h
theorem c11 {A B σ : ℂ} (h : sin (π * B / 2) = σ * cos (π * A / 2)) :
    G (1 - A + ((1 : ℕ) : ℂ)) * G (1 - B + ((1 : ℕ) : ℂ)) * (Gammaℂ B)⁻¹ = σ * (G (A + ((1 : ℕ) : ℂ)) * G (B + ((1 : ℕ) : ℂ))) * (Gammaℂ (1 - A))⁻¹ := by
  simp only [Nat.cast_one]
  rw [inv_gammaC_eq_mul_add_one, inv_gammaC_eq_mul_add_one, show 1 - A + 1 = 2 - A by ring, show 1 - B + 1 = 2 - B by ring, show A + 1 = 1 + A by ring]
  linear_combination (G (2 - A) * G (B + 1)) * R2 B - σ * G (B + 1) * G (2 - A) * R1 A + G (2 - A) * G (B + 1) * h

theorem cos_add_nat_mul_pi_complex (x : ℂ) (j : ℕ) : cos (x + j * π) = (-1) ^ j * cos x := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [show x + ((j + 1 : ℕ) : ℂ) * π = x + j * π + π by push_cast; ring, cos_add_pi, ih]; ring
theorem sin_add_nat_mul_pi_complex (x : ℂ) (j : ℕ) : sin (x + j * π) = (-1) ^ j * sin x := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [show x + ((j + 1 : ℕ) : ℂ) * π = x + j * π + π by push_cast; ring, sin_add_pi, ih]; ring

theorem ELf (j1 j2 : ℤ) (a b s : ℂ) : GaussianGammaProductLeft ℝ {(j1, a), (j2, b)} s =
    exp ((s + a) ^ 2) * G (s + a + wt ℝ j1) * (exp ((s + b) ^ 2) * G (s + b + wt ℝ j2)) := by
  simp [GaussianGammaProductLeft, iL, ddR, G]
theorem ERf (j1 j2 : ℤ) (a b s : ℂ) : GaussianGammaProductRight ℝ {(j1, a), (j2, b)} s =
    exp ((s + a) ^ 2) * (I ^ (-(wt ℝ j1 : ℤ)) * G (1 - (s + a) + wt ℝ (-j1))) * (exp ((s + b) ^ 2) * (I ^ (-(wt ℝ j2 : ℤ)) * G (1 - (s + b) + wt ℝ (-j2)))) := by
  simp [GaussianGammaProductRight, iR, iL, ddR, G]

theorem wt0 {x : ℤ} (h : x % 2 = 0) : wt ℝ x = 0 ∧ wt ℝ (-x) = 0 := by
  have h2 : (-x) % 2 = 0 := by omega
  simp [wt, ddR, h, h2]
theorem wt1 {x : ℤ} (h : x % 2 = 1) : wt ℝ x = 1 ∧ wt ℝ (-x) = 1 := by
  have h2 : (-x) % 2 = 1 := by omega
  simp [wt, ddR, h, h2]

theorem key (i ε : ℤ) (d1 d2 : ℕ) (σ : ℂ) (h1 : wt ℝ ((i.natAbs : ℤ) + 1 + ε) = d1 ∧ wt ℝ (-((i.natAbs : ℤ) + 1 + ε)) = d1)
    (h2 : wt ℝ (0 + ε) = d2 ∧ wt ℝ (-(0 + ε)) = d2) (hσ : σ ≠ 0)
    (hc : ∀ A : ℂ, G (1 - A + d1) * G (1 - (A + i.natAbs) + d2) * (Gammaℂ (A + i.natAbs))⁻¹ =
      σ * (G (A + d1) * G (A + i.natAbs + d2)) * (Gammaℂ (1 - A))⁻¹) :
    ∃ u : ℂ, u ≠ 0 ∧ ∀ z m s : ℂ, GaussianGammaProductRight ℝ (entrySums (pr (i, z)) {(ε, m)}) s * (Gammaℂ (s + z + (i.natAbs : ℂ) / 2 + m))⁻¹ =
      u * GaussianGammaProductLeft ℝ (entrySums (pr (i, z)) {(ε, m)}) s * (Gammaℂ (1 - s - z + (i.natAbs : ℂ) / 2 - m))⁻¹ := by
  refine ⟨I ^ (-(d1 : ℤ)) * I ^ (-(d2 : ℤ)) * σ, mul_ne_zero (mul_ne_zero (zpow_ne_zero _ I_ne_zero) (zpow_ne_zero _ I_ne_zero)) hσ, fun z m s => ?_⟩
  unfold pr
  rw [tensor_pair_singleton]
  simp only [Prod.mk_add_mk]
  rw [ELf, ERf, h1.1, h1.2, h2.1, h2.2]
  have e1 : s + (z + (i.natAbs : ℂ) / 2 + m) = s + (z - (i.natAbs : ℂ) / 2 + m) + i.natAbs := by ring
  have e2 : s + z + (i.natAbs : ℂ) / 2 + m = s + (z - (i.natAbs : ℂ) / 2 + m) + i.natAbs := by ring
  have e3 : 1 - s - z + (i.natAbs : ℂ) / 2 - m = 1 - (s + (z - (i.natAbs : ℂ) / 2 + m)) := by ring
  rw [e2, e3]
  have := hc (s + (z - (i.natAbs : ℂ) / 2 + m))
  rw [e1]
  linear_combination (exp ((s + (z - (i.natAbs : ℂ) / 2 + m)) ^ 2) * exp ((s + (z - (i.natAbs : ℂ) / 2 + m) + i.natAbs) ^ 2) *
    I ^ (-(d1 : ℤ)) * I ^ (-(d2 : ℤ))) * this

theorem main : BlockCharacterGammaIdentity := by
  intro i ε
  have hs : ∀ j : ℕ, ((-1 : ℂ)) ^ j ≠ 0 := fun j => pow_ne_zero _ (by norm_num)
  obtain ⟨j, hj | hj⟩ := Nat.even_or_odd' i.natAbs <;> obtain ⟨l, hl | hl⟩ := Int.even_or_odd' ε
  · refine key i ε 1 0 ((-1) ^ j) (wt1 (by omega)) (wt0 (by omega)) (hs j) fun A => c10 ?_
    rw [hj, show π * (A + ((2 * j : ℕ) : ℂ)) / 2 = π * A / 2 + j * π by push_cast; ring, cos_add_nat_mul_pi_complex]
  · refine key i ε 0 1 ((-1) ^ j) (wt0 (by omega)) (wt1 (by omega)) (hs j) fun A => c01 ?_
    rw [hj, show π * (A + ((2 * j : ℕ) : ℂ)) / 2 = π * A / 2 + j * π by push_cast; ring, sin_add_nat_mul_pi_complex]
  · refine key i ε 0 0 (-(-1) ^ j) (wt0 (by omega)) (wt0 (by omega)) (neg_ne_zero.2 (hs j)) fun A => c00 ?_
    rw [hj, show π * (A + ((2 * j + 1 : ℕ) : ℂ)) / 2 = π * A / 2 + π / 2 + j * π by push_cast; ring, cos_add_nat_mul_pi_complex, cos_add_pi_div_two]; ring
  · refine key i ε 1 1 ((-1) ^ j) (wt1 (by omega)) (wt1 (by omega)) (hs j) fun A => c11 ?_
    rw [hj, show π * (A + ((2 * j + 1 : ℕ) : ℂ)) / 2 = π * A / 2 + π / 2 + j * π by push_cast; ring, sin_add_nat_mul_pi_complex, sin_add_pi_div_two]

end GeneralLinearForms.Proofs₂.BlockCharacterGammaIdentity₂
