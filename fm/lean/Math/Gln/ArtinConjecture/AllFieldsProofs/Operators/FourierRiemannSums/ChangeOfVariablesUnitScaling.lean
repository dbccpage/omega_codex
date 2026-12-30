import Mathlib
import Gln.ArtinConjecture.AllFieldsProofs.Operators.FourierRiemannSums.ChangeOfVariablesTransvection
set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.style.haveILetI false
noncomputable section
open Matrix
namespace ArtinAllFieldsProofs.AdelicMatrixGridSums
variable {D : Type} [Fintype D] [DecidableEq D] {𝕜 : Type} [Field 𝕜]

theorem det_scale (i : D) (u : ℚ) : (diagonal (Function.update (1 : D → ℚ) i u)).det = u := by
  rw [det_diagonal, Finset.prod_update_of_mem (Finset.mem_univ i)]; simp

theorem scale_mul_scale (i : D) (u v : ℚ) :
    diagonal (Function.update (1 : D → ℚ) i u) * diagonal (Function.update (1 : D → ℚ) i v) = diagonal (Function.update (1 : D → ℚ) i (u * v)) := by
  rw [diagonal_mul_diagonal]; congr 1; funext a
  rcases eq_or_ne a i with rfl | ha <;> simp [Function.update_of_ne, *]

theorem hasIntegralScaledEntries_scale {j : ℕ} (hj : j.Prime) (i : D) {u : ℚ} {t : ℕ} (hu : JInt j 0 ((j : ℚ) ^ t * u)) :
    HasIntegralScaledEntries j (diagonal (Function.update (1 : D → ℚ) i u)) t := fun a b => by
  rw [diagonal_apply]
  split_ifs with h
  · subst h
    rcases eq_or_ne a i with rfl | ha
    · simpa using hu
    · simpa [Function.update_of_ne ha] using jInt_int hj ((j : ℤ) ^ t)
  · simpa using jInt_zero j 0 hj

theorem changeOfVar_scale_unit {j : ℕ} (hj : j.Prime) (i : D) {u : ℚ} (hu0 : u ≠ 0) (hu : JInt j 0 u) (hu' : JInt j 0 u⁻¹) :
    ChV D j 𝕜 (diagonal (Function.update (1 : D → ℚ) i u)) := fun f m₀ hf => by
  have hinv : diagonal (Function.update (1 : D → ℚ) i u⁻¹) * diagonal (Function.update (1 : D → ℚ) i u) = 1 := by
    rw [scale_mul_scale, inv_mul_cancel₀ hu0]
    have : Function.update (1 : D → ℚ) i 1 = 1 := by simp
    rw [this]; exact diagonal_one
  have hg := good_comp hj hf _ _ hinv (hasIntegralScaledEntries_scale hj i (t := 0) (by simpa using hu)) (hasIntegralScaledEntries_scale hj i (t := 0) (by simpa using hu'))
  refine ⟨m₀, by simpa using hg, fun m hm => ?_⟩
  rw [det_scale, val_eq_zero_of_unit hj hu hu' hu0, zpow_zero, one_mul]
  haveI : NeZero (j ^ (2 * m)) := ⟨pow_ne_zero _ hj.ne_zero⟩
  obtain ⟨U, hU⟩ := hu.approx hj (2 * m)
  obtain ⟨U', hU'⟩ := hu'.approx hj (2 * m)
  have hUU : Fin.ofNat (j ^ (2 * m)) U * Fin.ofNat (j ^ (2 * m)) U' = 1 := by
    have h1 : JInt j (2 * m) ((((U : ℤ) * U' - 1 : ℤ)) : ℚ) := by
      have e : ((((U : ℤ) * U' - 1 : ℤ)) : ℚ) = -((u - U) * U') - u * (u⁻¹ - U') := by
        push_cast; field_simp; ring
      rw [e]
      have a1 : JInt j (2 * m) ((u - U) * U') := by simpa using hU.mul_int (U' : ℤ)
      have a2 : JInt j (2 * m) (u * (u⁻¹ - U')) := by simpa using hu.mul hj hU'
      exact a1.neg.sub hj a2
    have h2 := h1.int_dvd hj
    apply Fin.ext
    rw [Fin.val_mul, Fin.val_ofNat, Fin.val_ofNat, Fin.val_one', ← Nat.mul_mod]
    have : 1 ≡ U * U' [MOD j ^ (2 * m)] := (Nat.modEq_iff_dvd).2 (by push_cast; exact h2)
    exact this.symm
  let Φ : (D → Fin (j ^ (2 * m))) ≃ (D → Fin (j ^ (2 * m))) :=
    { toFun := fun x => Function.update x i (x i * Fin.ofNat (j ^ (2 * m)) U)
      invFun := fun x => Function.update x i (x i * Fin.ofNat (j ^ (2 * m)) U')
      left_inv := fun x => by
        funext d
        rcases eq_or_ne d i with rfl | hd
        · simp only [Function.update_self]; rw [mul_assoc, hUU, mul_one]
        · simp [Function.update_of_ne hd]
      right_inv := fun x => by
        funext d
        rcases eq_or_ne d i with rfl | hd
        · simp only [Function.update_self]; rw [mul_assoc, mul_comm (Fin.ofNat (j ^ (2 * m)) U'), hUU, mul_one]
        · simp [Function.update_of_ne hd] }
  refine gridSum_comp_equiv hf hm _ Φ fun x a => ?_
  rw [mulVec_diagonal]
  rcases eq_or_ne a i with rfl | ha
  · have hΦ : (Φ x a : ℕ) = ((x a : ℕ) * U) % j ^ (2 * m) := by
      simp only [Φ, Equiv.coe_fn_mk, Function.update_self]
      rw [Fin.val_mul, Fin.val_ofNat, Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod]
    simp only [Function.update_self, gridPt]
    rw [hΦ]
    have e : u * (((x a : ℕ) : ℚ) / (j : ℚ) ^ m) - ((((x a : ℕ) * U) % j ^ (2 * m) : ℕ) : ℚ) / (j : ℚ) ^ m =
        ((u - U) * ((x a : ℕ) : ℚ)) / (j : ℚ) ^ m + ((((x a : ℕ) * U : ℕ) : ℚ) / (j : ℚ) ^ m -
        ((((x a : ℕ) * U) % j ^ (2 * m) : ℕ) : ℚ) / (j : ℚ) ^ m) := by push_cast; ring
    rw [e]
    have h1 : JInt j (2 * m) ((u - U) * ((x a : ℕ) : ℚ)) := by simpa using hU.mul_int ((x a : ℕ) : ℤ)
    exact (h1.div_pow hj).add hj (jInt_mod hj m _)
  · have hΦ : Φ x a = x a := by simp [Φ, Function.update_of_ne ha]
    simp only [Function.update_of_ne ha, gridPt, hΦ, Pi.one_apply, one_mul, sub_self]
    exact jInt_zero j m hj

end ArtinAllFieldsProofs.AdelicMatrixGridSums
