import Mathlib
import Gln.ArtinConjecture.AllFieldsProofs.Operators.FourierRiemannSums.ChangeOfVariablesElementary
set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.style.haveILetI false
noncomputable section
open Matrix
namespace ArtinAllFieldsProofs.AdelicMatrixGridSums
variable {D : Type} [Fintype D] [DecidableEq D] {𝕜 : Type} [Field 𝕜]

theorem jInt_int {j : ℕ} (hj : j.Prime) (t : ℤ) : JInt j 0 (t : ℚ) := by simpa using jInt_pow_mul_int j 0 hj t

theorem transvection_mulVec (i k : D) (c : ℚ) (x : D → ℚ) :
    transvection i k c *ᵥ x = Function.update x i (x i + c * x k) := by
  funext a
  rw [transvection, add_mulVec, one_mulVec, Pi.add_apply]
  rcases eq_or_ne a i with rfl | ha
  · simp [Matrix.mulVec, dotProduct, single_apply]
  · simp [Matrix.mulVec, dotProduct, single_apply, ha, Ne.symm ha, Function.update_of_ne ha]

theorem nonneg_of_jInt {j : ℕ} (hj : j.Prime) {x : ℚ} (h : JInt j 0 x) (hx : x ≠ 0) : 0 ≤ padicValRat j x := by
  haveI : Fact j.Prime := ⟨hj⟩
  obtain ⟨a, b, b0, hb, e⟩ := h.ne_zero_den
  rw [pow_zero, one_mul] at e
  have hb' : (b : ℚ) ≠ 0 := by exact_mod_cast b0
  have ha : (a : ℚ) ≠ 0 := by rw [← e]; exact mul_ne_zero hx hb'
  have := padicValRat.mul (p := j) hx hb'
  rw [e, padicValRat.of_int, padicValRat.of_nat, padicValNat.eq_zero_of_not_dvd hb] at this
  have h2 : (0 : ℤ) ≤ padicValInt j a := Int.natCast_nonneg _
  push_cast at this
  omega

theorem val_eq_zero_of_unit {j : ℕ} (hj : j.Prime) {u : ℚ} (hu : JInt j 0 u) (hu' : JInt j 0 u⁻¹) (h0 : u ≠ 0) :
    padicValRat j u = 0 := by
  haveI : Fact j.Prime := ⟨hj⟩
  have h1 := nonneg_of_jInt hj hu h0
  have h2 := nonneg_of_jInt hj hu' (inv_ne_zero h0)
  rw [padicValRat.inv] at h2
  omega

theorem transvection_int {j : ℕ} (hj : j.Prime) {i k : D} (hik : i ≠ k) {c : ℚ} (hc : JInt j 0 c) :
    ChV D j 𝕜 (transvection i k c) := fun f m₀ hf => by
  have hone : JInt j 0 1 := by simpa using jInt_int hj 1
  have bnd : ∀ c' : ℚ, JInt j 0 c' → HasIntegralScaledEntries j (transvection i k c') 0 := fun c' hc' a b => by
    simp only [pow_zero, one_mul, transvection, Matrix.add_apply, Matrix.one_apply, Matrix.single_apply]
    split_ifs <;> (try simp only [add_zero, zero_add]) <;>
      first | exact hone | exact hc' | exact hone.add hj hc' | exact jInt_zero j 0 hj
  have hinv : transvection i k (-c) * transvection i k c = 1 := by
    rw [transvection_mul_transvection_same i k hik, neg_add_cancel, transvection_zero]
  have hg := good_comp hj hf _ _ hinv (bnd c hc) (bnd (-c) hc.neg)
  refine ⟨m₀, by simpa using hg, fun m hm => ?_⟩
  rw [det_transvection_of_ne i k hik, padicValRat.one, zpow_zero, one_mul]
  haveI : NeZero (j ^ (2 * m)) := ⟨pow_ne_zero _ hj.ne_zero⟩
  obtain ⟨C, hC⟩ := hc.approx hj (2 * m)
  let Φ : (D → Fin (j ^ (2 * m))) ≃ (D → Fin (j ^ (2 * m))) :=
    { toFun := fun x => Function.update x i (x i + (Fin.ofNat (j ^ (2 * m)) C) * x k)
      invFun := fun x => Function.update x i (x i - (Fin.ofNat (j ^ (2 * m)) C) * x k)
      left_inv := fun x => by
        funext d
        rcases eq_or_ne d i with rfl | hd
        · simp [Function.update_of_ne hik.symm]
        · simp [Function.update_of_ne hd]
      right_inv := fun x => by
        funext d
        rcases eq_or_ne d i with rfl | hd
        · simp [Function.update_of_ne hik.symm]
        · simp [Function.update_of_ne hd] }
  refine gridSum_comp_equiv hf hm _ Φ fun x a => ?_
  rw [transvection_mulVec]
  rcases eq_or_ne a i with rfl | ha
  · have hΦ : (Φ x a : ℕ) = ((x a : ℕ) + C * (x k : ℕ)) % j ^ (2 * m) := by
      simp only [Φ, Equiv.coe_fn_mk, Function.update_self]
      rw [Fin.val_add, Fin.val_mul, Fin.val_ofNat]
      simp [Nat.add_mod, Nat.mul_mod, Nat.mod_mod]
    simp only [Function.update_self, gridPt]
    rw [hΦ]
    have e : ((x a : ℕ) : ℚ) / (j : ℚ) ^ m + c * (((x k : ℕ) : ℚ) / (j : ℚ) ^ m) -
        ((((x a : ℕ) + C * (x k : ℕ)) % j ^ (2 * m) : ℕ) : ℚ) / (j : ℚ) ^ m =
        ((c - C) * ((x k : ℕ) : ℚ)) / (j : ℚ) ^ m + ((((x a : ℕ) + C * (x k : ℕ) : ℕ) : ℚ) / (j : ℚ) ^ m -
        ((((x a : ℕ) + C * (x k : ℕ)) % j ^ (2 * m) : ℕ) : ℚ) / (j : ℚ) ^ m) := by push_cast; ring
    rw [e]
    have h1 : JInt j (2 * m) ((c - C) * ((x k : ℕ) : ℚ)) := by simpa using hC.mul_int ((x k : ℕ) : ℤ)
    exact (h1.div_pow hj).add hj (jInt_mod hj m _)
  · have hΦ : Φ x a = x a := by simp [Φ, Function.update_of_ne ha]
    simp only [Function.update_of_ne ha, gridPt, hΦ, sub_self]
    exact jInt_zero j m hj

end ArtinAllFieldsProofs.AdelicMatrixGridSums
