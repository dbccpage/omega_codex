import Gln.ForMathlib.PowerSeries.Adic
import Gln.ForMathlib.Compatibility.MemLp
import Gln.ForMathlib.Compatibility02.LemmasPart03
later_mathlib

open scoped PowerSeries

theorem AddChar.map_sum_eq_prod {ι G M : Type*} [AddCommMonoid G] [CommMonoid M] (ψ : AddChar G M)
    (s : Finset ι) (g : ι → G) : ψ (∑ i ∈ s, g i) = ∏ i ∈ s, ψ (g i) :=
  map_prod ψ.toMonoidHom (fun i => Multiplicative.ofAdd (g i)) s

namespace PowerSeries

variable {A B : Type*} [CommRing A] [CommRing B] [Algebra ℚ A] [Algebra ℚ B]

theorem eq_subst_exp_iff {f : A⟦X⟧} {η : ℕ → A} :
    f = (exp A).subst (mk fun M => -(M : ℚ)⁻¹ • η M) ↔
      constantCoeff f = 1 ∧ CompatibilityTheory.PowerSeries.derivative A f = -f * mk fun n => η (n + 1) := by
  have : IsAddTorsionFree A := .of_module_rat A
  set g : A⟦X⟧ := mk fun M => -(M : ℚ)⁻¹ • η M
  set e : A⟦X⟧ := (exp A).subst g
  have small : constantCoeff g = 0 := by simp [g]
  have derivative_g : CompatibilityTheory.PowerSeries.derivative A g = -mk fun n => η (n + 1) := ext fun n => by
    have cancel : ((n + 1 : ℕ) : ℚ)⁻¹ • (n + 1) • η (n + 1) = η (n + 1) := by
      rw [← Nat.cast_smul_eq_nsmul ℚ, inv_smul_smul₀ (by positivity)]
    simpa [g, coeff_derivative, mul_comm] using cancel
  have e_initial : constantCoeff e = 1 :=
    (GeneralLemmas.constantCoeff_subst_of_constantCoeff_zero small _).trans constantCoeff_exp
  have e_solves : CompatibilityTheory.PowerSeries.derivative A e = -e * mk fun n => η (n + 1) := by
    simp [e, derivative_subst (.of_constantCoeff_zero' small), derivative_exp, derivative_g]
  refine ⟨by rintro rfl; exact ⟨e_initial, e_solves⟩, fun ⟨f_initial, f_solves⟩ => ?_⟩
  have initial : constantCoeff (f - e) = 0 := by simp [f_initial, e_initial]
  have solves : CompatibilityTheory.PowerSeries.derivative A (f - e) = (f - e) * -mk fun n => η (n + 1) := by
    rw [map_sub, f_solves, e_solves]
    ring
  exact sub_eq_zero.1 <| MvPowerSeries.eq_zero_of_pderiv_mem_span (F := fun _ : Unit ↦ f - e)
    (fun _ ↦ initial) (fun _ _ ↦ by simpa using! Ideal.mem_span_singleton.2 ⟨_, solves⟩) ()

noncomputable def ofPowerSums : AddChar (ℕ → A) A⟦X⟧ where
  toFun η := (exp A).subst (mk fun M => -(M : ℚ)⁻¹ • η M)
  map_zero_eq_one' := (eq_subst_exp_iff.2 ⟨by simp, by ext; simp⟩).symm
  map_add_eq_mul' η ξ := by
    obtain ⟨η_initial, η_solves⟩ := (eq_subst_exp_iff (η := η)).1 rfl
    obtain ⟨ξ_initial, ξ_solves⟩ := (eq_subst_exp_iff (η := ξ)).1 rfl
    have add : (mk fun n => (η + ξ) (n + 1)) = (mk fun n => η (n + 1)) + mk fun n => ξ (n + 1) :=
      rfl
    refine (eq_subst_exp_iff.2 ⟨by rw [map_mul, η_initial, ξ_initial, mul_one], ?_⟩).symm
    rw [add, Derivation.leibniz, η_solves, ξ_solves, smul_eq_mul, smul_eq_mul]
    ring

theorem constantCoeff_ofPowerSums (η : ℕ → A) : constantCoeff (ofPowerSums η) = 1 :=
  (eq_subst_exp_iff.1 rfl).1

theorem map_ofPowerSums (φ : A →+* B) (η : ℕ → A) :
    map φ (ofPowerSums η) = ofPowerSums fun M => φ (η M) := by
  have exponent : map φ (mk fun M => -(M : ℚ)⁻¹ • η M) = mk fun M => -(M : ℚ)⁻¹ • φ (η M) := by
    ext
    simp [map_rat_smul]
  exact (map_subst (.of_constantCoeff_zero' (by simp)) _).trans (congrArg₂ _ exponent (map_exp φ))

theorem ofPowerSums_ite_dvd {a : ℕ} (ha : a ≠ 0) (w : A) :
    ofPowerSums (fun M : ℕ => if a ∣ M then a • w ^ (M / a) else 0) = 1 - C w * X ^ a := by
  refine (eq_subst_exp_iff.2 ⟨by simp [ha], ext fun n => ?_⟩).symm
  simp only [neg_sub, sub_mul, one_mul, mul_assoc, coeff_derivative, map_sub, coeff_C_mul,
    coeff_X_pow_mul', coeff_X_pow, coeff_mk]
  obtain small | ⟨m, rfl⟩ := (lt_or_ge n a).imp_right Nat.exists_eq_add_of_le
  ·
    obtain rfl | ne := eq_or_ne (n + 1) a
    · simp [mul_comm]
    · have not_dvd : ¬a ∣ n + 1 := Nat.not_dvd_of_pos_of_lt n.succ_pos (by omega)
      simp [ne, not_dvd, small.not_ge]
  ·
    simp [add_assoc, Nat.add_div_left _ ha.bot_lt, pow_succ', mul_left_comm]

end PowerSeries
