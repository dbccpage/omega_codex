import Gln.AutomorphicForms.GeneralLinear.Proofs.SphericalVectors.Archimedean.Rotations

open Filter Complex Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.SimpleRootFunctionalProof
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.ArchimedeanWhittaker GeneralLinearForms.JacquetFunctionals GeneralLinearForms.SphericalVectors GeneralLinearForms.Proofs₂.IntertwiningAnnulusIntegral GeneralLinearForms.Proofs₂.IntertwinerConvergentIntegral

variable {n : ℕ}

theorem dd1 : dd ℝ = 1 := Module.finrank_self ℝ
theorem modulus_real_eq_abs₂ (x : ℝ) : md x = |x| := by simp [md, dd1]

theorem character_eq_exp_log_of_pos (x : CharacterEntry) (t : ℝˣ) (ht : 0 < t.val) : ch x t = exp (x.2 * Real.log t.val) := by
  have : cc t.val / ((‖t.val‖ : ℝ) : ℂ) = 1 := by
    have h0 : ((t.val : ℝ) : ℂ) ≠ 0 := by exact_mod_cast ht.ne'
    simp [ArchimedeanWhittaker.cc, abs_of_pos ht, h0]
  rw [ArchimedeanWhittaker.ch, this, _root_.one_zpow, one_mul, modulus_real_eq_abs₂, abs_of_pos ht]

theorem character_neg_one_sq (x : CharacterEntry) : ch x (-1 : ℝˣ) ^ 2 = 1 := by
  have : cc ((-1 : ℝˣ)).val / ((‖((-1 : ℝˣ)).val‖ : ℝ) : ℂ) = -1 := by simp [ArchimedeanWhittaker.cc]
  rw [ArchimedeanWhittaker.ch, this, modulus_real_eq_abs₂]
  simp only [Units.val_neg, Units.val_one, abs_neg, abs_one, Real.log_one, ofReal_zero, mul_zero, Complex.exp_zero, mul_one]
  rw [← zpow_natCast, ← _root_.zpow_mul, mul_comm, _root_.zpow_mul]; simp

theorem val (x : CharacterEntry) (y : ℝ) (t : ℝˣ) (ht : t.val = (√(1 + y ^ 2))⁻¹) :
    ch x t * ((md t.val : ℝ) : ℂ) = ((1 + y ^ 2 : ℝ) : ℂ) ^ (-(x.2 + 1) / 2) := by
  have hp : 0 < 1 + y ^ 2 := by positivity
  have ht0 : 0 < t.val := by rw [ht]; positivity
  have hl : Real.log t.val = -(Real.log (1 + y ^ 2)) / 2 := by rw [ht, Real.log_inv, Real.log_sqrt hp.le]; ring
  have h3 : ((t.val : ℝ) : ℂ) = exp ((Real.log t.val : ℝ) : ℂ) := by rw [← ofReal_exp, Real.exp_log ht0]
  rw [character_eq_exp_log_of_pos _ _ ht0, modulus_real_eq_abs₂, abs_of_pos ht0, h3, ← Complex.exp_add,
    cpow_def_of_ne_zero (by exact_mod_cast hp.ne'), ← ofReal_log hp.le, hl]
  congr 1; push_cast; ring

theorem alg (C M F A : ℂ) (hC : C ≠ 0) (hM : M ≠ 0) (h : F = C⁻¹ * M⁻¹ * A) : A = C * M * F := by
  rw [h]; field_simp

theorem pt {L : List CharacterEntry} {f : GL (Fin n) ℝ → ℂ} (hf : f ∈ NormalisedPrincipalSeries L) (hx : FxK (MonoidHom.id _) f) {p q : Fin n} (hq : p.val + 1 = q.val) (y : ℝ) :
    f (transpositionMatrix₂ p q * ex (single p q y)) = ch (L.getD p 0) (-1 : ℝˣ) * (((1 + y ^ 2 : ℝ) : ℂ) ^ (-((L.getD p 0 - L.getD q 0).2 + 1) / 2) * f 1) := by
  have hp : 0 < 1 + y ^ 2 := by positivity
  have hr : (√(1 + y ^ 2))⁻¹ ≠ 0 := by positivity
  have hpq : p < q := by rw [Fin.lt_def]; omega
  have h := hom hf hq (Units.mk0 _ hr) y
  have ht0 : 0 < (Units.mk0 _ hr : ℝˣ).val := by rw [Units.val_mk0]; positivity
  rw [fix hpq _ y (Units.mk0 _ hr).ne_zero (by rw [Units.val_mk0, inv_pow, Real.sq_sqrt hp.le]; field_simp) f hx] at h
  have hc : ch (L.getD p 0 - L.getD q 0) (Units.mk0 _ hr : ℝˣ) ≠ 0 := by rw [character_eq_exp_log_of_pos _ _ ht0]; exact Complex.exp_ne_zero _
  have hm : ((md (Units.mk0 _ hr : ℝˣ).val : ℝ) : ℂ) ≠ 0 := by
    rw [modulus_real_eq_abs₂, abs_of_pos ht0]; exact_mod_cast ht0.ne'
  rw [apply_swap_mul_exp_single hf hq y, ← val _ y (Units.mk0 _ hr) rfl, alg _ _ _ _ hc hm h]

theorem main : JacquetFunctionals.SimpleRootIntertwiningIntegral → St_beta → SimpleRootFunctionalOnFixedVector := by
  intro hell hbeta μ n p q ρ L hμ hq hρ hpar hre f₀ hf hfx
  obtain ⟨-, h2⟩ := hell ℝ μ n 0 p q ρ hμ hq hρ L hre f₀ hf
  obtain ⟨-, hb⟩ := hbeta μ _ hμ hre
  rw [h2]
  simp_rw [pt hf hfx hq]
  rw [integral_const_mul, integral_mul_const, hb]
  have hw : wt ℝ (L.getD p 0 - L.getD q 0).1 = 0 := by
    have : ((L.getD p 0).1 - (L.getD q 0).1) % 2 = 0 := by omega
    rw [wt, if_pos dd1, Prod.fst_sub, this]; rfl
  have e1 : iL ℝ (L.getD p 0 - L.getD q 0) = (Gammaℝ (L.getD p 0 - L.getD q 0).2)⁻¹ := by
    rw [iL, if_pos dd1, hw]; simp
  have e2 : iL ℝ (L.getD p 0 - L.getD q 0 + (0, 1)) = (Gammaℝ ((L.getD p 0 - L.getD q 0).2 + 1))⁻¹ := by
    rw [iL, if_pos dd1]
    simp only [Prod.fst_add, Prod.snd_add, add_zero, hw]; simp
  have hG := Gammaℝ_ne_zero_of_re_pos hre
  have hc := character_neg_one_sq (L.getD p 0)
  rw [e1, e2]
  generalize Gammaℝ (L.getD p 0 - L.getD q 0).2 = G at *
  generalize Gammaℝ ((L.getD p 0 - L.getD q 0).2 + 1) = G1 at *
  generalize ch (L.getD p 0) (-1 : ℝˣ) = c at *
  rw [show G⁻¹ * c * (c * (G / G1 * f₀ 1)) = c ^ 2 * (G⁻¹ * G) * (G1⁻¹ * f₀ 1) by ring, hc, inv_mul_cancel₀ hG]; ring

end GeneralLinearForms.Proofs₂.SimpleRootFunctionalProof
