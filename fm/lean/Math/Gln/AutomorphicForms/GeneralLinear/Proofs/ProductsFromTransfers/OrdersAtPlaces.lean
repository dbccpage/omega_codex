import Gln.AutomorphicForms.GeneralLinear.ProductsFromTransfers.UnramifiedHeckeCharacters
import Gln.AutomorphicForms.GeneralLinear.Proofs.GodementJacquet.HeckeCharacters.ArchimedeanExponent

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix
open scoped Classical Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.HeckeCharacterOnUnitIdeles
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ProductsFromTransfers
open GeneralLinearForms.GodementJacquet.HeckeCharacterArchimedeanExponent (r r_mul r_one)
open GeneralLinearForms.Proofs₂.CharacterExtension₂ (placeCoord_mul placeCoord_one placeCoord_unit_ne_zero continuous_placeCoord ui val_ui_eq_pinf)

variable {k : Type} [Field k] [NumberField k]

def oz (n : InfinitePlace k → ℤ) (x : EE k) : ℂ := ∏ w, (cz w x / ‖cz w x‖) ^ n w

theorem archimedeanCharacter_eq_mul_exp (n : InfinitePlace k → ℤ) (t : InfinitePlace k → ℝ) (x : EE k) :
    archimedeanTypeCharacter n t x = oz n x * exp (I * (r t x : ℝ)) := rfl

theorem oz_map_mul (n : InfinitePlace k → ℤ) (x y : EE k) : oz n (x * y) = oz n x * oz n y := by
  unfold oz
  rw [← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun w _ => ?_
  rw [placeCoord_mul, norm_mul, ← mul_zpow]
  congr 1
  push_cast
  rw [mul_div_mul_comm]

theorem oz_map_one (n : InfinitePlace k → ℤ) : oz n (1 : EE k) = 1 := by
  unfold oz
  refine Finset.prod_eq_one fun w _ => ?_
  rw [placeCoord_one]
  simp

theorem norm_oz_units_eq_one (n : InfinitePlace k → ℤ) (x : (EE k)ˣ) : ‖oz n (x : EE k)‖ = 1 := by
  unfold oz
  rw [norm_prod]
  refine Finset.prod_eq_one fun w _ => ?_
  have h : ‖cz w (x : EE k)‖ ≠ 0 := norm_ne_zero_iff.2 (placeCoord_unit_ne_zero w x)
  rw [norm_zpow, norm_div, Complex.norm_real, norm_norm, div_self h, _root_.one_zpow]

theorem continuous_oz_comp_of_cz_ne_zero (n : InfinitePlace k → ℤ) {X : Type} [TopologicalSpace X] (F : X → EE k) (hF : Continuous F)
    (hu : ∀ x w, cz w (F x) ≠ 0) : Continuous fun x => oz n (F x) := by
  unfold oz
  refine continuous_finsetProd _ fun w _ => ?_
  have hc : Continuous fun x => cz w (F x) := (continuous_placeCoord w).comp hF
  have hn : ∀ x, ((‖cz w (F x)‖ : ℝ) : ℂ) ≠ 0 := fun x => ofReal_ne_zero.2 (norm_ne_zero_iff.2 (hu x w))
  refine (hc.div (continuous_ofReal.comp hc.norm) hn).zpow₀ _ fun x => Or.inl (div_ne_zero (hu x w) (hn x))

theorem aW_map_mul_units (n : InfinitePlace k → ℤ) (t : InfinitePlace k → ℝ) (x y : (EE k)ˣ) :
    archimedeanTypeCharacter n t ((x : EE k) * y) = archimedeanTypeCharacter n t x * archimedeanTypeCharacter n t y := by
  rw [archimedeanCharacter_eq_mul_exp, archimedeanCharacter_eq_mul_exp, archimedeanCharacter_eq_mul_exp, oz_map_mul, r_mul, ofReal_add, mul_add, Complex.exp_add]
  ring

theorem aW_map_one (n : InfinitePlace k → ℤ) (t : InfinitePlace k → ℝ) : archimedeanTypeCharacter n t (1 : EE k) = 1 := by
  rw [archimedeanCharacter_eq_mul_exp, oz_map_one, r_one]
  simp

theorem norm_aW_units_eq_one (n : InfinitePlace k → ℤ) (t : InfinitePlace k → ℝ) (x : (EE k)ˣ) : ‖archimedeanTypeCharacter n t (x : EE k)‖ = 1 := by
  rw [archimedeanCharacter_eq_mul_exp, norm_mul, norm_oz_units_eq_one, mul_comm I, Complex.norm_exp_ofReal_mul_I, one_mul]

def Φ (n : InfinitePlace k → ℤ) (t : InfinitePlace k → ℝ) (a : (Ad k)ˣ) : ℂ := archimedeanTypeCharacter n t (pinf (a : Ad k))

theorem Φ_mul (n : InfinitePlace k → ℤ) (t : InfinitePlace k → ℝ) (a b : (Ad k)ˣ) : Φ n t (a * b) = Φ n t a * Φ n t b := by
  unfold Φ
  rw [Units.val_mul, map_mul, ← val_ui_eq_pinf, ← val_ui_eq_pinf, aW_map_mul_units]

theorem infinityTypeCharacter_eq_one_of_infinitePart_eq_one (n : InfinitePlace k → ℤ) (t : InfinitePlace k → ℝ) (a : (Ad k)ˣ) (h : pinf (a : Ad k) = 1) : Φ n t a = 1 := by
  unfold Φ
  rw [h, aW_map_one]

theorem Φ_one (n : InfinitePlace k → ℤ) (t : InfinitePlace k → ℝ) : Φ n t 1 = 1 := infinityTypeCharacter_eq_one_of_infinitePart_eq_one n t 1 (by rw [Units.val_one, map_one])

theorem Φ_norm (n : InfinitePlace k → ℤ) (t : InfinitePlace k → ℝ) (a : (Ad k)ˣ) : ‖Φ n t a‖ = 1 := by
  unfold Φ
  rw [← val_ui_eq_pinf, norm_aW_units_eq_one]

theorem Φ_cont (n : InfinitePlace k → ℤ) (t : InfinitePlace k → ℝ) (hp : Continuous (pinf (k := k))) :
    Continuous fun a : (Ad k)ˣ => Φ n t a := by
  have hF : Continuous fun a : (Ad k)ˣ => pinf (a : Ad k) := hp.comp Units.continuous_val
  have hne : ∀ (a : (Ad k)ˣ) w, cz w (pinf (a : Ad k)) ≠ 0 := fun a w => by
    rw [← val_ui_eq_pinf]; exact placeCoord_unit_ne_zero w _
  unfold Φ
  simp only [archimedeanCharacter_eq_mul_exp]
  refine (continuous_oz_comp_of_cz_ne_zero _ _ hF hne).mul (Complex.continuous_exp.comp (continuous_const.mul (continuous_ofReal.comp ?_)))
  unfold r
  refine continuous_finsetSum _ fun w _ => continuous_const.mul ?_
  exact (continuous_norm.comp ((continuous_placeCoord w).comp hF)).log fun a => norm_ne_zero_iff.2 (hne a w)

theorem order_eq_of_pow_dvd_of_not_pow_succ_dvd (w : Pl k) (γ : 𝓞 k) (j : ℕ) (h0 : γ ≠ 0) (h1 : w.asIdeal ^ j ∣ Ideal.span {γ})
    (h2 : ¬ w.asIdeal ^ (j + 1) ∣ Ideal.span {γ}) : ConverseTheoremPreliminaries.placeOrder₆ w (γ : k) = j := by
  rw [← HeightOneSpectrum.intValuation_le_pow_iff_dvd] at h1 h2
  have hne : w.intValuation γ ≠ 0 := HeightOneSpectrum.intValuation_ne_zero _ _ h0
  have e : w.valuation k (γ : k) = w.intValuation γ := HeightOneSpectrum.valuation_of_algebraMap _ _
  rw [ConverseTheoremPreliminaries.placeOrder₆, e]
  rw [← WithZero.exp_log hne, WithZero.exp_le_exp] at h1 h2
  push_cast at h2
  omega

theorem order_eq_of_span_eq_pow (v : Pl k) (γ : 𝓞 k) (j : ℕ) (h : Ideal.span {γ} = v.asIdeal ^ j) : γ ≠ 0 ∧ ConverseTheoremPreliminaries.placeOrder₆ v (γ : k) = j := by
  have h0 : γ ≠ 0 := by
    rintro rfl
    rw [Ideal.span_singleton_eq_bot.2 rfl] at h
    exact pow_ne_zero j v.ne_bot h.symm
  refine ⟨h0, order_eq_of_pow_dvd_of_not_pow_succ_dvd v γ j h0 (by rw [h]) ?_⟩
  rw [h]
  intro hd
  exact absurd (Ideal.le_of_dvd hd) (not_le_of_gt (Ideal.pow_succ_lt_pow v.ne_bot j))

theorem order_eq_zero_of_span_eq_pow_of_ne (v w : Pl k) (γ : 𝓞 k) (j : ℕ) (h : Ideal.span {γ} = v.asIdeal ^ j) (hw : w ≠ v) : ConverseTheoremPreliminaries.placeOrder₆ w (γ : k) = 0 := by
  have := order_eq_of_pow_dvd_of_not_pow_succ_dvd w γ 0 (order_eq_of_span_eq_pow v γ j h).1 (by simp) (by
    rw [h, zero_add, pow_one]
    intro hd
    have h3 := Ideal.le_of_dvd (w.prime.dvd_of_dvd_pow hd)
    exact hw (HeightOneSpectrum.ext (v.isMaximal.eq_of_le w.isPrime.ne_top h3).symm))
  simpa using this

end GeneralLinearForms.Proofs₂.HeckeCharacterOnUnitIdeles
