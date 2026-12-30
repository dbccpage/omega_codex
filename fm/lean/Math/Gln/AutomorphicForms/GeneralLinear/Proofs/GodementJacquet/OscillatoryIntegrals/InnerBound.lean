import Gln.AutomorphicForms.GeneralLinear.Proofs.GodementJacquet.OscillatoryIntegrals.LineDerivative

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology ContDiff

noncomputable section
namespace GeneralLinearForms.GodementJacquet.OscillatoryIntegralCoordinates
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ReductionTheory

variable {n l : ℕ}

def FourierCharacter (y ξ : Fin l → ℝ) : ℂ := exp (-(2 * Real.pi * I * (ξ ⬝ᵥ y : ℝ)))

theorem norm_fourierCharacter (y ξ : Fin l → ℝ) : ‖FourierCharacter y ξ‖ = 1 := by
  rw [FourierCharacter, Complex.norm_exp]; simp

theorem continuous_fourierCharacter (y : Fin l → ℝ) : Continuous (FourierCharacter y) := by
  unfold FourierCharacter dotProduct
  fun_prop

theorem hasLineDerivAt_EE (y : Fin l → ℝ) (a : Fin l) (ξ : Fin l → ℝ) :
    HasLineDerivAt ℝ (FourierCharacter y) (-(2 * Real.pi * I * y a) * FourierCharacter y ξ) ξ (Pi.single a 1) := by
  have e : ∀ t : ℝ, (ξ + t • (Pi.single a 1 : Fin l → ℝ)) ⬝ᵥ y = ξ ⬝ᵥ y + t * y a := by
    intro t; simp [add_dotProduct, smul_dotProduct, single_dotProduct]
  have h1 : HasDerivAt (fun t : ℝ => ((ξ ⬝ᵥ y + t * y a : ℝ) : ℂ)) ((1 * y a : ℝ) : ℂ) 0 :=
    (((hasDerivAt_id (0 : ℝ)).mul_const (y a)).const_add _).ofReal_comp
  have h2 : HasDerivAt (fun t : ℝ => cexp (-(2 * Real.pi * I * ((ξ ⬝ᵥ y + t * y a : ℝ) : ℂ))))
      (cexp (-(2 * Real.pi * I * ((ξ ⬝ᵥ y + 0 * y a : ℝ) : ℂ))) * -(2 * Real.pi * I * ((1 * y a : ℝ) : ℂ))) 0 :=
    ((h1.const_mul (2 * Real.pi * I)).neg).cexp
  unfold HasLineDerivAt
  have e2 : -(2 * Real.pi * I * y a) * FourierCharacter y ξ = cexp (-(2 * Real.pi * I * ((ξ ⬝ᵥ y + 0 * y a : ℝ) : ℂ))) *
      -(2 * Real.pi * I * ((1 * y a : ℝ) : ℂ)) := by
    rw [zero_mul, add_zero, one_mul, FourierCharacter]; ring
  have e3 : (fun t : ℝ => FourierCharacter y (ξ + t • Pi.single a 1)) =
      fun t : ℝ => cexp (-(2 * Real.pi * I * ((ξ ⬝ᵥ y + t * y a : ℝ) : ℂ))) := by
    funext t; rw [FourierCharacter, e]
  rw [e2, e3]; exact h2

theorem inn_eq_integral_fourierCharacter (F : (Fin l → ℝ) → ℂ) (Φ : GL (Fin n) ℝ → ℂ) (x y : Fin l → ℝ) (g : GL (Fin n) ℝ) :
    inn l F Φ x y g = ∫ ξ, FourierCharacter y ξ * (F ξ * Φ (hh x g ξ)) :=
  integral_congr_ae (Eventually.of_forall fun ξ => by simp only [FourierCharacter, hh]; ring)

section main
variable (L : Fin n) (hL : L.val + 1 = l) (p0 : Fin l) (hp : p0.val + 1 = l) {F : (Fin l → ℝ) → ℂ} {Φ : GL (Fin n) ℝ → ℂ}
  (x y : Fin l → ℝ) (g : GL (Fin n) ℝ)
include hL hp

theorem T_int (hF : Bump l F) (hΦ : IsSmoothOnRealGroup Φ) : Integrable fun ξ => FourierCharacter y ξ * (F ξ * Φ (hh x g ξ)) :=
  ((continuous_fourierCharacter y).mul (K_cont L hL p0 hp x g hF hΦ)).integrable_of_hasCompactSupport (K_cs x g hF).mul_left

theorem ibp (hF : Bump l F) (hΦ : IsSmoothOnRealGroup Φ) (a : Fin l) : (2 * Real.pi * I * y a) * inn l F Φ x y g =
    inn l (fun ξ => fderiv ℝ F ξ (Pi.single a 1)) Φ x y g + ∑ c, ∑ d, ∑ e, ((g.inv c L * g.val e d : ℝ) : ℂ) *
      inn l (fun ξ => F ξ * (mm p0 a e ξ : ℂ)) (wd [(c, d)] Φ) x y g := by
  have hd := bump_d hF (Pi.single a 1)
  have hm := fun e : Fin n => bump_mul p0 hp hF (mm p0 a e) (contDiffOn_mm p0 a e)
  have hw : ∀ c d, IsSmoothOnRealGroup (wd [(c, d)] Φ) := fun c d => GeneralLinearForms.Proofs₂.SmoothWordDerivatives.smooth_elemDeriv hΦ c d
  have i1 := T_int L hL p0 hp x y g hd hΦ
  have i2 : ∀ c d e, Integrable fun ξ => ((g.inv c L * g.val e d : ℝ) : ℂ) *
      (FourierCharacter y ξ * ((F ξ * (mm p0 a e ξ : ℂ)) * wd [(c, d)] Φ (hh x g ξ))) :=
    fun c d e => (T_int L hL p0 hp x y g (hm e) (hw c d)).const_mul _
  have i3 : Integrable fun ξ => ∑ c, ∑ d, ∑ e, ((g.inv c L * g.val e d : ℝ) : ℂ) *
      (FourierCharacter y ξ * ((F ξ * (mm p0 a e ξ : ℂ)) * wd [(c, d)] Φ (hh x g ξ))) :=
    integrable_finsetSum _ fun c _ => integrable_finsetSum _ fun d _ => integrable_finsetSum _ fun e _ => i2 c d e
  have key : ∀ ξ, FourierCharacter y ξ * (fderiv ℝ F ξ (Pi.single a 1) * Φ (hh x g ξ) +
      ∑ c, ∑ d, ∑ e, ((g.inv c L * g.val e d : ℝ) : ℂ) * ((F ξ * (mm p0 a e ξ : ℂ)) * wd [(c, d)] Φ (hh x g ξ))) =
      FourierCharacter y ξ * (fderiv ℝ F ξ (Pi.single a 1) * Φ (hh x g ξ)) + ∑ c, ∑ d, ∑ e, ((g.inv c L * g.val e d : ℝ) : ℂ) *
      (FourierCharacter y ξ * ((F ξ * (mm p0 a e ξ : ℂ)) * wd [(c, d)] Φ (hh x g ξ))) := by
    intro ξ
    rw [mul_add]; congr 1
    simp only [Finset.mul_sum]
    refine Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun d _ => Finset.sum_congr rfl fun e _ => ?_
    ring
  have P := integral_bilinear_hasLineDerivAt_right_eq_neg_left_of_integrable (μ := (volume : Measure (Fin l → ℝ)))
    (B := ContinuousLinearMap.mul ℝ ℂ) (f := FourierCharacter y) (f' := fun ξ => -(2 * Real.pi * I * y a) * FourierCharacter y ξ)
    (g := fun ξ => F ξ * Φ (hh x g ξ)) (g' := fun ξ => fderiv ℝ F ξ (Pi.single a 1) * Φ (hh x g ξ) +
      ∑ c, ∑ d, ∑ e, ((g.inv c L * g.val e d : ℝ) : ℂ) * ((F ξ * (mm p0 a e ξ : ℂ)) * wd [(c, d)] Φ (hh x g ξ)))
    (v := Pi.single a 1)
    (by simp only [ContinuousLinearMap.mul_apply', mul_assoc]; exact (T_int L hL p0 hp x y g hF hΦ).const_mul _)
    (by simp only [ContinuousLinearMap.mul_apply', key]; exact i1.add i3)
    (by simp only [ContinuousLinearMap.mul_apply']; exact T_int L hL p0 hp x y g hF hΦ)
    (fun ξ _ => hasLineDerivAt_EE y a ξ) (fun ξ _ => K_line L hL p0 hp x g hF hΦ a ξ)
  simp only [ContinuousLinearMap.mul_apply'] at P
  simp only [key] at P
  have R : ∀ ξ, -(2 * Real.pi * I * y a) * FourierCharacter y ξ * (F ξ * Φ (hh x g ξ)) =
      -(2 * Real.pi * I * y a) * (FourierCharacter y ξ * (F ξ * Φ (hh x g ξ))) := fun ξ => mul_assoc _ _ _
  simp only [R] at P
  rw [integral_add i1 i3, integral_const_mul, ← inn_eq_integral_fourierCharacter, ← inn_eq_integral_fourierCharacter] at P
  rw [integral_finsetSum _ fun c _ => integrable_finsetSum _ fun d _ => integrable_finsetSum _ fun e _ => i2 c d e] at P
  have Q : ∀ c, ∫ ξ, ∑ d, ∑ e, ((g.inv c L * g.val e d : ℝ) : ℂ) *
      (FourierCharacter y ξ * ((F ξ * (mm p0 a e ξ : ℂ)) * wd [(c, d)] Φ (hh x g ξ))) = ∑ d, ∑ e, ((g.inv c L * g.val e d : ℝ) : ℂ) *
      inn l (fun ξ => F ξ * (mm p0 a e ξ : ℂ)) (wd [(c, d)] Φ) x y g := by
    intro c
    rw [integral_finsetSum _ fun d _ => integrable_finsetSum _ fun e _ => i2 c d e]
    refine Finset.sum_congr rfl fun d _ => ?_
    rw [integral_finsetSum _ fun e _ => i2 c d e]
    refine Finset.sum_congr rfl fun e _ => ?_
    rw [integral_const_mul, ← inn_eq_integral_fourierCharacter]
  simp only [Q] at P
  rw [P]; ring

theorem hh_inv_eq_mul_rowM (ξ : Fin l → ℝ) (h : ξ ∈ NonzeroCoordinateSet p0) :
    (hh x g ξ).inv = g.inv * rowReplacedIdentity₂ l (ext ξ) * ((col l x : GL (Fin n) ℝ)⁻¹).val := by
  show ((hh x g ξ)⁻¹).val = _
  rw [hh, _root_.mul_inv_rev, _root_.mul_inv_rev, inv_inv, Units.val_mul, Units.val_mul, gam_val L hL p0 hp ξ h, Matrix.mul_assoc]
  rfl

theorem Bn_hh_of_norm_sub_le (ξ : Fin l → ℝ) (h : ‖ξ - e0 l‖ ≤ 1 / 2) (C : ℝ) (hC : 1 ≤ C) (hg : HasEntriesBoundedBy C g) :
    HasEntriesBoundedBy ((n : ℝ) ^ 2 * 3 * C * (1 + ‖x‖)) (hh x g ξ) := by
  have hU : ξ ∈ NonzeroCoordinateSet p0 := ne_of_gt (by linarith [(box p0 hp ξ h).1])
  have hx : 0 ≤ 1 + ‖x‖ := by positivity
  intro a b
  constructor
  · rw [hh, Units.val_mul, Units.val_mul, gam_inv L hL p0 hp ξ hU]
    refine (norm_mul_apply_le_of_norm_apply_le _ _ _ C (by positivity) (norm_mul_apply_le_of_norm_apply_le _ _ (1 + ‖x‖) 3 hx (col_le x)
      (norm_rowReplacedIdentity_apply_le _ (abs_inverseRowEntry_le_three p0 hp ξ h))) (fun a b => (hg a b).1) a b).trans (le_of_eq (by ring))
  · rw [hh_inv_eq_mul_rowM L hL p0 hp x g ξ hU]
    refine (norm_mul_apply_le_of_norm_apply_le _ _ _ (1 + ‖x‖) (by positivity) (norm_mul_apply_le_of_norm_apply_le _ _ C 3 (by linarith) (fun a b => (hg a b).2)
      (norm_rowReplacedIdentity_apply_le _ fun b => (ext_le p0 hp ξ h b).trans (by norm_num))) (col_le' x) a b).trans (le_of_eq (by ring))

theorem base (hF : Bump l F) (r M : ℕ) (B : ℝ) (hU : HasDerivativeGrowthBound r M B Φ) (C : ℝ) (hC : 1 ≤ C) (hg : HasEntriesBoundedBy C g) :
    ‖inn l F Φ x y g‖ ≤ (∫ ξ, ‖F ξ‖) * ((n : ℝ) ^ 2 * 3) ^ r * B * C ^ r * (1 + ‖x‖) ^ r := by
  have hn : (1 : ℝ) ≤ n := by
    have : 0 < n := Fin.pos L
    exact_mod_cast this
  have hD : 1 ≤ (n : ℝ) ^ 2 * 3 * C * (1 + ‖x‖) := by
    have h1 : (1 : ℝ) ≤ (n : ℝ) ^ 2 * 3 := by nlinarith
    have h2 : (1 : ℝ) ≤ 1 + ‖x‖ := by linarith [norm_nonneg x]
    exact one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le h1 hC) h2
  have hi : Integrable fun ξ => ‖F ξ‖ * (B * ((n : ℝ) ^ 2 * 3 * C * (1 + ‖x‖)) ^ r) :=
    (hF.1.continuous.integrable_of_hasCompactSupport (bump_cs hF)).norm.mul_const _
  rw [inn_eq_integral_fourierCharacter]
  refine (norm_integral_le_of_norm_le hi (Eventually.of_forall fun ξ => ?_)).trans (le_of_eq ?_)
  · rw [norm_mul, norm_fourierCharacter, one_mul, norm_mul]
    by_cases h0 : F ξ = 0
    · simp [h0]
    · exact mul_le_mul_of_nonneg_left (hU [] (Nat.zero_le _) _ _ hD (Bn_hh_of_norm_sub_le L hL p0 hp x g ξ (hF.2 ξ h0) C hC hg)) (norm_nonneg _)
  · rw [integral_mul_const, mul_pow, mul_pow]; ring
end main
end GeneralLinearForms.GodementJacquet.OscillatoryIntegralCoordinates
