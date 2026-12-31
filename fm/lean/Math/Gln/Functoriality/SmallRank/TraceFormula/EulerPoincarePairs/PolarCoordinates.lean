import Mathlib
import Gln.Functoriality.SmallRank.TraceFormula.EulerPoincarePairs.Statement
import Gln.Functoriality.SmallRank.RealGroups.LanglandsClassification.MeasureLemmas
import Gln.Functoriality.SmallRank.Statements.SimpleTraceFormula.QuotientIntegrals
section
open MeasureTheory Set ENNReal
noncomputable section
namespace QuaternionJacquetLanglands.A2
theorem sq_sub (g : ℝ → ℝ≥0∞) :
    ∫⁻ t in Ioi (0 : ℝ), g t = ∫⁻ r in Ioi (0 : ℝ), ENNReal.ofReal (2 * r) * g (r ^ 2) := by
  have h := lintegral_image_eq_lintegral_abs_deriv_mul (s := Ioi (0 : ℝ)) (f := fun r => r ^ 2)
    (f' := fun r => 2 * r) measurableSet_Ioi
    (fun x _ => by simpa using (hasDerivAt_pow 2 x).hasDerivWithinAt)
    (fun a ha b hb e => by
      have ha' : (0 : ℝ) < a := ha
      have hb' : (0 : ℝ) < b := hb
      exact (pow_left_inj₀ ha'.le hb'.le two_ne_zero).1 e) g
  have im : (fun r : ℝ => r ^ 2) '' Ioi 0 = Ioi 0 := by
    ext t
    constructor
    · rintro ⟨r, hr, rfl⟩
      have hr' : (0 : ℝ) < r := hr
      exact pow_pos hr' 2
    · intro ht
      have ht' : (0 : ℝ) < t := ht
      exact ⟨Real.sqrt t, Real.sqrt_pos.2 ht', Real.sq_sqrt ht'.le⟩
  rw [im] at h
  rw [h]
  refine setLIntegral_congr_fun measurableSet_Ioi fun r hr => ?_
  have hr' : (0 : ℝ) < r := hr
  simp only [abs_of_pos (mul_pos two_pos hr')]
theorem polar_one {f : ℝ → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ z : ℂ, f (‖z‖ ^ 2) = ENNReal.ofReal Real.pi * ∫⁻ t in Ioi (0 : ℝ), f t := by
  rw [← Complex.lintegral_comp_polarCoord_symm (fun z => f (‖z‖ ^ 2)), sq_sub]
  have e1 : ∫⁻ p in polarCoord.target, ENNReal.ofReal p.1 • f (‖Complex.polarCoord.symm p‖ ^ 2) =
      ∫⁻ p in polarCoord.target, ENNReal.ofReal p.1 * f (p.1 ^ 2) := by
    refine setLIntegral_congr_fun (by rw [polarCoord_target]; exact measurableSet_Ioi.prod measurableSet_Ioo) fun p _ => ?_
    simp
  rw [e1, polarCoord_target, Measure.volume_eq_prod, ← Measure.prod_restrict,
    lintegral_prod _ (by
      exact ((ENNReal.measurable_ofReal.comp measurable_fst).mul
        (hf.comp (measurable_fst.pow_const 2))).aemeasurable)]
  simp only [lintegral_const, Measure.restrict_apply MeasurableSet.univ, univ_inter, Real.volume_Ioo]
  rw [← lintegral_const_mul' _ _ (by simp)]
  refine setLIntegral_congr_fun measurableSet_Ioi fun r hr => ?_
  have hr' : (0 : ℝ) < r := hr
  rw [show Real.pi - -Real.pi = Real.pi * 2 by ring, ENNReal.ofReal_mul Real.pi_pos.le,
    ENNReal.ofReal_mul (by positivity : (0 : ℝ) ≤ 2)]
  ring
theorem tr_sub {g : ℝ → ℝ≥0∞} {Q : ℝ} (hQ : 0 ≤ Q) :
    ∫⁻ P in Ioi (0 : ℝ), (if Q < P then g (P - Q) else 0) = ∫⁻ D in Ioi (0 : ℝ), g D := by
  have h := lintegral_sub_right_eq_self (μ := (volume : Measure ℝ)) ((Ioi (0 : ℝ)).indicator g) Q
  rw [lintegral_indicator measurableSet_Ioi] at h
  rw [← h, ← lintegral_indicator measurableSet_Ioi]
  refine lintegral_congr fun P => ?_
  by_cases hP : Q < P
  · have : (0 : ℝ) < P := lt_of_le_of_lt hQ hP
    simp [indicator, hP, this]
  · simp [indicator, hP]
theorem sc_sub (g : ℝ → ℝ≥0∞) {D : ℝ} (hD : 0 < D) :
    ∫⁻ Q in Ioi (0 : ℝ), g Q = ENNReal.ofReal D * ∫⁻ u in Ioi (0 : ℝ), g (u * D) := by
  have h := lintegral_image_eq_lintegral_abs_deriv_mul (s := Ioi (0 : ℝ)) (f := fun u => u * D)
    (f' := fun _ => D) measurableSet_Ioi
    (fun x _ => by simpa using ((hasDerivAt_id x).mul_const D).hasDerivWithinAt)
    (fun a _ b _ e => mul_right_cancel₀ hD.ne' e) g
  have im : (fun u : ℝ => u * D) '' Ioi 0 = Ioi 0 := by
    ext t
    constructor
    · rintro ⟨r, hr, rfl⟩
      exact mul_pos hr hD
    · intro ht
      exact ⟨t / D, div_pos ht hD, div_mul_cancel₀ _ hD.ne'⟩
  rw [im] at h
  rw [h, abs_of_pos hD, lintegral_const_mul' _ _ (by simp)]
theorem ex_sub (g : ℝ → ℝ≥0∞) :
    ∫⁻ D in Ioi (0 : ℝ), g D = ∫⁻ s, ENNReal.ofReal (Real.exp s) * g (Real.exp s) := by
  have h := lintegral_image_eq_lintegral_abs_deriv_mul (s := (univ : Set ℝ)) (f := Real.exp)
    (f' := Real.exp) MeasurableSet.univ
    (fun x _ => (Real.hasDerivAt_exp x).hasDerivWithinAt) Real.exp_injective.injOn g
  rw [image_univ, Real.range_exp] at h
  rw [h, Measure.restrict_univ]
  exact lintegral_congr fun s => by rw [abs_of_pos (Real.exp_pos s)]
def bb (φ : ℝ × ℝ → ℝ≥0∞) (P Q : ℝ) : ℝ≥0∞ :=
  if Q < P then ENNReal.ofReal ((P - Q) ^ 2)⁻¹ * φ (Real.log (P - Q), Q / (P - Q)) else 0
theorem measurable_bb₂ {φ : ℝ × ℝ → ℝ≥0∞} (hφ : Measurable φ) : Measurable fun x : ℝ × ℝ => bb φ x.1 x.2 := by
  unfold bb
  refine Measurable.ite (measurableSet_lt measurable_snd measurable_fst) ?_ measurable_const
  fun_prop
theorem lintegral_bb_eq {φ : ℝ × ℝ → ℝ≥0∞} (hφ : Measurable φ) :
    ∫⁻ Q in Ioi (0 : ℝ), ∫⁻ P in Ioi (0 : ℝ), bb φ P Q = ∫⁻ s, ∫⁻ u in Ioi (0 : ℝ), φ (s, u) := by
  have s1 : ∫⁻ Q in Ioi (0 : ℝ), ∫⁻ P in Ioi (0 : ℝ), bb φ P Q =
      ∫⁻ Q in Ioi (0 : ℝ), ∫⁻ D in Ioi (0 : ℝ), ENNReal.ofReal (D ^ 2)⁻¹ * φ (Real.log D, Q / D) :=
    setLIntegral_congr_fun measurableSet_Ioi fun Q hQ =>
      tr_sub (g := fun D => ENNReal.ofReal (D ^ 2)⁻¹ * φ (Real.log D, Q / D)) (le_of_lt hQ)
  rw [s1, lintegral_lintegral_swap (by
    refine Measurable.aemeasurable ?_
    unfold Function.uncurry
    fun_prop)]
  have s2 : ∫⁻ D in Ioi (0 : ℝ), ∫⁻ Q in Ioi (0 : ℝ), ENNReal.ofReal (D ^ 2)⁻¹ * φ (Real.log D, Q / D) =
      ∫⁻ D in Ioi (0 : ℝ), ENNReal.ofReal D⁻¹ * ∫⁻ u in Ioi (0 : ℝ), φ (Real.log D, u) :=
    setLIntegral_congr_fun measurableSet_Ioi fun D hD => by
      have hD' : (0 : ℝ) < D := hD
      rw [sc_sub _ hD']
      simp only [mul_div_cancel_right₀ _ hD'.ne']
      rw [lintegral_const_mul' _ _ (by simp), ← mul_assoc, ← ENNReal.ofReal_mul hD'.le]
      congr 2
      field_simp
  rw [s2, ex_sub]
  refine lintegral_congr fun s => ?_
  rw [← mul_assoc, ← ENNReal.ofReal_mul (Real.exp_pos s).le, mul_inv_cancel₀ (Real.exp_pos s).ne']
  simp
end QuaternionJacquetLanglands.A2
end
end
section
open MeasureTheory Matrix Complex
noncomputable section
namespace QuaternionJacquetLanglands.ConstantTermVanishing₂
theorem expDiagonal_val₂ (s r : ℝ) : (dg s r).val = !![Real.exp (s / 2 + r), 0; 0, Real.exp (s / 2 - r)] := rfl
theorem realUnipotent_val (x : ℝ) : (nx x).val = !![1, x; 0, 1] := rfl
theorem eta_val : eta.val = !![1, 0; 0, -1] := rfl
theorem expDiagonal_mul₂ (s r s' r' : ℝ) : dg s r * dg s' r' = dg (s + s') (r + r') := Units.ext (by
  rw [Units.val_mul, expDiagonal_val₂, expDiagonal_val₂, expDiagonal_val₂, mul_fin_two]
  have e1 : Real.exp (s / 2 + r) * Real.exp (s' / 2 + r') = Real.exp ((s + s') / 2 + (r + r')) := by
    rw [← Real.exp_add]; ring_nf
  have e2 : Real.exp (s / 2 - r) * Real.exp (s' / 2 - r') = Real.exp ((s + s') / 2 - (r + r')) := by
    rw [← Real.exp_add]; ring_nf
  simp [e1, e2])
theorem expDiagonal_zero₂ : dg 0 0 = 1 := Units.ext (by
  rw [expDiagonal_val₂]; ext i j; fin_cases i <;> fin_cases j <;> simp)
theorem inv_diagonal_param_eq_neg (s r : ℝ) : (dg s r)⁻¹ = dg (-s) (-r) :=
  inv_eq_of_mul_eq_one_right (by rw [expDiagonal_mul₂]; simp [expDiagonal_zero₂])
theorem nx_mul_nx (x y : ℝ) : nx x * nx y = nx (x + y) := Units.ext (by
  rw [Units.val_mul, realUnipotent_val, realUnipotent_val, realUnipotent_val, mul_fin_two]; simp [add_comm])
theorem realUnipotent_zero : nx 0 = 1 := Units.ext (by
  rw [realUnipotent_val]; ext i j; fin_cases i <;> fin_cases j <;> simp)
theorem realUnipotent_inv (x : ℝ) : (nx x)⁻¹ = nx (-x) :=
  inv_eq_of_mul_eq_one_right (by rw [nx_mul_nx]; simp [realUnipotent_zero])
theorem realUnipotent_mul_expDiagonal (c s r : ℝ) : nx c * dg s r = dg s r * nx (c * Real.exp (-2 * r)) := Units.ext (by
  rw [Units.val_mul, Units.val_mul, realUnipotent_val, realUnipotent_val, expDiagonal_val₂, mul_fin_two, mul_fin_two]
  have e : Real.exp (s / 2 + r) * Real.exp (-2 * r) = Real.exp (s / 2 - r) := by
    rw [← Real.exp_add]; ring_nf
  have e' : Real.exp (s / 2 + r) * (c * Real.exp (-(2 * r))) = c * Real.exp (s / 2 - r) := by
    rw [show -(2 * r) = -2 * r by ring, ← e]; ring
  simp [e'])
theorem eta_sq : eta * eta = 1 := Units.ext (by
  rw [Units.val_mul, eta_val, mul_fin_two]; ext i j; fin_cases i <;> fin_cases j <;> simp)
theorem eta_inv : eta⁻¹ = eta := inv_eq_of_mul_eq_one_right eta_sq
theorem eta_mid (s r x : ℝ) : eta * dg s r * nx x * eta = dg s r * nx (-1 * x) := Units.ext (by
  simp only [Units.val_mul, eta_val, realUnipotent_val, expDiagonal_val₂, mul_fin_two]
  ext i j; fin_cases i <;> fin_cases j <;> simp)
theorem one_mid (s r x : ℝ) : (1 : RealGL2) * dg s r * nx x * 1 = dg s r * nx (1 * x) := by simp
theorem core (a b p q c s r d e s₂ r₂ : ℝ) : rot a * dg p q * nx c * (dg s r * nx d) * nx e * dg s₂ r₂ * rot b =
    rot a * (dg (p + s + s₂) (q + r + r₂) * nx ((c * Real.exp (-2 * r) + d + e) * Real.exp (-2 * r₂))) * rot b := by
  have h1 : nx c * (dg s r * nx d) * nx e = dg s r * nx (c * Real.exp (-2 * r) + d + e) := by
    rw [← mul_assoc, realUnipotent_mul_expDiagonal, mul_assoc, nx_mul_nx, mul_assoc, nx_mul_nx, add_assoc]
  calc _ = rot a * dg p q * (nx c * (dg s r * nx d) * nx e) * dg s₂ r₂ * rot b := by simp only [mul_assoc]
    _ = rot a * dg p q * (dg s r * (nx (c * Real.exp (-2 * r) + d + e) * dg s₂ r₂)) * rot b := by
        rw [h1]; simp only [mul_assoc]
    _ = _ := by
        rw [realUnipotent_mul_expDiagonal, ← mul_assoc (dg s r), expDiagonal_mul₂, mul_assoc (rot a) (dg p q), ← mul_assoc (dg p q), expDiagonal_mul₂,
          add_assoc p, add_assoc q]
theorem int_affine (h : ℝ → ℂ) (a d : ℝ) (ha : a ≠ 0) : ∫ x : ℝ, h (a * x + d) = |a⁻¹| • ∫ y, h y := by
  have e : ∫ x : ℝ, h (a * x + d) = |a⁻¹| • ∫ y, h (y + d) := Measure.integral_comp_mul_left (fun y => h (y + d)) a
  rw [e, integral_add_right_eq_self h d]
theorem same {k : ℤ} {t : RealGL2 → ℂ} (ht : HasWeightType₂ k k t) (ε : RealGL2) (σ : ℝ) (hσ : |σ| = 1)
    (hm : ∀ s r x, ε * dg s r * nx x * ε = dg s r * nx (σ * x)) (θ₁ s₁ r₁ x₁ θ₂ s₂ r₂ x₂ s r : ℝ) :
    ∫ x : ℝ, t ((rot (-θ₁) * dg (-s₁) (-r₁) * nx (-x₁) * ε) * dg s r * nx x * (ε * nx x₂ * dg s₂ r₂ * rot θ₂)) =
      cexp (-((k * (-θ₁) + k * θ₂ : ℝ) * I)) * (Real.exp (2 * r₂) * Real.exp (-(r₂ - r₁)) : ℝ) * Real.exp (-r) *
        AbelTransform₂ t ((s₂ - s₁) + s) ((r₂ - r₁) + r) := by
  set P := (s₂ - s₁) + s
  set Q := (r₂ - r₁) + r
  set ρ := Real.exp (-2 * r₂) with hρ
  have hρ0 : 0 < ρ := Real.exp_pos _
  set c := -x₁ * Real.exp (-2 * r) with hc
  have key : ∀ x, t ((rot (-θ₁) * dg (-s₁) (-r₁) * nx (-x₁) * ε) * dg s r * nx x * (ε * nx x₂ * dg s₂ r₂ * rot θ₂)) =
      cexp (-((k * (-θ₁) + k * θ₂ : ℝ) * I)) * t (dg P Q * nx ((σ * ρ) * x + (c + x₂) * ρ)) := fun x => by
    have e1 : (rot (-θ₁) * dg (-s₁) (-r₁) * nx (-x₁) * ε) * dg s r * nx x * (ε * nx x₂ * dg s₂ r₂ * rot θ₂) =
        rot (-θ₁) * dg (-s₁) (-r₁) * nx (-x₁) * (ε * dg s r * nx x * ε) * nx x₂ * dg s₂ r₂ * rot θ₂ := by
      simp only [mul_assoc]
    rw [e1, hm, core, ht.wt]
    have e2 : -s₁ + s + s₂ = P := by simp only [P]; ring
    have e3 : -r₁ + r + r₂ = Q := by simp only [Q]; ring
    have e4 : (-x₁ * Real.exp (-2 * r) + σ * x + x₂) * Real.exp (-2 * r₂) = (σ * ρ) * x + (c + x₂) * ρ := by
      simp only [hc, hρ]; ring
    rw [e2, e3, e4]
    push_cast
    rfl
  simp only [key]
  rw [integral_const_mul]
  have ha : σ * ρ ≠ 0 := mul_ne_zero (by intro h; simp [h] at hσ) hρ0.ne'
  rw [int_affine (fun y => t (dg P Q * nx y)) _ _ ha]
  have e5 : |(σ * ρ)⁻¹| = Real.exp (2 * r₂) := by
    rw [abs_inv, abs_mul, hσ, one_mul, abs_of_pos hρ0, hρ, ← Real.exp_neg]; ring_nf
  have e6 : ∫ y : ℝ, t (dg P Q * nx y) = (Real.exp (-Q) : ℝ) * AbelTransform₂ t P Q := by
    rw [AbelTransform₂, ← mul_assoc, ← ofReal_mul, ← Real.exp_add]; simp
  have e7 : Real.exp (-Q) = Real.exp (-(r₂ - r₁)) * Real.exp (-r) := by
    rw [← Real.exp_add]; simp only [Q]; ring_nf
  rw [e5, e6, e7, Complex.real_smul]
  push_cast
  ring
theorem rot_inv (θ : ℝ) : (rot θ)⁻¹ = rot (-θ) :=
  inv_eq_of_mul_eq_one_right (Units.ext (by
    show (rot θ).val * (rot (-θ)).val = 1
    have e : ∀ a : ℝ, (rot a).val = !![Real.cos a, Real.sin a; -Real.sin a, Real.cos a] := fun _ => rfl
    rw [e, e, mul_fin_two]
    ext i j; fin_cases i <;> fin_cases j <;> simp [Real.cos_neg, Real.sin_neg]
    · nlinarith [Real.sin_sq_add_cos_sq θ]
    · ring
    · ring
    · nlinarith [Real.sin_sq_add_cos_sq θ]))
theorem det_of (e : Bool) (x s r θ : ℝ) :
    (((if e then eta else 1) * nx x * dg s r * rot θ : RealGL2)).val.det = (if e then -1 else 1) * Real.exp s := by
  have e1 : (nx x).val.det = 1 := by rw [realUnipotent_val, det_fin_two_of]; ring
  have e2 : (dg s r).val.det = Real.exp s := by
    rw [expDiagonal_val₂, det_fin_two_of, mul_zero, sub_zero, ← Real.exp_add]; ring_nf
  have e3 : (rot θ).val.det = 1 := by
    have e : (rot θ).val = !![Real.cos θ, Real.sin θ; -Real.sin θ, Real.cos θ] := rfl
    rw [e, det_fin_two_of]; nlinarith [Real.sin_sq_add_cos_sq θ]
  have e4 : eta.val.det = -1 := by rw [eta_val, det_fin_two_of]; ring
  simp only [Units.val_mul, det_mul, e1, e2, e3]
  cases e <;> simp [e4]
theorem rw_real (S : RealGL2BasicProperties) (G₁ G₂ : RealGL2) (k : ℤ) : ∃ (ζ : ℂ) (s₀ r₀ : ℝ), ∀ t, HasWeightType₂ k k t → ∀ s r,
    ∫ x : ℝ, t (G₁ * dg s r * nx x * G₂) = ζ * Real.exp (-r) * AbelTransform₂ t (s₀ + s) (r₀ + r) := by
  obtain ⟨e₂, x₂, s₂, r₂, θ₂, h₂⟩ := S.2.2.1 G₂
  obtain ⟨e₁, x₁, s₁, r₁, θ₁, h₁⟩ := S.2.2.1 G₁⁻¹
  have hG : ∀ ε : RealGL2, ε⁻¹ = ε → G₁⁻¹ = ε * nx x₁ * dg s₁ r₁ * rot θ₁ →
      G₁ = rot (-θ₁) * dg (-s₁) (-r₁) * nx (-x₁) * ε := fun ε hε h => by
    have : G₁ = (ε * nx x₁ * dg s₁ r₁ * rot θ₁)⁻¹ := by rw [← h, inv_inv]
    rw [this]
    simp only [_root_.mul_inv_rev, rot_inv, inv_diagonal_param_eq_neg, realUnipotent_inv, hε, mul_assoc]
  have d1 := det_of e₁ x₁ s₁ r₁ θ₁
  have d2 := det_of e₂ x₂ s₂ r₂ θ₂
  rw [← h₁] at d1
  rw [← h₂] at d2
  have hneg : (if e₁ then (-1 : ℝ) else 1) * (if e₂ then -1 else 1) = -1 → ∃ (ζ : ℂ) (s₀ r₀ : ℝ), ∀ t, HasWeightType₂ k k t → ∀ s r,
      ∫ x : ℝ, t (G₁ * dg s r * nx x * G₂) = ζ * Real.exp (-r) * AbelTransform₂ t (s₀ + s) (r₀ + r) := fun hs => by
    refine ⟨0, 0, 0, fun t ht s r => ?_⟩
    have hz : ∀ x, t (G₁ * dg s r * nx x * G₂) = 0 := fun x => by
      refine ht.neg _ ?_
      have e1 : (nx x).val.det = 1 := by rw [realUnipotent_val, det_fin_two_of]; ring
      have e2 : (dg s r).val.det = Real.exp s := by
        rw [expDiagonal_val₂, det_fin_two_of, mul_zero, sub_zero, ← Real.exp_add]; ring_nf
      have e3 : G₁.val.det * (G₁⁻¹).val.det = 1 := by
        rw [← det_mul, ← Units.val_mul, mul_inv_cancel]; simp
      simp only [Units.val_mul, det_mul, e1, e2, d2, mul_one]
      have p1 := Real.exp_pos s₁
      have p2 := Real.exp_pos s₂
      have p3 := Real.exp_pos s
      rw [d1] at e3
      have e4 : G₁.val.det * (if e₂ then (-1 : ℝ) else 1) * Real.exp s₁ = -1 := by
        have : G₁.val.det * (if e₂ then (-1 : ℝ) else 1) * Real.exp s₁ =
            (G₁.val.det * ((if e₁ then -1 else 1) * Real.exp s₁)) * ((if e₁ then -1 else 1) * (if e₂ then -1 else 1)) := by
          cases e₁ <;> simp <;> ring
        rw [this, e3, hs]; ring
      have e5 : G₁.val.det * (if e₂ then (-1 : ℝ) else 1) < 0 := by
        by_contra hc
        rw [not_lt] at hc
        have := mul_nonneg hc p1.le
        linarith
      have : G₁.val.det * Real.exp s * ((if e₂ then -1 else 1) * Real.exp s₂) =
          (G₁.val.det * (if e₂ then (-1 : ℝ) else 1)) * (Real.exp s * Real.exp s₂) := by ring
      rw [this]
      exact mul_neg_of_neg_of_pos e5 (mul_pos p3 p2)
    simp [hz]
  cases e₁ <;> cases e₂
  · refine ⟨cexp (-((k * (-θ₁) + k * θ₂ : ℝ) * I)) * (Real.exp (2 * r₂) * Real.exp (-(r₂ - r₁)) : ℝ),
      s₂ - s₁, r₂ - r₁, fun t ht s r => ?_⟩
    have g1 := hG 1 inv_one (by simpa using h₁)
    have g2 : G₂ = 1 * nx x₂ * dg s₂ r₂ * rot θ₂ := by simpa using h₂
    rw [g1, g2]
    exact same ht 1 1 (by simp) one_mid θ₁ s₁ r₁ x₁ θ₂ s₂ r₂ x₂ s r
  · exact hneg (by simp)
  · exact hneg (by simp)
  · refine ⟨cexp (-((k * (-θ₁) + k * θ₂ : ℝ) * I)) * (Real.exp (2 * r₂) * Real.exp (-(r₂ - r₁)) : ℝ),
      s₂ - s₁, r₂ - r₁, fun t ht s r => ?_⟩
    have g1 := hG eta eta_inv (by simpa using h₁)
    have g2 : G₂ = eta * nx x₂ * dg s₂ r₂ * rot θ₂ := by simpa using h₂
    rw [g1, g2]
    exact same ht eta (-1) (by simp) eta_mid θ₁ s₁ r₁ x₁ θ₂ s₂ r₂ x₂ s r
end QuaternionJacquetLanglands.ConstantTermVanishing₂
end
end
section
open scoped ComplexConjugate Classical
open MeasureTheory Filter Matrix Complex
noncomputable section
namespace QuaternionJacquetLanglands.HyperbolicOrbitalCoordinates

def dU (p q : ℝ) (h : p * q ≠ 0) : RealGL2 := GeneralLinearGroup.mkOfDetNeZero !![p, 0; 0, q] (by
  simpa [det_fin_two_of] using h)

lemma realDiagonalUnit_val (p q : ℝ) (h : p * q ≠ 0) : (dU p q h).val = !![p, 0; 0, q] := rfl

def IsRealDiagonal (d : RealGL2) : Prop := d.val 0 1 = 0 ∧ d.val 1 0 = 0

lemma isRealDiagonal_realDiagonalUnit (p q : ℝ) (h : p * q ≠ 0) : IsRealDiagonal (dU p q h) := by
  simp [IsRealDiagonal, realDiagonalUnit_val]

lemma realMatrix_eta_fin_two (M : Matrix (Fin 2) (Fin 2) ℝ) : M = !![M 0 0, M 0 1; M 1 0, M 1 1] := by
  ext i j
  fin_cases i <;> fin_cases j <;> rfl

lemma val_eq_of_isRealDiagonal {d : RealGL2} (h : IsRealDiagonal d) : d.val = !![d.val 0 0, 0; 0, d.val 1 1] := by
  conv_lhs => rw [realMatrix_eta_fin_two d.val, h.1, h.2]

lemma realGL2_det_eq₂ (g : RealGL2) : g.val.det = g.val 0 0 * g.val 1 1 - g.val 0 1 * g.val 1 0 := det_fin_two _

lemma det_ne (g : RealGL2) : g.val.det ≠ 0 := by
  have := g.isUnit
  exact ((Matrix.isUnit_iff_isUnit_det _).1 this).ne_zero

lemma isRealDiagonal_comm {d e : RealGL2} (h : IsRealDiagonal d) (h' : IsRealDiagonal e) : d * e = e * d := by
  apply Units.ext
  simp only [Units.val_mul]
  rw [val_eq_of_isRealDiagonal h, val_eq_of_isRealDiagonal h']
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two, mul_comm]

lemma isRealDiagonal_mul {d e : RealGL2} (h : IsRealDiagonal d) (h' : IsRealDiagonal e) : IsRealDiagonal (d * e) := by
  have e1 := val_eq_of_isRealDiagonal h
  have e2 := val_eq_of_isRealDiagonal h'
  constructor <;> simp only [Units.val_mul] <;> rw [e1, e2] <;> simp [Matrix.mul_apply, Fin.sum_univ_two]

lemma isRealDiagonal_of_comm {a b : ℝ} (hab : a * b ≠ 0) (hne : a ≠ b) {d : RealGL2} (h : dU a b hab * d = d * dU a b hab) : IsRealDiagonal d := by
  have e := congrArg Units.val h
  simp only [Units.val_mul, realDiagonalUnit_val] at e
  have e01 := congrFun (congrFun e 0) 1
  have e10 := congrFun (congrFun e 1) 0
  simp [Matrix.mul_apply, Fin.sum_univ_two] at e01 e10
  have hd : a - b ≠ 0 := sub_ne_zero.2 hne
  constructor
  · have : (a - b) * d.val 0 1 = 0 := by linear_combination e01
    exact (mul_eq_zero.1 this).resolve_left hd
  · have : (a - b) * d.val 1 0 = 0 := by linear_combination -e10
    exact (mul_eq_zero.1 this).resolve_left hd

lemma roots2 (γ : RealGL2) (hs : γ.val.charpoly.Separable) (hn : ¬ Irreducible γ.val.charpoly) :
    ∃ a b : ℝ, a ≠ b ∧ a + b = γ.val.trace ∧ a * b = γ.val.det := by
  have hm : γ.val.charpoly.Monic := Matrix.charpoly_monic _
  have hd : γ.val.charpoly.natDegree = 2 := by simpa using Matrix.charpoly_natDegree_eq_dim γ.val
  have hr : γ.val.charpoly.roots ≠ 0 := fun h0 =>
    hn ((hm.irreducible_iff_roots_eq_zero_of_degree_le_three (by omega) (by omega)).2 h0)
  obtain ⟨a, ha⟩ := Multiset.exists_mem_of_ne_zero hr
  have hroot : γ.val.charpoly.IsRoot a := (Polynomial.mem_roots'.1 ha).2
  have hc := Matrix.charpoly_fin_two γ.val
  have ev : a ^ 2 - γ.val.trace * a + γ.val.det = 0 := by
    have := hroot
    rw [Polynomial.IsRoot.def, hc] at this
    simpa using this
  refine ⟨a, γ.val.trace - a, ?_, by ring, by linear_combination -ev⟩
  intro hab
  obtain ⟨u, v, huv⟩ := Polynomial.separable_def _ |>.1 hs
  have e := congrArg (Polynomial.eval a) huv
  have hder : Polynomial.eval a (Polynomial.derivative γ.val.charpoly) = 0 := by
    rw [hc]
    simp [Polynomial.derivative_X_pow]
    linear_combination hab
  rw [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_mul, hder, hroot.eq_zero] at e
  simp at e

lemma exists_conj_diagonal_of_separable_of_not_irreducible (γ : RealGL2) (hs : γ.val.charpoly.Separable) (hn : ¬ Irreducible γ.val.charpoly) :
    ∃ (h : RealGL2) (a b : ℝ) (hab : a * b ≠ 0), a ≠ b ∧ γ = h * dU a b hab * h⁻¹ := by
  obtain ⟨a, b, hne, h1, h2⟩ := roots2 γ hs hn
  have ht : γ.val.trace = γ.val 0 0 + γ.val 1 1 := Matrix.trace_fin_two _
  have hdet := realGL2_det_eq₂ γ
  have hab : a * b ≠ 0 := by rw [h2]; exact det_ne γ
  set p := γ.val 0 0 with hp
  set q := γ.val 0 1 with hq
  set r := γ.val 1 0 with hr
  set t := γ.val 1 1 with hti
  have hM : γ.val = !![p, q; r, t] := realMatrix_eta_fin_two _
  rw [ht] at h1
  rw [hdet] at h2
  have fin : ∀ (h : RealGL2) (a b : ℝ) (hab : a * b ≠ 0), γ.val * h.val = h.val * !![a, 0; 0, b] →
      γ = h * dU a b hab * h⁻¹ := by
    intro h a b hab e
    have : γ * h = h * dU a b hab := Units.ext (by simpa [realDiagonalUnit_val] using e)
    rw [← this]
    group
  by_cases hq0 : q = 0
  · have hpt : p ≠ t := by
      intro e
      rw [hq0, ← e] at h2
      rw [← e] at h1
      apply hne
      have : (a - b) ^ 2 = 0 := by linear_combination (a + b + p + p) * h1 - 4 * h2
      exact sub_eq_zero.1 (pow_eq_zero_iff (two_ne_zero)|>.1 this)
    have hpt' : p * t ≠ 0 := by
      have := det_ne γ
      rw [hdet, hq0] at this
      simpa using this
    refine ⟨GeneralLinearGroup.mkOfDetNeZero !![p - t, 0; r, 1] (by
      simpa [det_fin_two_of, sub_eq_zero] using hpt), p, t, hpt', hpt, fin _ _ _ _ ?_⟩
    rw [hM, hq0]
    simp only [GeneralLinearGroup.val_mkOfDetNeZero]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two] <;> ring
  · refine ⟨GeneralLinearGroup.mkOfDetNeZero !![q, q; a - p, b - p] (by
      rw [det_fin_two_of]
      have : q * (b - p) - q * (a - p) = q * (b - a) := by ring
      rw [this]
      exact mul_ne_zero hq0 (sub_ne_zero.2 hne.symm)), a, b, hab, hne, fin _ _ _ _ ?_⟩
    rw [hM]
    simp only [GeneralLinearGroup.val_mkOfDetNeZero]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
    · ring
    · ring
    · linear_combination h2 - a * h1
    · linear_combination h2 - b * h1

end QuaternionJacquetLanglands.HyperbolicOrbitalCoordinates
end
end
section
open scoped ComplexConjugate Classical
open MeasureTheory Filter Matrix Complex
noncomputable section
namespace QuaternionJacquetLanglands.HyperbolicOrbitalCoordinates

lemma cont_ent (i j : Fin 2) : Continuous fun g : RealGL2 => g.val i j :=
  Units.continuous_val.matrix_elem i j

lemma cont_det : Continuous fun g : RealGL2 => g.val.det := Units.continuous_val.matrix_det

lemma continuous_realGL2_of_val {X : Type} [TopologicalSpace X] {f : X → RealGL2} (h : Continuous fun x => (f x).val) : Continuous f := by
  refine Units.continuous_iff.2 ⟨h, ?_⟩
  have : (fun x => ((f x)⁻¹ : RealGL2).val) = fun x => ((f x).val.det)⁻¹ • (f x).val.adjugate := by
    funext x
    rw [Matrix.coe_units_inv, Matrix.inv_def, Ring.inverse_eq_inv']
  show Continuous fun x => ((f x)⁻¹ : RealGL2).val
  rw [this]
  exact (h.matrix_det.inv₀ fun x => det_ne (f x)).smul h.matrix_adjugate

lemma continuous_realUnipotent : Continuous nx := continuous_realGL2_of_val (by
  refine continuous_matrix fun i j => ?_
  fin_cases i <;> fin_cases j <;> simp [nx] <;> fun_prop)

lemma cont_rot : Continuous rot := continuous_realGL2_of_val (by
  refine continuous_matrix fun i j => ?_
  fin_cases i <;> fin_cases j <;> simp [rot] <;> fun_prop)

lemma continuous_expDiagonal {X : Type} [TopologicalSpace X] {u v : X → ℝ} (hu : Continuous u) (hv : Continuous v) :
    Continuous fun x => dg (u x) (v x) := continuous_realGL2_of_val (by
  refine continuous_matrix fun i j => ?_
  fin_cases i <;> fin_cases j <;> simp [dg] <;> fun_prop)

lemma val_realUnipotent (x : ℝ) : (nx x).val = !![1, x; 0, 1] := rfl
lemma val_expDiagonal (s r : ℝ) : (dg s r).val = !![Real.exp (s / 2 + r), 0; 0, Real.exp (s / 2 - r)] := rfl
lemma rot_val (θ : ℝ) : (rot θ).val = !![Real.cos θ, Real.sin θ; -Real.sin θ, Real.cos θ] := rfl
lemma eta_val : eta.val = !![1, 0; 0, -1] := rfl

lemma isRealDiagonal_expDiagonal (s r : ℝ) : IsRealDiagonal (dg s r) := by simp [IsRealDiagonal, val_expDiagonal]
lemma isRealDiagonal_eta : IsRealDiagonal eta := by simp [IsRealDiagonal, eta_val]
lemma isRealDiagonal_one : IsRealDiagonal 1 := by simp [IsRealDiagonal]
lemma rot_pi_val : (rot Real.pi).val = !![-1, 0; 0, -1] := by simp [rot_val]
lemma isRealDiagonal_rot_pi : IsRealDiagonal (rot Real.pi) := by simp [IsRealDiagonal, rot_pi_val]

def N2 (g : RealGL2) : ℝ := g.val 1 0 ^ 2 + g.val 1 1 ^ 2

lemma N2_pos (g : RealGL2) : 0 < N2 g := by
  by_contra h
  have h0 : g.val 1 0 = 0 := by
    have : g.val 1 0 ^ 2 ≤ 0 := by unfold N2 at h; nlinarith [sq_nonneg (g.val 1 1)]
    exact pow_eq_zero_iff (two_ne_zero) |>.1 (le_antisymm this (sq_nonneg _))
  have h1 : g.val 1 1 = 0 := by
    have : g.val 1 1 ^ 2 ≤ 0 := by unfold N2 at h; nlinarith [sq_nonneg (g.val 1 0)]
    exact pow_eq_zero_iff (two_ne_zero) |>.1 (le_antisymm this (sq_nonneg _))
  exact det_ne g (by rw [realGL2_det_eq₂, h0, h1]; ring)

lemma cont_N2 : Continuous N2 := by
  unfold N2
  exact ((cont_ent 1 0).pow 2).add ((cont_ent 1 1).pow 2)

def wb (t : ℝ) : ℝ := max 0 (1 - |t|)

lemma continuous_wb : Continuous wb := continuous_const.max (continuous_const.sub continuous_abs)
lemma zero_le_wb (t : ℝ) : 0 ≤ wb t := le_max_left _ _
lemma wb_zero_eq_one : wb 0 = 1 := by simp [wb]
lemma abs_lt_one_of_wb_ne_zero {t : ℝ} (h : wb t ≠ 0) : |t| < 1 := by
  by_contra h'
  exact h (by simp [wb]; linarith)

def RotationInvariantBump (g : RealGL2) : ℝ := wb (Real.log (N2 g)) * wb (Real.log (g.val.det ^ 2 / N2 g))

lemma continuous_Bp : Continuous RotationInvariantBump := by
  have h1 : Continuous fun g : RealGL2 => Real.log (N2 g) := cont_N2.log fun g => (N2_pos g).ne'
  have h2 : Continuous fun g : RealGL2 => Real.log (g.val.det ^ 2 / N2 g) :=
    ((cont_det.pow 2).div cont_N2 fun g => (N2_pos g).ne').log fun g =>
      div_ne_zero (pow_ne_zero _ (det_ne g)) (N2_pos g).ne'
  exact (continuous_wb.comp h1).mul (continuous_wb.comp h2)

lemma zero_le_Bp (g : RealGL2) : 0 ≤ RotationInvariantBump g := mul_nonneg (zero_le_wb _) (zero_le_wb _)

lemma Bp_eq_of_N2_eq_of_det_sq_eq {g g' : RealGL2} (h : N2 g = N2 g') (h' : g.val.det ^ 2 = g'.val.det ^ 2) : RotationInvariantBump g = RotationInvariantBump g' := by
  simp only [RotationInvariantBump, h, h']

lemma N2_left {d : RealGL2} (hd : IsRealDiagonal d) (g : RealGL2) : N2 (d * g) = d.val 1 1 ^ 2 * N2 g := by
  simp only [N2, Units.val_mul]
  rw [val_eq_of_isRealDiagonal hd]
  simp [Matrix.mul_apply, Fin.sum_univ_two]
  ring

lemma det_mul' (d g : RealGL2) : (d * g).val.det = d.val.det * g.val.det := by
  simp [Units.val_mul, Matrix.det_mul]

lemma N2_rot (g : RealGL2) (θ : ℝ) : N2 (g * rot θ) = N2 g := by
  simp only [N2, Units.val_mul, rot_val]
  simp [Matrix.mul_apply, Fin.sum_univ_two]
  linear_combination (g.val 1 0 ^ 2 + g.val 1 1 ^ 2) * Real.sin_sq_add_cos_sq θ

lemma det_rot (θ : ℝ) : (rot θ).val.det = 1 := by
  rw [rot_val, det_fin_two_of]
  linear_combination Real.sin_sq_add_cos_sq θ

lemma Bp_mul_rot (g : RealGL2) (θ : ℝ) : RotationInvariantBump (g * rot θ) = RotationInvariantBump g :=
  Bp_eq_of_N2_eq_of_det_sq_eq (N2_rot g θ) (by rw [det_mul', det_rot, mul_one])

lemma Bp_signDiagonal_mul {d : RealGL2} (h1 : d.val 1 1 ^ 2 = 1) (h2 : d.val.det ^ 2 = 1) (hd : IsRealDiagonal d) (g : RealGL2) : RotationInvariantBump (d * g) = RotationInvariantBump g :=
  Bp_eq_of_N2_eq_of_det_sq_eq (by rw [N2_left hd, h1, one_mul]) (by rw [det_mul', mul_pow, h2, one_mul])

lemma Bp_eta_mul (g : RealGL2) : RotationInvariantBump (eta * g) = RotationInvariantBump g :=
  Bp_signDiagonal_mul (by simp [eta_val]) (by simp [eta_val, det_fin_two_of]) isRealDiagonal_eta g

lemma Bp_rot_pi_mul (g : RealGL2) : RotationInvariantBump (rot Real.pi * g) = RotationInvariantBump g :=
  Bp_signDiagonal_mul (by simp [rot_pi_val]) (by rw [det_rot]; norm_num) isRealDiagonal_rot_pi g

lemma dn_val (s r x : ℝ) : (dg s r * nx x).val =
    !![Real.exp (s / 2 + r), Real.exp (s / 2 + r) * x; 0, Real.exp (s / 2 - r)] := by
  simp only [Units.val_mul, val_expDiagonal, val_realUnipotent]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]

lemma Bp_dg_mul_nx (s r x : ℝ) : RotationInvariantBump (dg s r * nx x) = wb (s - 2 * r) * wb (s + 2 * r) := by
  have e1 : N2 (dg s r * nx x) = Real.exp (s - 2 * r) := by
    simp only [N2, dn_val]
    simp only [of_apply, cons_val', cons_val_zero, cons_val_one, cons_val_fin_one]
    rw [← Real.exp_nat_mul]
    simp
    ring_nf
  have e2 : (dg s r * nx x).val.det = Real.exp s := by
    rw [dn_val, det_fin_two_of, ← Real.exp_add, mul_zero, sub_zero]
    congr 1
    ring
  simp only [RotationInvariantBump, e1, e2]
  rw [← Real.exp_nat_mul, ← Real.exp_sub, Real.log_exp, Real.log_exp]
  congr 2
  push_cast
  ring

def mk (z : Bool × Bool × ℝ × ℝ × ℝ × ℝ) : RealGL2 :=
  (if z.1 then eta else 1) * (if z.2.1 then rot Real.pi else 1) * dg z.2.2.1 z.2.2.2.1 * nx z.2.2.2.2.1 * rot z.2.2.2.2.2

lemma cont_mk : Continuous mk := by
  have a1 : Continuous fun z : Bool × Bool × ℝ × ℝ × ℝ × ℝ => if z.1 then eta else (1 : RealGL2) :=
    (continuous_of_discreteTopology (f := fun e : Bool => if e then eta else (1 : RealGL2))).comp continuous_fst
  have a2 : Continuous fun z : Bool × Bool × ℝ × ℝ × ℝ × ℝ => if z.2.1 then rot Real.pi else (1 : RealGL2) :=
    (continuous_of_discreteTopology (f := fun e : Bool => if e then rot Real.pi else (1 : RealGL2))).comp
      (continuous_fst.comp continuous_snd)
  have a3 : Continuous fun z : Bool × Bool × ℝ × ℝ × ℝ × ℝ => dg z.2.2.1 z.2.2.2.1 :=
    continuous_expDiagonal (by fun_prop) (by fun_prop)
  have a4 : Continuous fun z : Bool × Bool × ℝ × ℝ × ℝ × ℝ => nx z.2.2.2.2.1 := continuous_realUnipotent.comp (by fun_prop)
  have a5 : Continuous fun z : Bool × Bool × ℝ × ℝ × ℝ × ℝ => rot z.2.2.2.2.2 := cont_rot.comp (by fun_prop)
  exact (((a1.mul a2).mul a3).mul a4).mul a5

def BoundedParameterSet (R X : ℝ) : Set RealGL2 := mk '' (Set.univ ×ˢ Set.univ ×ˢ Set.Icc (-R) R ×ˢ Set.Icc (-R) R ×ˢ Set.Icc (-X) X ×ˢ
  Set.Icc 0 (2 * Real.pi))

lemma cpt_Cs (R X : ℝ) : IsCompact (BoundedParameterSet R X) :=
  (isCompact_univ.prod (isCompact_univ.prod (isCompact_Icc.prod (isCompact_Icc.prod (isCompact_Icc.prod
    isCompact_Icc))))).image cont_mk

lemma rot_mod (θ : ℝ) : ∃ θ' ∈ Set.Icc 0 (2 * Real.pi), rot θ = rot θ' := by
  have hp : 0 < 2 * Real.pi := Real.two_pi_pos
  refine ⟨toIcoMod hp 0 θ, ?_, ?_⟩
  · have := toIcoMod_mem_Ico hp 0 θ
    simp only [zero_add] at this
    exact ⟨this.1, this.2.le⟩
  · have e : θ = toIcoMod hp 0 θ + toIcoDiv hp 0 θ • (2 * Real.pi) := (toIcoMod_add_toIcoDiv_zsmul hp 0 θ).symm
    apply Units.ext
    simp only [rot_val]
    have c := Real.cos_add_int_mul_two_pi (toIcoMod hp 0 θ) (toIcoDiv hp 0 θ)
    have s := Real.sin_add_int_mul_two_pi (toIcoMod hp 0 θ) (toIcoDiv hp 0 θ)
    have e' : θ = toIcoMod hp 0 θ + (toIcoDiv hp 0 θ : ℝ) * (2 * Real.pi) := by
      rw [zsmul_eq_mul] at e
      exact e
    conv_lhs => rw [e', c, s]

lemma mem_Cs {R X s r x : ℝ} (e e' : Bool) (θ : ℝ) (hs : |s| ≤ R) (hr : |r| ≤ R) (hx : |x| ≤ X) :
    (if e then eta else 1) * (if e' then rot Real.pi else 1) * dg s r * nx x * rot θ ∈ BoundedParameterSet R X := by
  obtain ⟨θ', h, h'⟩ := rot_mod θ
  refine ⟨(e, e', s, r, x, θ'), ?_, by simp [mk, h']⟩
  simp only [Set.mem_prod, Set.mem_univ, true_and, Set.mem_Icc]
  exact ⟨abs_le.1 hs, abs_le.1 hr, abs_le.1 hx, h⟩

lemma isRealDiagonal_eq_sign_mul_expDiagonal {d : RealGL2} (hd : IsRealDiagonal d) : ∃ (e e' : Bool) (s r : ℝ),
    d = (if e then eta else 1) * (if e' then rot Real.pi else 1) * dg s r := by
  have h0 : d.val 0 0 ≠ 0 := fun h => det_ne d (by rw [realGL2_det_eq₂, h, hd.1]; ring)
  have h1 : d.val 1 1 ≠ 0 := fun h => det_ne d (by rw [realGL2_det_eq₂, h, hd.1]; ring)
  set p := d.val 0 0 with hp
  set q := d.val 1 1 with hq
  have hdv := val_eq_of_isRealDiagonal hd
  rw [← hp, ← hq] at hdv
  have ep : Real.exp ((Real.log |p| + Real.log |q|) / 2 + (Real.log |p| - Real.log |q|) / 2) = |p| := by
    rw [show (Real.log |p| + Real.log |q|) / 2 + (Real.log |p| - Real.log |q|) / 2 = Real.log |p| by ring,
      Real.exp_log (abs_pos.2 h0)]
  have eq : Real.exp ((Real.log |p| + Real.log |q|) / 2 - (Real.log |p| - Real.log |q|) / 2) = |q| := by
    rw [show (Real.log |p| + Real.log |q|) / 2 - (Real.log |p| - Real.log |q|) / 2 = Real.log |q| by ring,
      Real.exp_log (abs_pos.2 h1)]
  have key : ∀ (E : RealGL2) (σ τ : ℝ), E.val = !![σ, 0; 0, τ] → σ * |p| = p → τ * |q| = q →
      d = E * dg (Real.log |p| + Real.log |q|) ((Real.log |p| - Real.log |q|) / 2) := by
    intro E σ τ hE h1 h2
    apply Units.ext
    simp only [Units.val_mul, val_expDiagonal, hE, hdv, ep, eq]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two, h1, h2]
  rcases lt_or_gt_of_ne h0 with a | a <;> rcases lt_or_gt_of_ne h1 with b | b
  · exact ⟨false, true, _, _, key _ (-1) (-1) (by simp [rot_pi_val]) (by rw [abs_of_neg a]; ring)
      (by rw [abs_of_neg b]; ring)⟩
  · exact ⟨true, true, _, _, key _ (-1) 1 (by
      simp only [if_true, Units.val_mul, rot_pi_val, eta_val]
      ext i j
      fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two])
      (by rw [abs_of_neg a]; ring) (by rw [abs_of_pos b]; ring)⟩
  · exact ⟨true, false, _, _, key _ 1 (-1) (by simp [eta_val]) (by rw [abs_of_pos a]; ring)
      (by rw [abs_of_neg b]; ring)⟩
  · exact ⟨false, false, _, _, key _ 1 1 (by
      simp only [Bool.false_eq_true, if_false, mul_one, Units.val_one]
      ext i j
      fin_cases i <;> fin_cases j <;> simp) (by rw [abs_of_pos a]; ring) (by rw [abs_of_pos b]; ring)⟩

lemma realUnipotent_mul_expDiagonal_eq (x s r : ℝ) : nx x * dg s r = dg s r * nx (Real.exp (-2 * r) * x) := by
  apply Units.ext
  rw [dn_val]
  simp only [Units.val_mul, val_expDiagonal, val_realUnipotent]
  have e : Real.exp (s / 2 + r) * (Real.exp (-2 * r) * x) = x * Real.exp (s / 2 - r) := by
    rw [← mul_assoc, ← Real.exp_add, mul_comm]
    congr 2
    ring
  rw [e]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]

end QuaternionJacquetLanglands.HyperbolicOrbitalCoordinates
end
end
section
open scoped ComplexConjugate Classical
open MeasureTheory Filter Matrix Complex
noncomputable section
namespace QuaternionJacquetLanglands.HyperbolicOrbitalCoordinates

lemma F_left {D d : RealGL2} (hD : IsRealDiagonal D) (hd : IsRealDiagonal d) (y : RealGL2) : (d * y)⁻¹ * D * (d * y) = y⁻¹ * D * y := by
  have e : D * d = d * D := isRealDiagonal_comm hD hd
  calc (d * y)⁻¹ * D * (d * y) = y⁻¹ * d⁻¹ * (D * d) * y := by group
    _ = y⁻¹ * D * y := by rw [e]; group

lemma F_rot (D y : RealGL2) (θ : ℝ) : (y * rot θ)⁻¹ * D * (y * rot θ) = (rot θ)⁻¹ * (y⁻¹ * D * y) * rot θ := by
  group

lemma inv_realUnipotent (x : ℝ) : (nx x)⁻¹ = nx (-x) := by
  apply inv_eq_of_mul_eq_one_right
  apply Units.ext
  simp only [Units.val_mul, val_realUnipotent, Units.val_one]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]

lemma rot_inv (θ : ℝ) : (rot θ)⁻¹ = rot (-θ) := by
  apply inv_eq_of_mul_eq_one_right
  apply Units.ext
  simp only [Units.val_mul, rot_val, Units.val_one, Real.cos_neg, Real.sin_neg]
  have q := Real.sin_sq_add_cos_sq θ
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
  · linear_combination q
  · ring
  · ring
  · linear_combination q

def Q (D : RealGL2) (x : ℝ) : RealGL2 := (nx x)⁻¹ * D * nx x

lemma Q_eq {a b : ℝ} (hab : a * b ≠ 0) (x : ℝ) : Q (dU a b hab) x = dU a b hab * nx ((1 - b / a) * x) := by
  have ha : a ≠ 0 := left_ne_zero_of_mul hab
  apply Units.ext
  rw [Q, inv_realUnipotent]
  simp only [Units.val_mul, realDiagonalUnit_val, val_realUnipotent]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
  field_simp
  ring

lemma Q_ent {a b : ℝ} (hab : a * b ≠ 0) (x : ℝ) : (Q (dU a b hab) x).val 0 1 = (a - b) * x := by
  have ha : a ≠ 0 := left_ne_zero_of_mul hab
  rw [Q_eq]
  simp only [Units.val_mul, realDiagonalUnit_val, val_realUnipotent]
  simp [Matrix.mul_apply, Fin.sum_univ_two]
  field_simp

lemma cont_Q (D : RealGL2) : Continuous (Q D) :=
  ((continuous_realUnipotent.inv).mul continuous_const).mul continuous_realUnipotent

lemma cc_line {ψ : RealGL2 → ℂ} (hψ : IsContinuousCompactSupport₈ ψ) {ℓ : ℝ → RealGL2} (hc : Continuous ℓ) {k : ℝ} (hk : k ≠ 0)
    (hℓ : ∀ x, (ℓ x).val 0 1 = k * x) : IsContinuousCompactSupport₈ (ψ ∘ ℓ) := by
  refine ⟨hψ.1.comp hc, ?_⟩
  obtain ⟨C, hC⟩ := hψ.2.isCompact.exists_bound_of_continuousOn (cont_ent 0 1).continuousOn
  refine HasCompactSupport.intro (isCompact_Icc (a := -(C / |k|)) (b := C / |k|)) fun x hx => ?_
  by_contra h
  apply hx
  have h1 := hC (ℓ x) (subset_tsupport _ h)
  rw [hℓ, Real.norm_eq_abs, abs_mul] at h1
  have h2 : |x| ≤ C / |k| := by
    rw [le_div_iff₀ (abs_pos.2 hk)]
    linarith
  exact abs_le.1 h2

section
variable {φ : RealGL2 → ℂ} {a b : ℝ} {hab : a * b ≠ 0}

def OrbitalIntegrand (φ : RealGL2 → ℂ) (D : RealGL2) (y : RealGL2) : ℂ := (RotationInvariantBump y : ℂ) * φ (y⁻¹ * D * y)

lemma cont_Ps (hφ : Continuous φ) (D : RealGL2) : Continuous (OrbitalIntegrand φ D) := by
  have : Continuous fun y : RealGL2 => y⁻¹ * D * y := (continuous_inv.mul continuous_const).mul continuous_id
  exact (Complex.continuous_ofReal.comp continuous_Bp).mul (hφ.comp this)

lemma Ps_dec {D d : RealGL2} (hD : IsRealDiagonal D) (hd : IsRealDiagonal d) (hB : ∀ y, RotationInvariantBump (d * y) = RotationInvariantBump y)
    (y : RealGL2) : OrbitalIntegrand φ D (d * y) = OrbitalIntegrand φ D y := by
  simp only [OrbitalIntegrand, hB, F_left hD hd]

lemma Ps_rot (hr : ∀ θ g, φ (rot (-θ) * g * rot θ) = φ g) (D y : RealGL2) (θ : ℝ) : OrbitalIntegrand φ D (y * rot θ) = OrbitalIntegrand φ D y := by
  simp only [OrbitalIntegrand, Bp_mul_rot, F_rot, rot_inv, hr]

lemma Ps_dn {D : RealGL2} (hD : IsRealDiagonal D) (s r x : ℝ) : OrbitalIntegrand φ D (dg s r * nx x) = ((wb (s - 2 * r) * wb (s + 2 * r) : ℝ) : ℂ) * φ (Q D x) := by
  simp only [OrbitalIntegrand, Bp_dg_mul_nx, F_left hD (isRealDiagonal_expDiagonal s r), Q]

end

end QuaternionJacquetLanglands.HyperbolicOrbitalCoordinates
end
end
section
open scoped ComplexConjugate Classical
open MeasureTheory Filter Matrix Complex
noncomputable section
namespace QuaternionJacquetLanglands.HyperbolicOrbitalCoordinates

def sg (e e' : Bool) : RealGL2 := (if e then eta else 1) * (if e' then rot Real.pi else 1)

lemma isRealDiagonal_sign (e e' : Bool) : IsRealDiagonal (sg e e') := by
  unfold sg
  cases e <;> cases e' <;> simp [isRealDiagonal_one, isRealDiagonal_eta, isRealDiagonal_rot_pi, isRealDiagonal_mul]

lemma Bp_sg_mul (e e' : Bool) (g : RealGL2) : RotationInvariantBump (sg e e' * g) = RotationInvariantBump g := by
  unfold sg
  cases e <;> cases e' <;> simp [Bp_eta_mul, Bp_rot_pi_mul, mul_assoc]

lemma realUnipotent_zero_eq_one : nx 0 = 1 := by
  apply Units.ext
  simp only [val_realUnipotent, Units.val_one]
  ext i j
  fin_cases i <;> fin_cases j <;> simp

lemma rot_zero' : rot 0 = 1 := by
  apply Units.ext
  simp only [rot_val, Units.val_one]
  ext i j
  fin_cases i <;> fin_cases j <;> simp

lemma small {s r : ℝ} (h : wb (s - 2 * r) * wb (s + 2 * r) ≠ 0) : |s| ≤ 1 ∧ |r| ≤ 1 := by
  have h1 := abs_lt.1 (abs_lt_one_of_wb_ne_zero (left_ne_zero_of_mul h))
  have h2 := abs_lt.1 (abs_lt_one_of_wb_ne_zero (right_ne_zero_of_mul h))
  exact ⟨abs_le.2 ⟨by linarith, by linarith⟩, abs_le.2 ⟨by linarith, by linarith⟩⟩

lemma mem_Cs_of_D {d : RealGL2} (hd : IsRealDiagonal d) (h : RotationInvariantBump d ≠ 0) : d ∈ BoundedParameterSet 1 0 := by
  obtain ⟨e, e', s, r, rfl⟩ := isRealDiagonal_eq_sign_mul_expDiagonal hd
  have e1 : RotationInvariantBump ((if e then eta else 1) * (if e' then rot Real.pi else 1) * dg s r) = wb (s - 2 * r) * wb (s + 2 * r) := by
    have := Bp_sg_mul e e' (dg s r * nx 0)
    rw [realUnipotent_zero_eq_one, mul_one] at this
    rw [show (if e then eta else 1) * (if e' then rot Real.pi else 1) = sg e e' from rfl, this, ← mul_one (dg s r),
      ← realUnipotent_zero_eq_one, Bp_dg_mul_nx]
  rw [e1] at h
  obtain ⟨hs, hr⟩ := small h
  have := mem_Cs (x := 0) (X := 0) e e' 0 hs hr (by simp)
  simpa [realUnipotent_zero_eq_one, rot_zero'] using this

lemma cc_Ps {φ : RealGL2 → ℂ} (hφ : IsContinuousCompactSupport₈ φ) (hr : ∀ θ g, φ (rot (-θ) * g * rot θ) = φ g) {a b : ℝ} (hab : a * b ≠ 0) (hne : a ≠ b)
    (hdec : ∀ g : RealGL2, ∃ (e : Bool) (x s r θ : ℝ), g = (if e then eta else 1) * nx x * dg s r * rot θ) :
    HasCompactSupport (OrbitalIntegrand φ (dU a b hab)) := by
  obtain ⟨C, hC⟩ := hφ.2.isCompact.exists_bound_of_continuousOn (cont_ent 0 1).continuousOn
  have hk : 0 < |a - b| := abs_pos.2 (sub_ne_zero.2 hne)
  refine HasCompactSupport.intro (cpt_Cs 1 (C / |a - b|)) fun y hy => ?_
  by_contra hne0
  apply hy
  obtain ⟨e, x, s, r, θ, rfl⟩ := hdec y
  set x' := Real.exp (-2 * r) * x with hx'
  have ey : (if e then eta else 1) * nx x * dg s r * rot θ = sg e false * (dg s r * nx x') * rot θ := by
    rw [mul_assoc ((if e then eta else 1) : RealGL2), realUnipotent_mul_expDiagonal_eq, ← hx']
    simp [sg]
  rw [ey] at hne0 ⊢
  have hB : ∀ y, RotationInvariantBump (sg e false * y) = RotationInvariantBump y := Bp_sg_mul e false
  rw [Ps_rot hr, Ps_dec (isRealDiagonal_realDiagonalUnit a b hab) (isRealDiagonal_sign e false) hB, Ps_dn (isRealDiagonal_realDiagonalUnit a b hab)] at hne0
  obtain ⟨hs, hr'⟩ := small (fun h0 => hne0 (by rw [h0]; simp))
  have hQ : φ (Q (dU a b hab) x') ≠ 0 := right_ne_zero_of_mul hne0
  have h1 := hC _ (subset_tsupport _ hQ)
  rw [Q_ent, Real.norm_eq_abs, abs_mul] at h1
  have hx : |x'| ≤ C / |a - b| := by
    rw [le_div_iff₀ hk]
    linarith
  have := mem_Cs e false θ hs hr' hx
  simpa [sg, mul_assoc] using this

lemma apply_rot_pi_mul_of_even_weight {k : ℤ} {f : RealGL2 → ℂ} (hf : HasWeightType₂ k k f) (hk : Even k) (g : RealGL2) : f (rot Real.pi * g) = f g := by
  obtain ⟨m, rfl⟩ := hk
  have := hf.wt Real.pi 0 g
  rw [rot_zero', mul_one] at this
  rw [this]
  have e : cexp (-((((m + m : ℤ) : ℂ) * (Real.pi : ℂ) + ((m + m : ℤ) : ℂ) * ((0 : ℝ) : ℂ)) * I)) = 1 := by
    rw [Complex.exp_eq_one_iff]
    refine ⟨-m, ?_⟩
    push_cast
    ring
  rw [e, one_mul]

lemma det_Q {a b : ℝ} (hab : a * b ≠ 0) (x : ℝ) : (Q (dU a b hab) x).val.det = (dU a b hab).val.det := by
  rw [Q_eq, det_mul', val_realUnipotent, det_fin_two_of]
  simp

lemma J_zero {k₁ k₀ : ℤ} {f₁ f₀ : RealGL2 → ℂ} (h₁ : HasWeightType₂ k₁ k₁ f₁) (h₀ : HasWeightType₂ k₀ k₀ f₀) (e₁ : Even k₁) (e₀ : Even k₀)
    (hA : ∀ s r, AbelTransform₂ f₁ s r = AbelTransform₂ f₀ s r) {a b : ℝ} (hab : a * b ≠ 0) (hne : a ≠ b) :
    ∫ x : ℝ, (f₁ - f₀) (Q (dU a b hab) x) = 0 := by
  have ha : a ≠ 0 := left_ne_zero_of_mul hab
  have hc : 1 - b / a ≠ 0 := by
    intro h
    apply hne
    field_simp at h
    linarith
  obtain ⟨e, e', s, r, hD⟩ := isRealDiagonal_eq_sign_mul_expDiagonal (isRealDiagonal_realDiagonalUnit a b hab)
  cases e with
  | true =>
    have hdet : (dU a b hab).val.det < 0 := by
      have hpos : 0 < (dg s r).val.det := by
        rw [val_expDiagonal, det_fin_two_of]
        simp only [mul_zero, sub_zero]
        positivity
      have he : eta.val.det = -1 := by
        rw [eta_val, det_fin_two_of]
        simp
      rw [hD, det_mul', det_mul']
      cases e' <;> simp [he, det_rot, hpos]
    have : ∀ x, (f₁ - f₀) (Q (dU a b hab) x) = 0 := fun x => by
      have hx : (Q (dU a b hab) x).val.det < 0 := by rw [det_Q]; exact hdet
      simp [h₁.neg _ hx, h₀.neg _ hx]
    simp [this]
  | false =>
    have hS : ∀ {k : ℤ} {f : RealGL2 → ℂ}, HasWeightType₂ k k f → Even k → ∀ y, f (Q (dU a b hab) ((1 - b / a)⁻¹ * y)) = f (dg s r * nx y) := by
      intro k f hf hk y
      rw [Q_eq, mul_inv_cancel_left₀ hc, hD]
      cases e'
      · simp
      · simp [mul_assoc, apply_rot_pi_mul_of_even_weight hf hk]
    have hl : Continuous fun y => dg s r * nx y := continuous_const.mul continuous_realUnipotent
    have hent : ∀ y, (dg s r * nx y).val 0 1 = Real.exp (s / 2 + r) * y := fun y => by rw [dn_val]; simp
    have i₁ : Integrable fun y => f₁ (dg s r * nx y) :=
      let h := cc_line h₁.cc hl (Real.exp_pos _).ne' hent
      h.1.integrable_of_hasCompactSupport h.2
    have i₀ : Integrable fun y => f₀ (dg s r * nx y) :=
      let h := cc_line h₀.cc hl (Real.exp_pos _).ne' hent
      h.1.integrable_of_hasCompactSupport h.2
    have e1 : ∫ y : ℝ, f₁ (dg s r * nx y) = ∫ y : ℝ, f₀ (dg s r * nx y) := by
      have := hA s r
      simp only [AbelTransform₂] at this
      exact mul_left_cancel₀ (by exact_mod_cast (Real.exp_pos r).ne') this
    set g : ℝ → ℂ := fun y => (f₁ - f₀) (Q (dU a b hab) ((1 - b / a)⁻¹ * y)) with hg
    have e2 : ∫ y, g y = 0 := by
      have : g = fun y => f₁ (dg s r * nx y) - f₀ (dg s r * nx y) := by
        funext y
        simp only [hg, Pi.sub_apply, hS h₁ e₁, hS h₀ e₀]
      rw [this, integral_sub i₁ i₀, e1, sub_self]
    have e3 := Measure.integral_comp_mul_left g (1 - b / a)
    have e4 : (fun x => g ((1 - b / a) * x)) = fun x => (f₁ - f₀) (Q (dU a b hab) x) := by
      funext x
      simp only [hg, inv_mul_cancel_left₀ hc]
    rw [e4, e2, smul_zero] at e3
    exact e3

end QuaternionJacquetLanglands.HyperbolicOrbitalCoordinates
end
end
section
open MeasureTheory Set ENNReal Matrix
open LocalHarmonicAnalysis.Lr.A
open scoped NNReal
noncomputable section
namespace QuaternionJacquetLanglands.A2
abbrev V : Type := Fin 2 → Fin 2 → ℝ
scoped instance bGR : BorelSpace RealGL2 := ⟨rfl⟩
def MatrixComplexPairEquiv : V ≃ₗ[ℝ] ℂ × ℂ where
  toFun x := (⟨(x 0 0 + x 1 1) / 2, (x 0 1 - x 1 0) / 2⟩, ⟨(x 0 0 - x 1 1) / 2, (x 0 1 + x 1 0) / 2⟩)
  invFun z := !![z.1.re + z.2.re, z.1.im + z.2.im; z.2.im - z.1.im, z.1.re - z.2.re]
  map_add' x y := by
    refine Prod.ext (Complex.ext ?_ ?_) (Complex.ext ?_ ?_) <;> simp <;> ring
  map_smul' c x := by
    refine Prod.ext (Complex.ext ?_ ?_) (Complex.ext ?_ ?_) <;> simp <;> ring
  left_inv x := by
    funext i j
    fin_cases i <;> fin_cases j <;> simp <;> ring
  right_inv z := by
    refine Prod.ext (Complex.ext ?_ ?_) (Complex.ext ?_ ?_) <;> simp <;> ring
theorem vol_haar : (volume : Measure V).IsAddHaarMeasure := by
  rw [volume_pi]
  have : ∀ i : Fin 2, (volume : Measure (Fin 2 → ℝ)).IsAddHaarMeasure := fun _ => by
    rw [volume_pi]
    infer_instance
  infer_instance
theorem map_Lq : ∃ c : ℝ≥0, c ≠ 0 ∧ (volume : Measure V).map MatrixComplexPairEquiv = c • (volume : Measure (ℂ × ℂ)) := by
  have := vol_haar
  have h2 : (volume : Measure (ℂ × ℂ)).IsAddHaarMeasure := by
    rw [Measure.volume_eq_prod]
    infer_instance
  have h : ((volume : Measure V).map MatrixComplexPairEquiv.toContinuousLinearEquiv).IsAddHaarMeasure :=
    MatrixComplexPairEquiv.toContinuousLinearEquiv.isAddHaarMeasure_map volume
  exact ⟨_, (Measure.addHaarScalarFactor_pos_of_isAddHaarMeasure _ _).ne',
    Measure.isAddLeftInvariant_eq_smul ((volume : Measure V).map MatrixComplexPairEquiv.toContinuousLinearEquiv) volume⟩
theorem Lq_apply (x : V) : MatrixComplexPairEquiv x =
    (⟨(x 0 0 + x 1 1) / 2, (x 0 1 - x 1 0) / 2⟩, ⟨(x 0 0 - x 1 1) / 2, (x 0 1 + x 1 0) / 2⟩) := rfl
theorem Lq_det (x : V) : ‖(MatrixComplexPairEquiv x).1‖ ^ 2 - ‖(MatrixComplexPairEquiv x).2‖ ^ 2 = x 0 0 * x 1 1 - x 0 1 * x 1 0 := by
  simp only [Lq_apply, Complex.sq_norm, Complex.normSq_apply]
  ring
theorem matrixComplexPairEquiv_snd (g : RealGL2) : (MatrixComplexPairEquiv (eG g)).2 = qq g := by
  rw [Lq_apply]
  refine Complex.ext ?_ ?_ <;> simp [qq, eG]
def bv (φ : ℝ × ℝ → ℝ≥0∞) (x : V) : ℝ≥0∞ := bb φ (‖(MatrixComplexPairEquiv x).1‖ ^ 2) (‖(MatrixComplexPairEquiv x).2‖ ^ 2)
theorem det_cont : Continuous fun g : RealGL2 => g.val.det := by fun_prop
theorem continuous_antilinear_coeff_polar : Continuous qq := by
  unfold qq
  fun_prop
theorem measurable_ls_uu : Measurable fun g : RealGL2 => (ls g, uu g) := by
  refine Measurable.prodMk (Real.measurable_log.comp det_cont.measurable) ?_
  exact ((continuous_antilinear_coeff_polar.norm.pow 2).measurable).div det_cont.measurable
theorem w_eq (g : RealGL2) : (((mG g)⁻¹ : ℝ≥0) : ℝ≥0∞) = ENNReal.ofReal (g.val.det ^ 2)⁻¹ := by
  rw [ENNReal.ofReal]
  congr 1
  apply NNReal.coe_injective
  rw [Real.coe_toNNReal _ (by positivity)]
  simp [mG]
theorem gl_int {φ : ℝ × ℝ → ℝ≥0∞} (hφ : Measurable φ) :
    ∫⁻ g : RealGL2, (if 0 < g.val.det then φ (ls g, uu g) else 0) ∂(νG (volume : Measure V)) = ∫⁻ x : V, bv φ x := by
  have mφ : Measurable fun g : RealGL2 => if 0 < g.val.det then φ (ls g, uu g) else 0 :=
    Measurable.ite (measurableSet_lt measurable_const det_cont.measurable) (hφ.comp measurable_ls_uu) measurable_const
  have := vol_haar
  refine lintegral_hme volume isOpenEmbedding_eG (w := fun g => (mG g)⁻¹) (continuous_groupDensity.inv₀ (m_ne mG))
    (by rw [range_eG]; exact null_sub _ Function.injective_id) mφ fun g => ?_
  have e1 : ‖(MatrixComplexPairEquiv (eG g)).1‖ ^ 2 - ‖(MatrixComplexPairEquiv (eG g)).2‖ ^ 2 = g.val.det := by
    rw [Lq_det, Matrix.det_fin_two]; rfl
  have e2 : ‖(MatrixComplexPairEquiv (eG g)).2‖ ^ 2 < ‖(MatrixComplexPairEquiv (eG g)).1‖ ^ 2 ↔ 0 < g.val.det := by
    rw [← e1, sub_pos]
  unfold bv bb
  simp only [e1, e2]
  rw [matrixComplexPairEquiv_snd]
  by_cases h : 0 < g.val.det
  · simp only [if_pos h]
    rw [w_eq]
    rfl
  · simp [if_neg h]
theorem ab_int {φ : ℝ × ℝ → ℝ≥0∞} (hφ : Measurable φ) {c : ℝ≥0}
    (hc : (volume : Measure V).map MatrixComplexPairEquiv = c • (volume : Measure (ℂ × ℂ))) :
    ∫⁻ x : V, bv φ x = c * ∫⁻ z : ℂ × ℂ, bb φ (‖z.1‖ ^ 2) (‖z.2‖ ^ 2) := by
  have mb : Measurable fun z : ℂ × ℂ => bb φ (‖z.1‖ ^ 2) (‖z.2‖ ^ 2) :=
    (measurable_bb₂ hφ).comp (f := fun z : ℂ × ℂ => (‖z.1‖ ^ 2, ‖z.2‖ ^ 2)) (by fun_prop)
  have mL : Measurable MatrixComplexPairEquiv := MatrixComplexPairEquiv.toContinuousLinearEquiv.continuous.measurable
  have := lintegral_map (μ := (volume : Measure V)) mb mL
  rw [hc, lintegral_smul_measure] at this
  exact this.symm
theorem cc_int {φ : ℝ × ℝ → ℝ≥0∞} (hφ : Measurable φ) :
    ∫⁻ z : ℂ × ℂ, bb φ (‖z.1‖ ^ 2) (‖z.2‖ ^ 2) =
      ENNReal.ofReal Real.pi * (ENNReal.ofReal Real.pi * ∫⁻ Q in Ioi (0 : ℝ), ∫⁻ P in Ioi (0 : ℝ), bb φ P Q) := by
  have mb := measurable_bb₂ hφ
  have mb' : Measurable fun z : ℂ × ℂ => bb φ (‖z.1‖ ^ 2) (‖z.2‖ ^ 2) :=
    mb.comp (f := fun z : ℂ × ℂ => (‖z.1‖ ^ 2, ‖z.2‖ ^ 2)) (by fun_prop)
  have mG' : Measurable fun Q : ℝ => ∫⁻ P in Ioi (0 : ℝ), bb φ P Q := mb.lintegral_prod_left'
  rw [Measure.volume_eq_prod, lintegral_prod_symm _ mb'.aemeasurable]
  have s1 : ∀ q : ℂ, ∫⁻ p : ℂ, bb φ (‖p‖ ^ 2) (‖q‖ ^ 2) =
      ENNReal.ofReal Real.pi * ∫⁻ P in Ioi (0 : ℝ), bb φ P (‖q‖ ^ 2) := fun q =>
    polar_one (f := fun P => bb φ P (‖q‖ ^ 2)) (mb.comp (f := fun P : ℝ => (P, ‖q‖ ^ 2)) (by fun_prop))
  simp only [s1]
  have m2 : Measurable fun y : ℂ => ∫⁻ P in Ioi (0 : ℝ), bb φ P (‖y‖ ^ 2) := mG'.comp (f := fun y : ℂ => ‖y‖ ^ 2) (by fun_prop)
  rw [lintegral_const_mul _ m2, polar_one mG']
theorem gl_total : ∃ C : ℝ≥0∞, C ≠ 0 ∧ C ≠ ∞ ∧ ∀ φ : ℝ × ℝ → ℝ≥0∞, Measurable φ →
    ∫⁻ g : RealGL2, (if 0 < g.val.det then φ (ls g, uu g) else 0) ∂(νG (volume : Measure V)) =
      C * ∫⁻ s, ∫⁻ u in Ioi (0 : ℝ), φ (s, u) := by
  obtain ⟨c, c0, hc⟩ := map_Lq
  refine ⟨c * (ENNReal.ofReal Real.pi * ENNReal.ofReal Real.pi), ?_, ?_, fun φ hφ => ?_⟩
  · simp [c0, Real.pi_pos]
  · exact ENNReal.mul_ne_top ENNReal.coe_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top)
  · rw [gl_int hφ, ab_int hφ hc, cc_int hφ, lintegral_bb_eq hφ]
    simp only [mul_assoc]
end QuaternionJacquetLanglands.A2
end
end
section
open MeasureTheory Set ENNReal Matrix
open LocalHarmonicAnalysis.Lr.A
open scoped NNReal
noncomputable section
namespace QuaternionJacquetLanglands.A2
theorem realGL2_locallyCompactGroup : SimpleTraceFormula.LG RealGL2 := by
  have h1 : SecondCountableTopology RealGL2 := (isOpenEmbedding_eG (𝕜 := ℝ) (n := 2)).isEmbedding.secondCountableTopology
  have h2 : LocallyCompactSpace RealGL2 := (isOpenEmbedding_eG (𝕜 := ℝ) (n := 2)).locallyCompactSpace
  have h3 : T2Space RealGL2 := (isOpenEmbedding_eG (𝕜 := ℝ) (n := 2)).isEmbedding.t2Space
  have h4 : IsTopologicalGroup RealGL2 := inferInstance
  exact {}
theorem map_ν : ∃ C : ℝ≥0∞, C ≠ 0 ∧ C ≠ ∞ ∧
    (((νG (volume : Measure V) : Measure RealGL2).restrict {g : RealGL2 | 0 < g.val.det}).map fun g => (ls g, uu g)) =
      C • (volume : Measure ℝ).prod ((volume : Measure ℝ).restrict (Ioi 0)) := by
  obtain ⟨C, c0, c1, h⟩ := gl_total
  refine ⟨C, c0, c1, Measure.ext fun S hS => ?_⟩
  have mo : MeasurableSet {g : RealGL2 | 0 < g.val.det} := measurableSet_lt measurable_const det_cont.measurable
  have mS : Measurable (S.indicator (1 : ℝ × ℝ → ℝ≥0∞)) := measurable_one.indicator hS
  have := h _ mS
  rw [Measure.map_apply measurable_ls_uu hS, Measure.restrict_apply (measurable_ls_uu hS), Measure.smul_apply, smul_eq_mul,
    Measure.prod_apply hS]
  rw [← lintegral_indicator_one ((measurable_ls_uu hS).inter mo)]
  have e : ∀ s : ℝ, (volume.restrict (Ioi (0 : ℝ))) (Prod.mk s ⁻¹' S) = ∫⁻ u in Ioi (0 : ℝ), S.indicator 1 (s, u) := fun s => by
    rw [← lintegral_indicator_one (measurable_prodMk_left hS)]
    rfl
  simp only [e]
  rw [← this]
  refine lintegral_congr fun g => ?_
  by_cases hg : 0 < g.val.det <;> by_cases hs : (ls g, uu g) ∈ S <;> simp [indicator, hg, hs]
theorem polar : PolarIntegration := by
  intro μ hμ
  have hL := realGL2_locallyCompactGroup
  obtain ⟨C, c0, c1, hC⟩ := map_ν
  have hν : (νG (volume : Measure V) : Measure RealGL2).IsHaarMeasure := by
    have := vol_haar
    exact νG_haar _
  have e := Measure.isMulLeftInvariant_eq_smul μ (νG (volume : Measure V) : Measure RealGL2)
  set a := Measure.haarScalarFactor μ (νG (volume : Measure V) : Measure RealGL2)
  have a0 : a ≠ 0 := (Measure.haarScalarFactor_pos_of_isHaarMeasure _ _).ne'
  refine ⟨(a * C).toReal, ENNReal.toReal_pos (by simp [a0, c0]) (ENNReal.mul_ne_top ENNReal.coe_ne_top c1), fun F hF => ?_⟩
  have mo : MeasurableSet {g : RealGL2 | 0 < g.val.det} := measurableSet_lt measurable_const det_cont.measurable
  have hm : (μ.restrict {g : RealGL2 | 0 < g.val.det}).map (fun g => (ls g, uu g)) =
      (a * C) • (volume : Measure ℝ).prod ((volume : Measure ℝ).restrict (Ioi 0)) := by
    rw [e, Measure.restrict_smul, Measure.map_smul (hf := measurable_ls_uu.aemeasurable), hC]
    ext s _
    rw [Measure.smul_apply, Measure.smul_apply, Measure.smul_apply, ENNReal.smul_def, smul_eq_mul, smul_eq_mul, smul_eq_mul,
      mul_assoc]
  have i1 : ∫ g, (if 0 < g.val.det then F (ls g, uu g) else 0) ∂μ =
      ∫ g in {g : RealGL2 | 0 < g.val.det}, F (ls g, uu g) ∂μ := by
    rw [← integral_indicator mo]
    rfl
  have hint : Integrable F ((volume : Measure ℝ).prod ((volume : Measure ℝ).restrict (Ioi 0))) :=
    hF.1.integrable_of_hasCompactSupport hF.2
  rw [i1, ← integral_map (f := F) measurable_ls_uu.aemeasurable hF.1.aestronglyMeasurable, hm, integral_smul_measure,
    integral_prod _ hint]
  simp [Complex.real_smul]
end QuaternionJacquetLanglands.A2
end
end
section
open scoped ComplexConjugate Classical
open MeasureTheory Filter Matrix Complex
noncomputable section
namespace QuaternionJacquetLanglands.IwasawaHaarMeasure₂
theorem continuous_bp : Continuous bp := by
  refine Units.continuous_iff.2 ⟨?_, ?_⟩
  · have : (fun t => (bp t).val) = fun t : ℝ × ℝ × ℝ => !![Real.exp (t.1 / 2 + t.2.1),
        Real.exp (t.1 / 2 + t.2.1) * t.2.2; 0, Real.exp (t.1 / 2 - t.2.1)] := by
      funext ⟨s, r, x⟩; exact bp_val_eq_upperTriangular s r x
    show Continuous fun t => (bp t).val
    rw [this]
    refine continuous_matrix fun i j => ?_
    fin_cases i <;> fin_cases j <;> simp <;> fun_prop
  · have : (fun t => ((bp t)⁻¹ : RealGL2).val) = fun t : ℝ × ℝ × ℝ => !![Real.exp (-t.1 / 2 + -t.2.1),
        Real.exp (-t.1 / 2 + -t.2.1) * -(Real.exp (2 * t.2.1) * t.2.2); 0, Real.exp (-t.1 / 2 - -t.2.1)] := by
      funext ⟨s, r, x⟩
      rw [bp_inv_eq_bp_neg]; exact bp_val_eq_upperTriangular _ _ _
    show Continuous fun t => ((bp t)⁻¹ : RealGL2).val
    rw [this]
    refine continuous_matrix fun i j => ?_
    fin_cases i <;> fin_cases j <;> simp <;> fun_prop
theorem det_cont : Continuous fun g : RealGL2 => g.val.det := by fun_prop
theorem measurable_pc : Measurable pc := by
  have h : ∀ i j, Measurable fun g : RealGL2 => g.val i j := fun i j => Continuous.measurable (by fun_prop)
  have d : Measurable fun g : RealGL2 => g.val.det := det_cont.measurable
  have l := Real.measurable_log.comp d
  have q := Real.measurable_log.comp (((h 1 0).pow_const 2).add ((h 1 1).pow_const 2))
  exact l.prodMk (((l.div_const 2).sub (q.div_const 2)).prodMk
    ((((h 0 0).mul (h 1 0)).add ((h 0 1).mul (h 1 1))).div d))
theorem continuous_pc_restrict_Bp : Continuous fun b : PositiveBorelSubgroup => pc b.1 := by
  have d0 : ∀ b : PositiveBorelSubgroup, b.1.val.det ≠ 0 := fun b => b.1.det_ne_zero
  have q0 : ∀ b : PositiveBorelSubgroup, b.1.val 1 0 ^ 2 + b.1.val 1 1 ^ 2 ≠ 0 := fun b => by
    have := (mem_positiveBorel_iff.1 b.2).2.2
    positivity
  have dc : Continuous fun b : PositiveBorelSubgroup => b.1.val.det := det_cont.comp continuous_subtype_val
  have l := dc.log d0
  have q : Continuous fun b : PositiveBorelSubgroup => Real.log (b.1.val 1 0 ^ 2 + b.1.val 1 1 ^ 2) := Continuous.log (by fun_prop) q0
  refine l.prodMk (((l.div_const 2).sub (q.div_const 2)).prodMk (Continuous.div (by fun_prop) dc d0))
def eH : (ℝ × ℝ × ℝ) ≃ₜ PositiveBorelSubgroup where
  toFun t := ⟨bp t, t, rfl⟩
  invFun b := pc b.1
  left_inv := by rintro ⟨s, r, x⟩; exact pc_bp_eq_self s r x
  right_inv := by
    rintro ⟨_, ⟨s, r, x⟩, rfl⟩
    exact Subtype.ext (by simp only [pc_bp_eq_self])
  continuous_toFun := continuous_bp.subtype_mk _
  continuous_invFun := continuous_pc_restrict_Bp
def positiveBorelHaarMeasure : Measure PositiveBorelSubgroup := (volume : Measure (ℝ × ℝ × ℝ)).map eH
theorem measurable_eH : Measurable eH := eH.continuous.measurable
theorem shear_mp (s₀ r₀ x₀ : ℝ) : MeasurePreserving
    (fun t : ℝ × ℝ × ℝ => (s₀ + t.1, r₀ + t.2.1, Real.exp (-2 * t.2.1) * x₀ + t.2.2)) volume volume := by
  have a : MeasurePreserving (fun p : ℝ × ℝ => (r₀ + p.1, Real.exp (-2 * p.1) * x₀ + p.2))
      (volume.prod volume) (volume.prod volume) :=
    (measurePreserving_add_left volume r₀).skew_product (g := fun r x => Real.exp (-2 * r) * x₀ + x)
      (by fun_prop) (ae_of_all _ fun r => (measurePreserving_add_left volume _).map_eq)
  exact (measurePreserving_add_left volume s₀).prod a
instance instIsMulLeftInvariantAlp : positiveBorelHaarMeasure.IsMulLeftInvariant := ⟨fun g => by
  obtain ⟨⟨s₀, r₀, x₀⟩, rfl⟩ := eH.surjective g
  have e : (fun b : PositiveBorelSubgroup => eH (s₀, r₀, x₀) * b) ∘ eH =
      eH ∘ fun t : ℝ × ℝ × ℝ => (s₀ + t.1, r₀ + t.2.1, Real.exp (-2 * t.2.1) * x₀ + t.2.2) := by
    funext ⟨s, r, x⟩
    exact Subtype.ext (borelParam_mul _ _ _ _ _ _)
  rw [positiveBorelHaarMeasure, Measure.map_map (measurable_const_mul _) measurable_eH, e,
    ← Measure.map_map measurable_eH (shear_mp s₀ r₀ x₀).measurable, (shear_mp s₀ r₀ x₀).map_eq]⟩
instance instIsHaarMeasureAlp : positiveBorelHaarMeasure.IsHaarMeasure where
  lt_top_of_isCompact := fun {K} hK => by
    have : positiveBorelHaarMeasure K = volume (eH ⁻¹' K) := eH.toMeasurableEquiv.map_apply K
    rw [this]
    exact (eH.isCompact_preimage.2 hK).measure_lt_top
  open_pos := fun U hU h => by
    rw [positiveBorelHaarMeasure, Measure.map_apply measurable_eH hU.measurableSet]
    exact (hU.preimage eH.continuous).measure_ne_zero _ (h.preimage eH.surjective)
def Pos : Set RealGL2 := {g | 0 < g.val.det}
theorem Pos_open : IsOpen Pos := isOpen_lt continuous_const det_cont
theorem prod_set : {g : RealGL2 | ∃ a ∈ PositiveBorelSubgroup, ∃ b ∈ K1, g = a * b} = Pos := by
  ext g
  refine ⟨?_, iwasawa_decomposition_of_det_pos₂⟩
  rintro ⟨_, ⟨⟨s, r, x⟩, rfl⟩, _, ⟨θ, rfl⟩, rfl⟩
  show 0 < (bp (s, r, x) * rot θ).val.det
  rw [Units.val_mul, det_mul, rot_det, bp_val_eq_upperTriangular, det_fin_two_of]
  simp; positivity
instance : CompactSpace K1 := isCompact_iff_compactSpace.1 K1_compact
instance : LocallyCompactSpace PositiveBorelSubgroup := isClosed_Bp.isClosedEmbedding_subtypeVal.locallyCompactSpace
theorem haar_right (μ : Measure RealGL2) [μ.IsHaarMeasure] : μ.IsMulRightInvariant := by
  let ν : Measure (Fin 2 → Fin 2 → ℝ) := Measure.addHaar
  have e := Measure.isMulLeftInvariant_eq_smul μ (LocalHarmonicAnalysis.Lr.A.νG (𝕜 := ℝ) (n := 2) ν)
  rw [e]
  infer_instance
theorem map_haar_restrict_pos_eq_smul_volume (μ : Measure RealGL2) [μ.IsHaarMeasure] :
    ∃ c : ENNReal, c ≠ 0 ∧ c ≠ ⊤ ∧ (μ.restrict Pos).map pc = c • (volume : Measure (ℝ × ℝ × ℝ)) := by
  have := haar_right μ
  let κ : Measure K1 := Measure.haarMeasure ⊤
  obtain ⟨c, c0, c1, h⟩ := WhittakerFunctionals.inProdHaar RealGL2 PositiveBorelSubgroup K1 μ positiveBorelHaarMeasure κ isClosed_Bp K1_compact.isClosed
    (K1_compact.inter_left isClosed_Bp) (prod_set ▸ Pos_open) inferInstance inferInstance inferInstance inferInstance
  refine ⟨c, c0, c1, Measure.ext fun S hS => ?_⟩
  have m := measurable_pc hS
  have h := h ((pc ⁻¹' S).indicator 1) (measurable_one.indicator m)
  rw [prod_set, lintegral_indicator_one m] at h
  rw [Measure.map_apply measurable_pc hS, h, Measure.smul_apply, smul_eq_mul]
  congr 1
  have i : ∀ (a : PositiveBorelSubgroup) (b : K1), (pc ⁻¹' S).indicator (1 : RealGL2 → ENNReal) (a.1 * (b.1)⁻¹) =
      (pc ⁻¹' S).indicator 1 a.1 := fun a b => by
    obtain ⟨θ, e⟩ := (K1.inv_mem b.2)
    rw [← e]
    simp only [Set.indicator, Set.mem_preimage, pc_mul_rot, Pi.one_apply]
  have hκ : κ Set.univ = 1 := Measure.haarMeasure_self
  simp only [i, lintegral_const, hκ, mul_one]
  rw [positiveBorelHaarMeasure, lintegral_map (f := fun a : PositiveBorelSubgroup => (pc ⁻¹' S).indicator (1 : RealGL2 → ENNReal) a.1)
    (Measurable.comp (measurable_one.indicator m) measurable_subtype_coe) measurable_eH]
  have : ∀ t, (pc ⁻¹' S).indicator (1 : RealGL2 → ENNReal) (eH t).1 = S.indicator 1 t := fun t => by
    obtain ⟨s, r, x⟩ := t
    show (pc ⁻¹' S).indicator (1 : RealGL2 → ENNReal) (bp (s, r, x)) = _
    simp only [Set.indicator, Set.mem_preimage, pc_bp_eq_self, Pi.one_apply]
  simp only [this]
  exact lintegral_indicator_one hS
theorem dg_mul_nx_eq_nx_mul_dg (s r x : ℝ) : dg s r * nx x = nx (Real.exp (2 * r) * x) * dg s r := by
  apply Units.ext
  have h : Real.exp (s / 2 + r) = Real.exp (2 * r) * Real.exp (s / 2 - r) := by rw [← Real.exp_add]; ring_nf
  simp only [Units.val_mul, diagonalExp_val_eq, upperUnipotent_val_eq]
  rw [h]
  ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
  ring
theorem iwasawaIntegration_holds : IwasawaIntegration := by
  intro μ hμ
  obtain ⟨c, c0, c1, hc⟩ := map_haar_restrict_pos_eq_smul_volume μ
  refine ⟨c.toReal, ENNReal.toReal_pos c0 c1, fun k f ψ _ hf hψ hN hW => ?_⟩
  let Φ : RealGL2 → ℂ := fun g => f g * ψ g
  have Φc : Continuous Φ := hf.cc.1.mul hψ
  have Φi : Integrable Φ μ := Φc.integrable_of_hasCompactSupport hf.cc.2.mul_right
  have Φr : ∀ g θ, Φ (g * rot θ) = Φ g := fun g θ => by
    have h1 := hf.wt 0 θ g
    have h2 := hW g θ
    rw [rot_zero, one_mul] at h1
    simp only [MonoidHom.id_apply] at h2
    simp only [Φ, h1, h2]
    have : cexp (-((k * ((0 : ℝ) : ℂ) + k * (θ : ℂ)) * I)) * cexp (k * θ * I) = 1 := by
      rw [← Complex.exp_add]; simp
    linear_combination (f g * ψ g) * this
  have Φ0 : ∀ g, g ∉ Pos → Φ g = 0 := fun g h => by
    have : g.val.det < 0 := lt_of_le_of_ne (not_lt.1 h) g.det_ne_zero
    simp only [Φ, hf.neg g this, zero_mul]
  have Φb : ∀ g ∈ Pos, Φ (bp (pc g)) = Φ g := fun g h => by
    obtain ⟨_, ⟨⟨s, r, x⟩, rfl⟩, _, ⟨θ, rfl⟩, rfl⟩ := iwasawa_decomposition_of_det_pos₂ h
    rw [pc_mul_rot, pc_bp_eq_self, Φr]
  let Ψ : ℝ × ℝ × ℝ → ℂ := fun t => Φ (bp t)
  have Ψc : Continuous Ψ := Φc.comp continuous_bp
  have pm : MeasurableSet Pos := Pos_open.measurableSet
  have e1 : ∫ g, Φ g ∂μ = ∫ g in Pos, Ψ (pc g) ∂μ :=
    (setIntegral_eq_integral_of_forall_compl_eq_zero Φ0).symm.trans
      (setIntegral_congr_fun pm fun g hg => (Φb g hg).symm)
  have i1 : Integrable (fun g => Ψ (pc g)) (μ.restrict Pos) :=
    Φi.restrict.congr ((ae_restrict_iff' pm).2 (ae_of_all _ fun g hg => (Φb g hg).symm))
  have i2 : Integrable Ψ ((μ.restrict Pos).map pc) :=
    (integrable_map_measure Ψc.aestronglyMeasurable measurable_pc.aemeasurable).2 i1
  rw [hc] at i2
  have i3 : Integrable Ψ (volume.prod (volume.prod volume)) := (integrable_smul_measure c0 c1).1 i2
  have e2 : ∫ g in Pos, Ψ (pc g) ∂μ = c.toReal * ∫ t, Ψ t := by
    rw [← integral_map measurable_pc.aemeasurable Ψc.aestronglyMeasurable, hc, integral_smul_measure]
    simp
  have e3 : ∫ t, Ψ t = ∫ s : ℝ, ∫ r : ℝ, ∫ x : ℝ, Ψ (s, r, x) := by
    show ∫ t, Ψ t ∂(volume.prod (volume.prod volume)) = _
    rw [integral_prod _ i3]
    refine integral_congr_ae (i3.prod_right_ae.mono fun s hs => ?_)
    exact integral_prod _ hs
  rw [e1, e2, e3]
  congr 2
  refine funext fun s => congrArg (fun h : ℝ → ℂ => ∫ r, h r) (funext fun r => ?_)
  have h1 : ∀ x, Ψ (s, r, x) = f (dg s r * nx x) * ψ (dg s r) := fun x => by
    have h := hN (Real.exp (2 * r) * x) (dg s r)
    rw [← dg_mul_nx_eq_nx_mul_dg] at h
    show f (dg s r * nx x) * ψ (dg s r * nx x) = _
    rw [h]
  have h2 : ((Real.exp r : ℝ) : ℂ) * ((Real.exp (-r) : ℝ) : ℂ) = 1 := by
    rw [← Complex.ofReal_mul, ← Real.exp_add]; simp
  simp only [h1, AbelTransform₂]
  rw [integral_mul_const]
  linear_combination (-((∫ x : ℝ, f (dg s r * nx x)) * ψ (dg s r))) * h2
end QuaternionJacquetLanglands.IwasawaHaarMeasure₂
end
end
section
open scoped ComplexConjugate Classical
open MeasureTheory Filter Matrix Complex
open SimpleTraceFormula (cv adj TwistedOrbitalIntegral₂ ElementCentralizer)
noncomputable section
namespace QuaternionJacquetLanglands.HyperbolicOrbitalCoordinates

lemma pos_rep {y : RealGL2} (h : y ∈ IwasawaHaarMeasure₂.Pos) : ∃ θ, y = IwasawaHaarMeasure₂.bp (IwasawaHaarMeasure₂.pc y) * rot θ := by
  obtain ⟨b, hb, k, ⟨θ, rfl⟩, rfl⟩ := IwasawaHaarMeasure₂.iwasawa_decomposition_of_det_pos₂ h
  have e : IwasawaHaarMeasure₂.bp (IwasawaHaarMeasure₂.eH.symm ⟨b, hb⟩) = b := congrArg Subtype.val (IwasawaHaarMeasure₂.eH.apply_symm_apply ⟨b, hb⟩)
  have e2 : IwasawaHaarMeasure₂.pc b = IwasawaHaarMeasure₂.eH.symm ⟨b, hb⟩ := by
    conv_lhs => rw [← e]
    obtain ⟨s, r, x⟩ := IwasawaHaarMeasure₂.eH.symm ⟨b, hb⟩
    exact IwasawaHaarMeasure₂.pc_bp_eq_self s r x
  refine ⟨θ, ?_⟩
  rw [IwasawaHaarMeasure₂.pc_mul_rot, e2, e]

lemma int_zero (μ : Measure RealGL2) [μ.IsHaarMeasure] {Ψ : RealGL2 → ℂ} (hc : Continuous Ψ) (hcc : HasCompactSupport Ψ)
    (hrot : ∀ y θ, Ψ (y * rot θ) = Ψ y) (heta : ∀ y, Ψ (eta * y) = Ψ y)
    (hz : ∀ s r, ∫ x : ℝ, Ψ (dg s r * nx x) = 0) : ∫ y, Ψ y ∂μ = 0 := by
  obtain ⟨c, c0, c1, hm⟩ := IwasawaHaarMeasure₂.map_haar_restrict_pos_eq_smul_volume μ
  have pm : MeasurableSet IwasawaHaarMeasure₂.Pos := IwasawaHaarMeasure₂.Pos_open.measurableSet
  have hi : Integrable Ψ μ := hc.integrable_of_hasCompactSupport hcc
  set H : ℝ × ℝ × ℝ → ℂ := fun t => Ψ (IwasawaHaarMeasure₂.bp t) with hH
  have Hc : Continuous H := hc.comp IwasawaHaarMeasure₂.continuous_bp
  have zH : ∫ t, H t = 0 := by
    by_cases i3 : Integrable H (volume.prod (volume.prod volume))
    · have e3 : ∫ t, H t ∂(volume.prod (volume.prod volume)) = ∫ s : ℝ, ∫ r : ℝ, ∫ x : ℝ, H (s, r, x) := by
        rw [integral_prod _ i3]
        refine integral_congr_ae (i3.prod_right_ae.mono fun s hs => ?_)
        exact integral_prod _ hs
      have : ∀ s r, ∫ x : ℝ, H (s, r, x) = 0 := hz
      rw [show (volume : Measure (ℝ × ℝ × ℝ)) = volume.prod (volume.prod volume) from rfl, e3]
      simp [this]
    · rw [show (volume : Measure (ℝ × ℝ × ℝ)) = volume.prod (volume.prod volume) from rfl]
      exact integral_undef i3
  have e1 : ∫ y in IwasawaHaarMeasure₂.Pos, Ψ y ∂μ = 0 := by
    have a1 : ∫ y in IwasawaHaarMeasure₂.Pos, Ψ y ∂μ = ∫ y in IwasawaHaarMeasure₂.Pos, H (IwasawaHaarMeasure₂.pc y) ∂μ :=
      setIntegral_congr_fun pm fun y hy => by
        obtain ⟨θ, e⟩ := pos_rep hy
        show Ψ y = Ψ (IwasawaHaarMeasure₂.bp (IwasawaHaarMeasure₂.pc y))
        conv_lhs => rw [e, hrot]
    rw [a1, ← integral_map IwasawaHaarMeasure₂.measurable_pc.aemeasurable Hc.aestronglyMeasurable, hm, integral_smul_measure, zH, smul_zero]
  have e2 : ∫ y in IwasawaHaarMeasure₂.Posᶜ, Ψ y ∂μ = ∫ y in IwasawaHaarMeasure₂.Pos, Ψ y ∂μ := by
    have hp : (fun y : RealGL2 => eta * y) ⁻¹' IwasawaHaarMeasure₂.Pos = IwasawaHaarMeasure₂.Posᶜ := by
      ext y
      have he : eta.val.det = -1 := by
        rw [eta_val, det_fin_two_of]
        simp
      have h0 := det_ne y
      simp only [IwasawaHaarMeasure₂.Pos, Set.mem_preimage, Set.mem_ofPred_eq, Set.mem_compl_iff, det_mul', he, not_lt]
      constructor
      · intro h
        linarith
      · intro h
        have := lt_of_le_of_ne h h0
        linarith
    have := (measurePreserving_mul_left μ eta).setIntegral_preimage_emb (measurableEmbedding_mulLeft eta) Ψ IwasawaHaarMeasure₂.Pos
    rw [hp] at this
    simpa only [heta] using this
  have := integral_add_compl pm hi
  rw [← this, e2, e1, add_zero]

lemma exists_isRealDiagonal_same_invariants (y : RealGL2) : ∃ dy, IsRealDiagonal dy ∧ ∀ d, IsRealDiagonal d → RotationInvariantBump (d * y) = RotationInvariantBump (d * dy) := by
  have hN := N2_pos y
  have hE : 0 < y.val.det ^ 2 / N2 y := div_pos (by have := det_ne y; positivity) hN
  have hpq : Real.sqrt (y.val.det ^ 2 / N2 y) * Real.sqrt (N2 y) ≠ 0 :=
    mul_ne_zero (Real.sqrt_pos.2 hE).ne' (Real.sqrt_pos.2 hN).ne'
  refine ⟨dU _ _ hpq, isRealDiagonal_realDiagonalUnit _ _ _, fun d hd => Bp_eq_of_N2_eq_of_det_sq_eq ?_ ?_⟩
  · rw [N2_left hd, N2_left hd]
    congr 1
    have : N2 (dU _ _ hpq) = Real.sqrt (N2 y) ^ 2 := by simp [N2, realDiagonalUnit_val]
    rw [this, Real.sq_sqrt hN.le]
  · rw [det_mul', det_mul', mul_pow, mul_pow]
    congr 1
    rw [realDiagonalUnit_val, det_fin_two_of]
    simp only [mul_zero, sub_zero, mul_pow, Real.sq_sqrt hN.le, Real.sq_sqrt hE.le]
    field_simp

section
variable {h : RealGL2} {a b : ℝ} {hab : a * b ≠ 0} {γ : RealGL2}

lemma isRealDiagonal_conj_of_mem_centralizer (hne : a ≠ b) (hγ : γ = h * dU a b hab * h⁻¹) {t : RealGL2} (ht : t ∈ ElementCentralizer γ) : IsRealDiagonal (h⁻¹ * t * h) := by
  have e : γ * t = t * γ := Subgroup.mem_centralizer_iff.1 ht γ rfl
  apply isRealDiagonal_of_comm hab hne
  subst hγ
  calc dU a b hab * (h⁻¹ * t * h) = h⁻¹ * (h * dU a b hab * h⁻¹ * t) * h := by group
    _ = h⁻¹ * (t * (h * dU a b hab * h⁻¹)) * h := by rw [e]
    _ = h⁻¹ * t * h * dU a b hab := by group

lemma conj_mem_centralizer_of_isRealDiagonal (hγ : γ = h * dU a b hab * h⁻¹) {d : RealGL2} (hd : IsRealDiagonal d) : h * d * h⁻¹ ∈ ElementCentralizer γ := by
  refine Subgroup.mem_centralizer_iff.2 fun g hg => ?_
  rw [Set.mem_singleton_iff.1 hg]
  subst hγ
  have e : dU a b hab * d = d * dU a b hab := isRealDiagonal_comm (isRealDiagonal_realDiagonalUnit _ _ _) hd
  calc h * dU a b hab * h⁻¹ * (h * d * h⁻¹) = h * (dU a b hab * d) * h⁻¹ := by group
    _ = h * (d * dU a b hab) * h⁻¹ := by rw [e]
    _ = h * d * h⁻¹ * (h * dU a b hab * h⁻¹) := by group

lemma centralizer_split_regular_comm (hne : a ≠ b) (hγ : γ = h * dU a b hab * h⁻¹) (x y : ElementCentralizer γ) : x * y = y * x := by
  apply Subtype.ext
  have e := isRealDiagonal_comm (isRealDiagonal_conj_of_mem_centralizer hne hγ x.2) (isRealDiagonal_conj_of_mem_centralizer hne hγ y.2)
  show x.1 * y.1 = y.1 * x.1
  calc x.1 * y.1 = h * ((h⁻¹ * x.1 * h) * (h⁻¹ * y.1 * h)) * h⁻¹ := by group
    _ = h * ((h⁻¹ * y.1 * h) * (h⁻¹ * x.1 * h)) * h⁻¹ := by rw [e]
    _ = y.1 * x.1 := by group
end

lemma isClosed_centralizer_realGL2 (γ : RealGL2) : IsClosed ((ElementCentralizer γ : Subgroup RealGL2) : Set RealGL2) := by
  have : ((ElementCentralizer γ : Subgroup RealGL2) : Set RealGL2) = {g | γ * g = g * γ} := by
    ext g
    simp [Subgroup.mem_centralizer_iff]
  rw [this]
  exact isClosed_eq (continuous_const.mul continuous_id) (continuous_id.mul continuous_const)

lemma lg_centralizer₂ [SimpleTraceFormula.LG RealGL2] (γ : RealGL2) : SimpleTraceFormula.LG (ElementCentralizer γ) :=
  have : LocallyCompactSpace (ElementCentralizer γ) := (isClosed_centralizer_realGL2 γ).isClosedEmbedding_subtypeVal.locallyCompactSpace
  { }

end QuaternionJacquetLanglands.HyperbolicOrbitalCoordinates
end
end
section
open scoped ComplexConjugate Classical
open MeasureTheory Filter Matrix Complex
open SimpleTraceFormula (cv adj TwistedOrbitalIntegral₂ ElementCentralizer)
noncomputable section
namespace QuaternionJacquetLanglands.HyperbolicOrbitalCoordinates

lemma Bp_one_eq_one : RotationInvariantBump 1 = 1 := by
  simp [RotationInvariantBump, N2, wb_zero_eq_one]

theorem orbitalIntegral_eq_zero_of_integral_eq_zero [SimpleTraceFormula.LG RealGL2] (hQ : SimpleTraceFormula.QuotientIntegralExistence) (μ : Measure RealGL2) [SimpleTraceFormula.IsTwoSidedHaarMeasure μ] {h : RealGL2} {a b : ℝ} (hab : a * b ≠ 0) (hne : a ≠ b)
    {γ : RealGL2} (hγ : γ = h * dU a b hab * h⁻¹) (ν : Measure (ElementCentralizer γ)) (hν : ν.IsHaarMeasure) {φ : RealGL2 → ℂ}
    (hφ : Continuous φ) (hI : Integrable (OrbitalIntegrand φ (dU a b hab)) μ) (h0 : ∫ y, OrbitalIntegrand φ (dU a b hab) y ∂μ = 0) :
    TwistedOrbitalIntegral₂ (ElementCentralizer γ).subtype ν μ id γ φ = 0 := by
  have := lg_centralizer₂ γ
  have : SimpleTraceFormula.IsTwoSidedHaarMeasure ν := SimpleTraceFormula.IsTwoSidedHaarMeasure.of_comm' ν (centralizer_split_regular_comm hne hγ)
  have hi : Topology.IsClosedEmbedding (ElementCentralizer γ).subtype := (isClosed_centralizer_realGL2 γ).isClosedEmbedding_subtypeVal
  have cl := (hQ (ElementCentralizer γ) RealGL2 ν μ (ElementCentralizer γ).subtype hi).2.2.2.2.1
  set D := dU a b hab with hD
  let ft : RealGL2 → ℂ := fun x => OrbitalIntegrand φ D (h⁻¹ * x)
  have fc : Continuous ft := (cont_Ps hφ D).comp (continuous_const.mul continuous_id)
  obtain ⟨-, e⟩ := cl ft fc.measurable (hI.comp_mul_left h⁻¹)
  have e0 : ∫ x, ft x ∂μ = 0 := by
    rw [← h0]
    exact integral_mul_left_eq_self (OrbitalIntegrand φ D) h⁻¹
  let W : ElementCentralizer γ → ℝ := fun t => RotationInvariantBump (h⁻¹ * t.1 * h)
  have Wc : Continuous W := continuous_Bp.comp ((continuous_const.mul continuous_subtype_val).mul continuous_const)
  have Wcc : HasCompactSupport W := by
    have hK : IsCompact ((fun g : RealGL2 => h⁻¹ * g * h) ⁻¹' BoundedParameterSet 1 0) := by
      have : (fun g : RealGL2 => h⁻¹ * g * h) ⁻¹' BoundedParameterSet 1 0 = (fun g : RealGL2 => h * g * h⁻¹) '' BoundedParameterSet 1 0 := by
        ext g
        constructor
        · intro hg
          exact ⟨_, hg, by group⟩
        · rintro ⟨c, hc, rfl⟩
          simpa [Set.mem_preimage, mul_assoc] using hc
      rw [this]
      exact (cpt_Cs 1 0).image ((continuous_const.mul continuous_id).mul continuous_const)
    refine HasCompactSupport.intro (hi.isCompact_preimage hK) fun t ht => ?_
    by_contra hW
    exact ht (mem_Cs_of_D (isRealDiagonal_conj_of_mem_centralizer hne hγ t.2) hW)
  have Wpos : 0 < ∫ t, W t ∂ν := Wc.integral_pos_of_hasCompactSupport_nonneg_nonzero Wcc (fun t => zero_le_Bp _)
    (x := 1) (by simp [W, Bp_one_eq_one])
  have key : ∀ x : RealGL2, ∫ t, ft ((ElementCentralizer γ).subtype t * x) ∂ν = ((∫ t, W t ∂ν : ℝ) : ℂ) * φ (x⁻¹ * γ * x) := by
    intro x
    obtain ⟨dy, hdy, hB⟩ := exists_isRealDiagonal_same_invariants (h⁻¹ * x)
    let ty : ElementCentralizer γ := ⟨h * dy * h⁻¹, conj_mem_centralizer_of_isRealDiagonal hγ hdy⟩
    have pt : ∀ t : ElementCentralizer γ, ft ((ElementCentralizer γ).subtype t * x) = ((W (t * ty) : ℝ) : ℂ) * φ (x⁻¹ * γ * x) := by
      intro t
      have c1 : (h⁻¹ * ((ElementCentralizer γ).subtype t * x))⁻¹ * D * (h⁻¹ * ((ElementCentralizer γ).subtype t * x)) = x⁻¹ * γ * x := by
        have ct : γ * t.1 = t.1 * γ := Subgroup.mem_centralizer_iff.1 t.2 γ rfl
        show (h⁻¹ * (t.1 * x))⁻¹ * D * (h⁻¹ * (t.1 * x)) = x⁻¹ * γ * x
        calc (h⁻¹ * (t.1 * x))⁻¹ * D * (h⁻¹ * (t.1 * x)) = x⁻¹ * t.1⁻¹ * (h * D * h⁻¹ * t.1) * x := by group
          _ = x⁻¹ * t.1⁻¹ * (t.1 * γ) * x := by rw [← hγ, ct]
          _ = x⁻¹ * γ * x := by group
      have c2 : RotationInvariantBump (h⁻¹ * ((ElementCentralizer γ).subtype t * x)) = W (t * ty) := by
        have := hB _ (isRealDiagonal_conj_of_mem_centralizer hne hγ t.2)
        show RotationInvariantBump (h⁻¹ * (t.1 * x)) = RotationInvariantBump (h⁻¹ * (t.1 * (h * dy * h⁻¹)) * h)
        calc RotationInvariantBump (h⁻¹ * (t.1 * x)) = RotationInvariantBump (h⁻¹ * t.1 * h * (h⁻¹ * x)) := by congr 1; group
          _ = RotationInvariantBump (h⁻¹ * t.1 * h * dy) := this
          _ = RotationInvariantBump (h⁻¹ * (t.1 * (h * dy * h⁻¹)) * h) := by congr 1; group
      simp only [ft, OrbitalIntegrand, c1, c2]
    simp only [pt]
    rw [integral_mul_const, integral_complex_ofReal, integral_mul_right_eq_self W ty]
  simp only [key] at e
  rw [integral_const_mul, e0] at e
  have hC : ((∫ t, W t ∂ν : ℝ) : ℂ) ≠ 0 := by exact_mod_cast Wpos.ne'
  exact (mul_eq_zero.1 e).resolve_left hC

lemma apply_conj_rot_of_hasWeightType {k : ℤ} {f : RealGL2 → ℂ} (hf : HasWeightType₂ k k f) (θ : ℝ) (g : RealGL2) : f (rot (-θ) * g * rot θ) = f g := by
  rw [hf.wt]
  have : -(((k : ℂ) * ((-θ : ℝ) : ℂ) + (k : ℂ) * (θ : ℂ)) * I) = 0 := by
    push_cast
    ring
  rw [this, Complex.exp_zero, one_mul]

end QuaternionJacquetLanglands.HyperbolicOrbitalCoordinates

namespace QuaternionJacquetLanglands

theorem hyp_proof (hS : RealGL2BasicProperties) (hA : AbelTransformEquality) (hQ : SimpleTraceFormula.QuotientIntegralExistence) : HyperbolicOrbitalIntegrals := by
  intro μ hμ γ ν hsep hred hν f hf
  obtain ⟨hLG, hUH, hdec, hTyp, -⟩ := hS
  have := hLG
  have := hUH μ hμ
  obtain ⟨G, hG, hfG⟩ := hf
  obtain ⟨h, a, b, hab, hne, hγ⟩ := HyperbolicOrbitalCoordinates.exists_conj_diagonal_of_separable_of_not_irreducible γ hsep hred
  have t₁ : HasWeightType₂ (kw true) (kw true) (f true) := by rw [hfG]; exact hTyp G hG true
  have t₀ : HasWeightType₂ (kw false) (kw false) (f false) := by rw [hfG]; exact hTyp G hG false
  have e₁ : Even (kw true) := by simp [kw]
  have e₀ : Even (kw false) := by simp [kw]
  have hAb : ∀ s r, AbelTransform₂ (f true) s r = AbelTransform₂ (f false) s r := fun s r => by
    rw [hfG, hfG]
    exact (hA G hG).1 s r
  set φ : RealGL2 → ℂ := f true - f false with hφ
  have cφ : IsContinuousCompactSupport₈ φ := ⟨t₁.cc.1.sub t₀.cc.1, t₁.cc.2.sub t₀.cc.2⟩
  have hr : ∀ θ g, φ (rot (-θ) * g * rot θ) = φ g := fun θ g => by
    simp only [hφ, Pi.sub_apply, HyperbolicOrbitalCoordinates.apply_conj_rot_of_hasWeightType t₁, HyperbolicOrbitalCoordinates.apply_conj_rot_of_hasWeightType t₀]
  have hD := HyperbolicOrbitalCoordinates.isRealDiagonal_realDiagonalUnit a b hab
  have hc := HyperbolicOrbitalCoordinates.cont_Ps cφ.1 (HyperbolicOrbitalCoordinates.dU a b hab)
  have hcc := HyperbolicOrbitalCoordinates.cc_Ps cφ hr hab hne hdec
  have hz : ∀ s r, ∫ x : ℝ, HyperbolicOrbitalCoordinates.OrbitalIntegrand φ (HyperbolicOrbitalCoordinates.dU a b hab) (dg s r * nx x) = 0 := fun s r => by
    simp only [HyperbolicOrbitalCoordinates.Ps_dn hD]
    rw [integral_const_mul, HyperbolicOrbitalCoordinates.J_zero t₁ t₀ e₁ e₀ hAb hab hne, mul_zero]
  exact HyperbolicOrbitalCoordinates.orbitalIntegral_eq_zero_of_integral_eq_zero hQ μ hab hne hγ ν hν cφ.1 (hc.integrable_of_hasCompactSupport hcc)
    (HyperbolicOrbitalCoordinates.int_zero μ hc hcc (HyperbolicOrbitalCoordinates.Ps_rot hr _) (HyperbolicOrbitalCoordinates.Ps_dec hD HyperbolicOrbitalCoordinates.isRealDiagonal_eta HyperbolicOrbitalCoordinates.Bp_eta_mul) hz)

end QuaternionJacquetLanglands
end
end
