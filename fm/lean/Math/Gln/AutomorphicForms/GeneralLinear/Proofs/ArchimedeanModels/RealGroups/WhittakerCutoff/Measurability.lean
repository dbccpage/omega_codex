import Gln.AutomorphicForms.GeneralLinear.Proofs.ArchimedeanModels.RealGroups.WhittakerCutoff.EntireIntegrals
import Gln.AutomorphicForms.GeneralLinear.ArchimedeanModels.MellinConvergence
import Gln.AutomorphicForms.GeneralLinear.Proofs.ArchimedeanWhittakerIntegrals.HaarMeasure.SchwartzIntegrability

open Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology Nat ContDiff

noncomputable section
namespace GeneralLinearForms.Proofs₂.WhittakerCutoffContinuation
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.ArchimedeanWhittaker GeneralLinearForms.ArchimedeanWhittakerIntegrals GeneralLinearForms.ArchimedeanModels GeneralLinearForms.SymmetricFunctions
open GeneralLinearForms.Proofs₂.L_j35 (uf continuousAt_toUnit unit_open)

variable {𝕜 : Type} [RCLike 𝕜] {n : ℕ}

lemma groupNorm_ge_one (x : GL (Fin n) 𝕜) : 1 ≤ ArchimedeanParameters.bn x := by
  unfold ArchimedeanParameters.bn
  have : 0 ≤ ∑ a, ∑ b, (‖x.val a b‖ + ‖x.inv a b‖) := by positivity
  linarith

lemma Bn_bn_self (x : GL (Fin n) 𝕜) : HasEntriesBoundedBy (ArchimedeanParameters.bn x) x := by
  intro a b
  have h1 : ‖x.val a b‖ + ‖x.inv a b‖ ≤ ∑ a, ∑ b, (‖x.val a b‖ + ‖x.inv a b‖) := by
    refine le_trans ?_ (Finset.single_le_sum (f := fun a => ∑ b, (‖x.val a b‖ + ‖x.inv a b‖)) (fun _ _ => by positivity) (Finset.mem_univ a))
    exact Finset.single_le_sum (f := fun b => ‖x.val a b‖ + ‖x.inv a b‖) (fun _ _ => by positivity) (Finset.mem_univ b)
  unfold ArchimedeanParameters.bn
  constructor <;> linarith [norm_nonneg (x.val a b), norm_nonneg (x.inv a b)]

lemma groupNorm_continuous : Continuous (ArchimedeanParameters.bn : GL (Fin n) 𝕜 → ℝ) := by
  unfold ArchimedeanParameters.bn
  refine continuous_const.add (continuous_finsetSum _ fun a _ => continuous_finsetSum _ fun b _ => ?_)
  exact (Units.continuous_val.matrix_elem a b).norm.add (Units.continuous_coe_inv.matrix_elem a b).norm

lemma md_pos {t : 𝕜} (h : t ≠ 0) : 0 < md t := by unfold md; positivity

lemma mp_mul {a b : 𝕜} (ha : a ≠ 0) (hb : b ≠ 0) (z : ℂ) : mp (a * b) z = mp a z * mp b z := by
  unfold mp
  have : md (a * b) = md a * md b := by simp [md, mul_pow]
  rw [this, Real.log_mul (md_pos ha).ne' (md_pos hb).ne', ← Complex.exp_add]
  push_cast; ring_nf

lemma det_ne (x : GL (Fin n) 𝕜) : x.val.det ≠ 0 := by
  have := (Matrix.isUnit_iff_isUnit_det _).1 x.isUnit
  exact this.ne_zero

lemma mp_bd (z : ℂ) : ∃ (A : ℝ) (M : ℕ), 0 ≤ A ∧ ∀ x : GL (Fin n) 𝕜, ‖mp x.val.det z‖ ≤ A * ArchimedeanParameters.bn x ^ M := by
  set k := ⌈|z.re| * dd 𝕜⌉₊ with hk
  refine ⟨(n ! : ℝ) ^ k, n * k, by positivity, fun x => ?_⟩
  set b := ArchimedeanParameters.bn x
  have hb := groupNorm_ge_one x
  set y : ℝ := n ! * b ^ n with hy
  have hy1 : 1 ≤ y := by
    have h1 : (1 : ℝ) ≤ n ! := by exact_mod_cast Nat.one_le_iff_ne_zero.2 (Nat.factorial_ne_zero n)
    have h2 : (1 : ℝ) ≤ b ^ n := one_le_pow₀ hb
    calc (1 : ℝ) = 1 * 1 := by ring
      _ ≤ _ := mul_le_mul h1 h2 (by norm_num) (by positivity)
  have d1 : ‖x.val.det‖ ≤ y := GeneralLinearForms.Proofs₂.HaarGroupIntegrability.det_bd _ _ fun i j => (Bn_bn_self x i j).1
  have d2 : ‖x.val.det‖⁻¹ ≤ y := by
    have e : x.val.det * x.inv.det = 1 := by rw [← det_mul, x.val_inv, det_one]
    have : ‖x.val.det‖⁻¹ = ‖x.inv.det‖ := by
      rw [← norm_inv, inv_eq_of_mul_eq_one_right e]
    rw [this]
    exact GeneralLinearForms.Proofs₂.HaarGroupIntegrability.det_bd _ _ fun i j => (Bn_bn_self x i j).2
  have hn : 0 < ‖x.val.det‖ := norm_pos_iff.2 (det_ne x)
  have l0 : 0 ≤ Real.log y := Real.log_nonneg hy1
  have l1 : |Real.log ‖x.val.det‖| ≤ Real.log y := by
    rw [abs_le]
    constructor
    · have := Real.log_le_log (inv_pos.2 hn) d2
      rw [Real.log_inv] at this; linarith
    · exact Real.log_le_log hn d1
  have e1 : ‖mp x.val.det z‖ = Real.exp (z.re * (dd 𝕜 * Real.log ‖x.val.det‖)) := by
    unfold mp md
    rw [Complex.norm_exp, Real.log_pow]
    simp
  rw [e1]
  have : z.re * (dd 𝕜 * Real.log ‖x.val.det‖) ≤ k * Real.log y := by
    calc z.re * (dd 𝕜 * Real.log ‖x.val.det‖) ≤ |z.re * (dd 𝕜 * Real.log ‖x.val.det‖)| := le_abs_self _
      _ = (|z.re| * dd 𝕜) * |Real.log ‖x.val.det‖| := by rw [abs_mul, abs_mul, Nat.abs_cast]; ring
      _ ≤ k * Real.log y := mul_le_mul (Nat.le_ceil _) l1 (abs_nonneg _) (by positivity)
  calc Real.exp _ ≤ Real.exp (k * Real.log y) := Real.exp_le_exp.2 this
    _ = y ^ k := by rw [← Real.log_pow, Real.exp_log (by positivity)]
    _ = _ := by rw [hy, mul_pow, ← pow_mul]

lemma ch0 (s : ℂ) (t : 𝕜ˣ) : ch ((0 : ℤ), s) t = mp t.val s := by simp [ArchimedeanWhittaker.ch, mp]

lemma continuous_of_smoothAt_id {ph : GL (Fin n) 𝕜 → ℂ} (h : SmoothAt (MonoidHom.id (GL (Fin n) 𝕜)) ph) : Continuous ph := by
  obtain ⟨Φ, h1, h2⟩ := h 1
  have e : ph = fun x : GL (Fin n) 𝕜 => Φ x.val := by funext x; simpa using h2 x
  rw [e]
  exact h1.continuousOn.comp_continuous (f := fun x : GL (Fin n) 𝕜 => (x.val : Fin n → Fin n → 𝕜)) Units.continuous_val (fun x => det_ne x)

variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℂ X]

lemma whittakerVector_mul (R : GL (Fin n) 𝕜 →* (X →L[ℂ] X)) (ℓ : X →ₗ[ℂ] ℂ) (z : ℂ) (v : X) (g x : GL (Fin n) 𝕜) :
    TwistedWhittakerCoefficient R ℓ z v (g * x) = TwistedWhittakerCoefficient R ℓ z (R x v) g * mp x.val.det z := by
  unfold TwistedWhittakerCoefficient
  rw [map_mul, Units.val_mul, det_mul, mp_mul (det_ne g) (det_ne x)]
  have : (R g * R x) v = R g (R x v) := rfl
  rw [this]; ring

lemma a1_cont {l : ℕ} : Continuous (a1 : 𝕜ˣ → GL (Fin (1 + l)) 𝕜) := by
  have c1 : Continuous (fun a : GL (Fin 1) 𝕜 => bl a (1 : GL (Fin l) 𝕜)) := by
    rw [Units.continuous_iff]
    constructor
    · show Continuous fun a : GL (Fin 1) 𝕜 => reindex finSumFinEquiv finSumFinEquiv (fromBlocks a.val 0 0 (1 : GL (Fin l) 𝕜).val)
      exact Continuous.matrix_reindex (Continuous.matrix_fromBlocks Units.continuous_val continuous_const continuous_const
        continuous_const) _ _
    · show Continuous fun a : GL (Fin 1) 𝕜 => reindex finSumFinEquiv finSumFinEquiv (fromBlocks a.inv 0 0 (1 : GL (Fin l) 𝕜).inv)
      exact Continuous.matrix_reindex (Continuous.matrix_fromBlocks Units.continuous_coe_inv continuous_const continuous_const
        continuous_const) _ _
  have c2 : Continuous (fun t : 𝕜ˣ => (dg fun _ : Fin 1 => t : GL (Fin 1) 𝕜)) := by
    rw [Units.continuous_iff]
    constructor
    · show Continuous fun t : 𝕜ˣ => (diagonal fun _ => (t : 𝕜) : Matrix (Fin 1) (Fin 1) 𝕜)
      exact Continuous.matrix_diagonal (continuous_pi fun _ => Units.continuous_val)
    · show Continuous fun t : 𝕜ˣ => (diagonal fun _ => (t⁻¹ : 𝕜ˣ).val : Matrix (Fin 1) (Fin 1) 𝕜)
      exact Continuous.matrix_diagonal (continuous_pi fun _ => Units.continuous_coe_inv)
  exact c1.comp c2

variable [MeasurableSpace 𝕜] [BorelSpace 𝕜]

lemma toGeneralLinear_measurable : Measurable (uf : Mx n 𝕜 → GL (Fin n) 𝕜) := by
  have := FiniteDimensional.proper_rclike 𝕜 𝕜
  have e : (uf : Mx n 𝕜 → GL (Fin n) 𝕜) = {y : Mx n 𝕜 | IsUnit (of y)}.piecewise uf (fun _ => 1) := by
    funext y
    by_cases h : IsUnit (of y)
    · simp [Set.piecewise, h]
    · simp [Set.piecewise, h, uf]
  rw [e]
  refine ContinuousOn.measurable_piecewise ?_ continuousOn_const unit_open.measurableSet
  intro y hy
  exact (continuousAt_toUnit y hy).continuousWithinAt

lemma extendByZero_measurable {κ : GL (Fin n) 𝕜 → ℂ} (hκ : Measurable κ) : Measurable (ex0 κ) := by
  have := FiniteDimensional.proper_rclike 𝕜 𝕜
  have e : ex0 κ = {y : Mx n 𝕜 | IsUnit (of y)}.piecewise (fun y => κ (uf y)) 0 := by
    funext y
    unfold ex0 uf
    by_cases h : IsUnit (of y)
    · simp [Set.piecewise, h]
    · simp [Set.piecewise, h]
  rw [e]
  exact (hκ.comp toGeneralLinear_measurable).piecewise unit_open.measurableSet measurable_const

end GeneralLinearForms.Proofs₂.WhittakerCutoffContinuation
