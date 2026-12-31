import Gln.AutomorphicForms.GeneralLinear.NumberFields.LFunctions.CircleMethodConverse.DescentMeasurability
import Gln.AutomorphicForms.GeneralLinear.NumberFields.LFunctions.CircleMethodConverse.DescentFourierInversion

set_option linter.deprecated false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
noncomputable section
open NumberField GaussianFoundations.Ideles RamanujanBound.Statement RamanujanBound.Cusp RamanujanBound.Change Automorphic.Tate Matrix Filter Topology Grand.Cusp
open MeasureTheory hiding integral
open Grand.Edge (Mat IsBruhat hat power)
open Grand.Jacquet (RealMat realMat cellTest Fits)
open RamanujanBound.Change.Constant (Levi Rad levi radical blocks)
open scoped Classical ENNReal ComplexConjugate ContDiff Pointwise InnerProductSpace
namespace GeneralLinearForms.Arcs.ParabolicDescent
variable {E : Type} [Field E] [NumberField E] {r r' n : ℕ}

abbrev Y (n : ℕ) (E : Type) [Field E] [NumberField E] := Fin n × Fin n → Adele E

def zeta (κ : GA n E) (ξ : Mat n n E) (z : GA n E × Y n E) : Mat n n E := z.1.1 * (ξ + of z.2.curry) * κ⁻¹.1

def cf (φ : RealMat (r + r') (r + r') E → ℂ) (Φ : Mat r r' E → ℂ) (R : ℂ) (κ : GA (r + r') E) (ξ : Mat (r + r') (r + r') E)
    (z : GA (r + r') E × Y (r + r') E) : ℂ :=
  power R (κ⁻¹ * z.1) * hat (cellTest φ ∅ 1 0) (of z.2.curry) * hat Φ (-b21 (zeta κ ξ z))

theorem continuous_zeta (κ : GA n E) (ξ : Mat n n E) : Continuous (zeta κ ξ) :=
  ((Units.continuous_val.comp continuous_fst).matrix_mul
    (continuous_const.add (Constant.continuous_curry.comp continuous_snd))).matrix_mul continuous_const

theorem bruhat_cell {φ : RealMat r r E → ℂ} (hφ : Bump φ) : IsBruhat (cellTest φ ∅ 1 (0 : Mat r r E)) :=
  Grand.Jacquet.bruhat_cellTest (S := ∅) (A := 0) (fun v _ i j => by simp) one_pos (hφ.2.1.toSchwartzMap hφ.1)

theorem rapid_hat {a b : ℕ} {Φ : Mat a b E → ℂ} (h : IsBruhat Φ) : Grand.Edge.IsRapid (hat Φ) := (Grand.Edge.isBruhat_iff.1 h).2

theorem continuous_ker₂ (c : Place E → ℂ) {φ : RealMat r r E → ℂ} (hφ : Bump φ) (R : ℂ) {Z : Type} [TopologicalSpace Z] {ξ : Z → Mat r r E}
    {x : Z → GA r E} (hξ : Continuous ξ) (hx : Continuous x) : Continuous fun z => ker c φ R (ξ z) (x z) :=
  ((((KernelSupportBounds.rapid_cell hφ).continuous.comp (Units.continuous_val.comp hx)).mul
    (continuous_coe_psi.comp (hξ.matrix_mul (Units.continuous_val.comp hx)).matrix_trace)).mul
    ((KernelSupportBounds.continuous_chi c).comp hx)).mul ((Grand.Edge.continuous_power R).comp hx)

variable {Ω : Set (GA (r + r') E)} {φ : RealMat (r + r') (r + r') E → ℂ} {φ₁ : RealMat r r E → ℂ} {φ₂ : RealMat r' r' E → ℂ} {Φ : Mat r r' E → ℂ}
  {κ κ' : GA (r + r') E} {c : Place E → ℂ}

theorem continuous_descentIntegrand (hφ : Bump φ) (hΦ : IsBruhat Φ) (R : ℂ) (κ : GA (r + r') E) (ξ : Mat (r + r') (r + r') E) : Continuous (cf φ Φ R κ ξ) :=
  (((Grand.Edge.continuous_power R).comp (continuous_const.mul continuous_fst)).mul
    ((rapid_hat (bruhat_cell hφ)).continuous.comp (Constant.continuous_curry.comp continuous_snd))).mul
    ((rapid_hat hΦ).continuous.comp ((continuous_zeta κ ξ).matrix_submatrix _ _).neg)

theorem ker_point (hu : Ω ⊆ (unitsOff (r + r') ∅ : Subgroup (GA (r + r') E))) (hφ : Bump φ) (hcut : Cut Ω φ φ₁ φ₂ Φ) (hκ : κ ∈ Ω) (hκ' : κ' ∈ Ω)
    (c : Place E → ℂ) (R : ℂ) (ξ : Mat (r + r') (r + r') E) (m : Levi r r' E) (t : Rad r r' E) :
    ker c φ R ξ (κ⁻¹ * (levi m * radical t * κ')) = ∫ y : Y (r + r') E, power R (κ⁻¹ * κ') * hat (cellTest φ ∅ 1 0) (of y.curry) *
      (ker c φ₁ R (b11 (zeta κ ξ (κ', y))) m.1 * ker c φ₂ R (b22 (zeta κ ξ (κ', y))) m.2) *
      (Φ (m.1.1 * of t.curry) * psi (b21 (zeta κ ξ (κ', y)) * (m.1.1 * of t.curry)).trace) := by
  have hX : (κ⁻¹ * (levi m * radical t * κ')).1 = κ⁻¹.1 * blocks m.1.1 (m.1.1 * of t.curry) 0 m.2.1 * κ'.1 := by
    rw [Units.val_mul, Units.val_mul, coe_par, Matrix.mul_assoc]
  unfold ker
  rw [(KernelSupportBounds.chi_mul c (inv_mem (hu hκ)) _).1, (KernelSupportBounds.chi_mul c (hu hκ') _).2, hX]
  simp only [Grand.Jacquet.power_mul _ κ⁻¹, Grand.Jacquet.power_mul _ _ κ', power_par]
  set u := m.1.1 * of t.curry
  set X : Mat (r + r') (r + r') E := κ⁻¹.1 * blocks m.1.1 u 0 m.2.1 * κ'.1 with hX'
  have h1 : cellTest φ ∅ 1 0 X * chi c (levi m * radical t) =
      cellTest φ ∅ 1 0 X * (cellTest φ₁ ∅ 1 0 m.1.1 * cellTest φ₂ ∅ 1 0 m.2.1 * Φ u * chi c m.1 * chi c m.2) := by
    by_cases h : cellTest φ ∅ 1 0 X = 0
    · rw [h, zero_mul, zero_mul]
    · obtain ⟨e1, e2, e3, e4, e5⟩ := hcut κ hκ κ' hκ' _ _ _ h
      rw [e1, e2, e3, chi_par c t e4 e5]; ring
  rw [mul_right_comm (cellTest φ ∅ 1 0 X), h1, inversion (bruhat_cell hφ) X, mul_assoc, mul_assoc, ← integral_mul_const]
  congr 1; funext y
  have h2 : (of y.curry * X).trace + (ξ * X).trace = (b11 (zeta κ ξ (κ', y)) * m.1.1).trace + (b21 (zeta κ ξ (κ', y)) * u).trace +
      (b22 (zeta κ ξ (κ', y)) * m.2.1).trace := by
    rw [← trace_par, ← trace_add, ← Matrix.add_mul, add_comm _ ξ, hX', ← Matrix.mul_assoc, trace_mul_comm]
    simp only [zeta, Matrix.mul_assoc]
  have h3 := congrArg (fun z => (psi z : ℂ)) h2
  simp only [AddChar.map_add_eq_mul, Circle.coe_mul] at h3
  linear_combination (hat (cellTest φ ∅ 1 0) (of y.curry) * (cellTest φ₁ ∅ 1 0 m.1.1 * cellTest φ₂ ∅ 1 0 m.2.1 * Φ u * chi c m.1 * chi c m.2) *
    (power R κ⁻¹ * (power R m.1 * power R m.2 * power R κ'))) * h3

theorem ker_inner (hu : Ω ⊆ (unitsOff (r + r') ∅ : Subgroup (GA (r + r') E))) (hφ : Bump φ) (h₁ : Bump φ₁) (h₂ : Bump φ₂) (hΦ : IsBruhat Φ)
    (hcut : Cut Ω φ φ₁ φ₂ Φ) (hκ : κ ∈ Ω) (hκ' : κ' ∈ Ω) (hc : ∀ v, ‖c v‖ ≤ 1) (R : ℂ) (ξ : Mat (r + r') (r + r') E) (m : Levi r r' E) :
    ∫ t : Rad r r' E, ker c φ R ξ (κ⁻¹ * (levi m * radical t * κ')) = ∫ y : Y (r + r') E, cf φ Φ R κ ξ (κ', y) *
      (ker c φ₁ (R - r') (b11 (zeta κ ξ (κ', y))) m.1 * ker c φ₂ R (b22 (zeta κ ξ (κ', y))) m.2) := by
  simp only [ker_point hu hφ hcut hκ hκ']
  have hs := Grand.Edge.integral_slide (fun u : Mat r r' E => ∫ y : Y (r + r') E, power R (κ⁻¹ * κ') * hat (cellTest φ ∅ 1 0) (of y.curry) *
      (ker c φ₁ R (b11 (zeta κ ξ (κ', y))) m.1 * ker c φ₂ R (b22 (zeta κ ξ (κ', y))) m.2) *
      (Φ u * psi (b21 (zeta κ ξ (κ', y)) * u).trace)) m.1⁻¹ 1
  simp only [inv_inv, Units.val_one, Matrix.mul_one] at hs
  rw [hs, integral_integral_swap, ← integral_const_mul]
  · congr 1; funext y
    rw [integral_const_mul, cf, Grand.Edge.hat_eq (Φ := Φ)]
    simp only [Matrix.neg_mul, trace_neg, neg_neg]
    have : ker c φ₁ (R - r') (b11 (zeta κ ξ (κ', y))) m.1 =
        (Real.exp (r * detPos (1 : GA r' E) - r' * detPos m.1⁻¹) : ℝ) * ker c φ₁ R (b11 (zeta κ ξ (κ', y))) m.1 := by
      simp only [ker, power, detPos_one, detPos_inv]
      rw [mul_left_comm, Complex.ofReal_exp, ← Complex.exp_add]
      congr 2; push_cast; ring
    rw [this]; ring
  · have hz : Continuous fun p : Rad r r' E × Y (r + r') E => zeta κ ξ (κ', p.2) := (continuous_zeta κ ξ).comp (continuous_const.prodMk continuous_snd)
    have hu : Continuous fun p : Rad r r' E × Y (r + r') E => (of p.1.curry : Mat r r' E) := Constant.continuous_curry.comp continuous_fst
    refine (((hΦ.rapid.integrable.mul_prod (rapid_hat (bruhat_cell hφ)).integrable).norm).const_mul
      (‖power R (κ⁻¹ * κ')‖ * (‖power R m.1 * cellTest φ₁ ∅ 1 0 m.1.1‖ * ‖power R m.2 * cellTest φ₂ ∅ 1 0 m.2.1‖))).mono'
      (Continuous.aestronglyMeasurable ?_) (.of_forall fun p => ?_)
    · exact ((continuous_const.mul ((rapid_hat (bruhat_cell hφ)).continuous.comp (Constant.continuous_curry.comp continuous_snd))).mul
        ((continuous_ker₂ c h₁ R (hz.matrix_submatrix _ _) continuous_const).mul (continuous_ker₂ c h₂ R (hz.matrix_submatrix _ _) continuous_const))).mul
        ((hΦ.rapid.continuous.comp hu).mul (continuous_coe_psi.comp ((hz.matrix_submatrix _ _).matrix_mul hu).matrix_trace))
    · have e1 := KernelSupportBounds.norm_ker hc φ₁ R (b11 (zeta κ ξ (κ', p.2))) m.1
      have e2 := KernelSupportBounds.norm_ker hc φ₂ R (b22 (zeta κ ξ (κ', p.2))) m.2
      generalize ‖power R m.1 * cellTest φ₁ ∅ 1 0 m.1.1‖ = s₁ at e1 ⊢
      generalize ‖power R m.2 * cellTest φ₂ ∅ 1 0 m.2.1‖ = s₂ at e2 ⊢
      have := (norm_nonneg _).trans e1
      simp only [Function.uncurry, norm_mul, Circle.norm_coe, mul_one]
      calc _ ≤ ‖power R (κ⁻¹ * κ')‖ * ‖hat (cellTest φ ∅ 1 0) (of p.2.curry)‖ * (s₁ * s₂) * ‖Φ (of p.1.curry)‖ := by gcongr
        _ = _ := by ring

theorem int_ker (hr : 1 ≤ r) {φ : RealMat r r E → ℂ} (hφ : Bump φ) {R : ℂ} (hR : r < R.re) :
    Integrable (fun x : GA r E => ‖power R x * cellTest φ ∅ 1 0 x.1‖) .haar := by
  have : NeZero r := ⟨by omega⟩
  exact (Grand.Jacquet.integrable_power (KernelSupportBounds.rapid_cell hφ) hR).norm

theorem ker_ker (hr : 1 ≤ r) {φ : RealMat r r E → ℂ} (hφ : Bump φ) {R : ℂ} (hR : r < R.re) (hc : ∀ v, ‖c v‖ ≤ 1) (ξ : Mat r r E) :
    Ker (ker c φ R ξ) :=
  ⟨(KernelSupportBounds.continuous_ker c hφ R ξ).measurable, (int_ker hr hφ hR).mono' (KernelSupportBounds.continuous_ker c hφ R ξ).aestronglyMeasurable
    (.of_forall (KernelSupportBounds.norm_ker hc φ R ξ))⟩

theorem isBoundedMeasurable_levi_mul {f : GA (r + r') E → ℂ} (hf : Bc f) : IsBoundedMeasurable₄ fun p : GA (r + r') E × Levi r r' E => f (levi p.2 * p.1) :=
  ⟨hf.1.measurable.comp ((Constant.measurable_levi.comp measurable_snd).mul measurable_fst), hf.2.imp fun _ h _ => h _⟩

theorem two_eq {k₁ : GA r E → ℂ} {k₂ : GA r' E → ℂ} (h₁ : Ker k₁) (h₂ : Ker k₂) {F : Levi r r' E → ℂ} (hF : IsBoundedMeasurable₄ F) (m : Levi r r' E) :
    two k₁ k₂ F m = ∫ x : Levi r r' E, k₁ x.1 * k₂ x.2 * F (m * x) ∂(Measure.haar.prod .haar) := by
  rw [integral_prod _ ((hF.comp (u := fun x : Levi r r' E => m * x)
    ((measurable_fst.const_mul m.1).prodMk (measurable_snd.const_mul m.2))).int (h₁.2.mul_prod h₂.2))]
  simp only [two, act, ← integral_const_mul, mul_assoc]
  rfl

def part (c : Place E → ℂ) (φ₁ : RealMat r r E → ℂ) (φ₂ : RealMat r' r' E → ℂ) (R : ℂ) (κ : GA (r + r') E) (ξ : Mat (r + r') (r + r') E)
    (f : GA (r + r') E → ℂ) (z : GA (r + r') E × Y (r + r') E) : Levi r r' E → ℂ :=
  two (ker c φ₁ (R - r') (b11 (zeta κ ξ z))) (ker c φ₂ R (b22 (zeta κ ξ z))) fun m => f (levi m * z.1)

theorem isBoundedMeasurable_part (hr : 1 ≤ r) (hr' : 1 ≤ r') (h₁ : Bump φ₁) (h₂ : Bump φ₂) {R : ℂ} (hR₁ : r < (R - r').re) (hR₂ : r' < R.re) (hc : ∀ v, ‖c v‖ ≤ 1)
    (κ : GA (r + r') E) (ξ : Mat (r + r') (r + r') E) {f : GA (r + r') E → ℂ} (hf : Bc f) :
    IsBoundedMeasurable₄ fun p : (GA (r + r') E × Y (r + r') E) × Levi r r' E => part c φ₁ φ₂ R κ ξ f p.1 p.2 := by
  have m₁ : Continuous fun p : (GA (r + r') E × Y (r + r') E) × GA r E => ker c φ₁ (R - r') (b11 (zeta κ ξ p.1)) p.2 :=
    continuous_ker₂ c h₁ _ (((continuous_zeta κ ξ).comp continuous_fst).matrix_submatrix _ _) continuous_snd
  have m₂ : Continuous fun p : (GA (r + r') E × Y (r + r') E) × GA r' E => ker c φ₂ R (b22 (zeta κ ξ p.1)) p.2 :=
    continuous_ker₂ c h₂ _ (((continuous_zeta κ ξ).comp continuous_fst).matrix_submatrix _ _) continuous_snd
  have m₃ : IsBoundedMeasurable₄ fun p : (GA (r + r') E × Y (r + r') E) × Levi r r' E => f (levi p.2 * p.1.1) :=
    (isBoundedMeasurable_levi_mul hf).comp (u := fun p : (GA (r + r') E × Y (r + r') E) × Levi r r' E => (p.1.1, p.2)) (measurable_fst.fst.prodMk measurable_snd)
  exact isBoundedMeasurable_two (k₁ := fun z => ker c φ₁ (R - r') (b11 (zeta κ ξ z))) (k₂ := fun z => ker c φ₂ R (b22 (zeta κ ξ z)))
    (F := fun z m => f (levi m * z.1)) m₁.measurable (int_ker hr h₁ hR₁) (fun _ => KernelSupportBounds.norm_ker hc _ _ _)
    m₂.measurable (int_ker hr' h₂ hR₂) (fun _ => KernelSupportBounds.norm_ker hc _ _ _) m₃

theorem act_eq (hr : 1 ≤ r) (hr' : 1 ≤ r') (hu : Ω ⊆ (unitsOff (r + r') ∅ : Subgroup (GA (r + r') E))) (hφ : Bump φ) (h₁ : Bump φ₁) (h₂ : Bump φ₂)
    (hΦ : IsBruhat Φ) (hcut : Cut Ω φ φ₁ φ₂ Φ) (hκ : κ ∈ Ω) (hc : ∀ v, ‖c v‖ ≤ 1) {R : ℂ} (hR : r + r' < R.re) (ξ : Mat (r + r') (r + r') E)
    {ν : Measure (GA (r + r') E)} [IsFiniteMeasure ν] (hν : ν Ωᶜ = 0)
    (hm : (((Measure.haar.prod .haar).prod volume).prod ν).map
      (fun p : (Levi r r' E × Rad r r' E) × _ => levi p.1.1 * radical p.1.2 * p.2) = .haar)
    (hi : Integrable (cf φ Φ R κ ξ) (ν.prod volume)) {f : GA (r + r') E → ℂ} (hf : IsParabolicAutomorphicFunction f) (m : Levi r r' E) :
    act (ker c φ R ξ) f (levi m * κ) = ∫ z, cf φ Φ R κ ξ z * part c φ₁ φ₂ R κ ξ f z m ∂(ν.prod volume) := by
  have hR₁ : r < (R - r').re := by simp; linarith
  have hR₂ : r' < R.re := by have : (0 : ℝ) ≤ r := by positivity
                             linarith
  have hk := ker_ker (by omega) hφ (by exact_mod_cast hR) hc ξ
  have hp : MeasurePreserving (fun p : (Levi r r' E × Rad r r' E) × GA (r + r') E => levi p.1.1 * radical p.1.2 * p.2) _ .haar :=
    ⟨((Constant.measurable_levi.comp measurable_fst.fst).mul (Constant.measurable_radical.comp measurable_fst.snd)).mul measurable_snd, hm⟩
  have hI : Integrable (fun x => ker c φ R ξ (κ⁻¹ * x) * f (levi m * x)) .haar := ActionOperators.int_mul (hk.2.comp_mul_left κ⁻¹) hf.1 _
  have e1 : act (ker c φ R ξ) f (levi m * κ) = ∫ x, ker c φ R ξ (κ⁻¹ * x) * f (levi m * x) ∂.haar := by
    rw [act, ← integral_mul_left_eq_self _ κ⁻¹]
    simp only [mul_assoc, mul_inv_cancel_left]
  have e2 : ∀ (x : Levi r r' E) (t : Rad r r' E) (g : GA (r + r') E), f (levi m * (levi x * radical t * g)) = f (levi (m * x) * g) := fun x t g => by
    rw [← mul_assoc, ← mul_assoc, ← map_mul, Constant.levi_radical, mul_assoc, hf.2.1]
  have hJ := hp.integrable_comp_of_integrable hI
  have hP := (isBoundedMeasurable_part hr hr' h₁ h₂ hR₁ hR₂ hc κ ξ hf.1).comp (u := fun z => (z, m)) (measurable_id.prodMk measurable_const)
  rw [e1, integral_prod _ (hP.int hi), ← hm, integral_map hp.measurable.aemeasurable (hm.symm ▸ hI.aestronglyMeasurable)]
  refine (integral_prod_symm _ hJ).trans (integral_congr_ae ?_)
  filter_upwards [hJ.prod_left_ae, hi.prod_right_ae, show ∀ᵐ g ∂ν, g ∈ Ω from hν] with g hg hcg hgΩ
  refine (integral_prod _ hg).trans ?_
  simp only [Function.comp, e2, integral_mul_const, ker_inner hu hφ h₁ h₂ hΦ hcut hκ hgΩ hc]
  have hF : IsBoundedMeasurable₄ fun x : Levi r r' E => f (levi x * g) := (isBoundedMeasurable_levi_mul hf.1).comp (u := fun x => (g, x)) (measurable_const.prodMk measurable_id)
  simp only [part, two_eq (ker_ker hr h₁ hR₁ hc _) (ker_ker hr' h₂ hR₂ hc _) hF, ← integral_mul_const, ← integral_const_mul]
  rw [integral_integral_swap]
  · simp only [mul_assoc]
  · have hz : Continuous fun p : Levi r r' E × Y (r + r') E => zeta κ ξ (g, p.2) := (continuous_zeta κ ξ).comp (continuous_const.prodMk continuous_snd)
    refine (hF.comp (u := fun p : Levi r r' E × Y (r + r') E => m * p.1)
      ((measurable_fst.fst.const_mul m.1).prodMk (measurable_fst.snd.const_mul m.2))).int ?_
    refine (((int_ker hr h₁ hR₁).mul_prod (int_ker hr' h₂ hR₂)).mul_prod hcg.norm).mono' (Continuous.aestronglyMeasurable ?_) (.of_forall fun p => ?_)
    · exact ((continuous_descentIntegrand hφ hΦ R κ ξ).comp (continuous_const.prodMk continuous_snd)).mul
        ((continuous_ker₂ c h₁ _ (hz.matrix_submatrix _ _) continuous_fst.fst).mul (continuous_ker₂ c h₂ _ (hz.matrix_submatrix _ _) continuous_fst.snd))
    · rw [norm_mul, norm_mul, mul_comm]
      exact mul_le_mul_of_nonneg_right (mul_le_mul (KernelSupportBounds.norm_ker hc _ _ _ _) (KernelSupportBounds.norm_ker hc _ _ _ _) (norm_nonneg _) (norm_nonneg _)) (norm_nonneg _)

end GeneralLinearForms.Arcs.ParabolicDescent
