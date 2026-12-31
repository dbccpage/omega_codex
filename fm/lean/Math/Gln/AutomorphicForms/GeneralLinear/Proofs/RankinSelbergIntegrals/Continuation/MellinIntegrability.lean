import Gln.AutomorphicForms.GeneralLinear.RankinSelbergIntegrals.Integrals

open MeasureTheory Complex Filter Topology Set

noncomputable section
namespace GeneralLinearForms.Proofs₂.RankinSelbergMellinTransform

theorem geo (σ : ℝ) (hσ : 0 < σ) : (1 - Real.exp (-σ))⁻¹ ≤ 1 + 1 / σ := by
  have hr0 : 0 < Real.exp (-σ) := Real.exp_pos _
  have hr1 : Real.exp (-σ) < 1 := (by rw [← Real.exp_zero]; exact Real.exp_lt_exp.mpr (by linarith))
  have hr : Real.exp (-σ) * (σ + 1) ≤ 1 := by
    have := mul_le_mul_of_nonneg_left (Real.add_one_le_exp σ) hr0.le
    rwa [← Real.exp_add, neg_add_cancel, Real.exp_zero] at this
  rw [inv_eq_one_div, div_le_iff₀ (by linarith), show 1 + 1 / σ = (σ + 1) / σ by rw [add_div, div_self hσ.ne'],
    div_mul_eq_mul_div, le_div_iff₀ hσ]
  nlinarith

theorem tail (σ a x : ℝ) (hσ : 0 < σ) (hx : x < 0) (ha : σ / 2 ≤ a) :
    Real.exp (a * x) * |x| ≤ 4 / σ * Real.exp (σ / 4 * x) := by
  have h1 : Real.exp (a * x) ≤ Real.exp (σ / 4 * x) * Real.exp (σ / 4 * x) := by
    rw [← Real.exp_add]; apply Real.exp_le_exp.mpr; nlinarith
  have h2 : Real.exp (σ / 4 * x) * |x| ≤ 4 / σ := by
    rw [abs_of_neg hx]
    have h3 := Real.add_one_le_exp (-(σ / 4 * x))
    have e : Real.exp (σ / 4 * x) * Real.exp (-(σ / 4 * x)) = 1 := by rw [← Real.exp_add]; simp
    have hE := Real.exp_pos (σ / 4 * x)
    rw [le_div_iff₀ hσ]
    nlinarith [mul_le_mul_of_nonneg_left h3 hE.le]
  calc Real.exp (a * x) * |x| ≤ Real.exp (σ / 4 * x) * Real.exp (σ / 4 * x) * |x| := by gcongr
    _ = Real.exp (σ / 4 * x) * (Real.exp (σ / 4 * x) * |x|) := by ring
    _ ≤ Real.exp (σ / 4 * x) * (4 / σ) := by gcongr
    _ = 4 / σ * Real.exp (σ / 4 * x) := by ring

variable {X : Type} [MeasurableSpace X] {μ : Measure X} {F : X → ℂ} {l : X → ℝ} {K : ℝ}

theorem lint (hl : Measurable l) (hF : AEStronglyMeasurable F μ) (hK : 0 ≤ K)
    (hI : ∀ x : ℝ, x + 1 ≤ 0 → ∫⁻ g in {g | l g ∈ Set.Icc x (x + 1)}, ‖F g‖ₑ ∂μ ≤ ENNReal.ofReal K)
    (σ : ℝ) (hσ : 0 < σ) :
    ∫⁻ g in {g | l g < 0}, ‖F g‖ₑ * ENNReal.ofReal (Real.exp (σ * l g)) ∂μ ≤ ENNReal.ofReal (K * (1 + 1 / σ)) := by
  set r := Real.exp (-σ) with hr_def
  have hr0 : 0 ≤ r := (Real.exp_pos _).le
  have hr1 : r < 1 := (by rw [← Real.exp_zero]; exact Real.exp_lt_exp.mpr (by linarith))
  let A : ℕ → Set X := fun j => {g | l g ∈ Set.Icc (-(j : ℝ) - 1) (-(j : ℝ) - 1 + 1)}
  have hA : ∀ j, MeasurableSet (A j) := fun j => hl measurableSet_Icc
  have hcov : {g | l g < 0} ⊆ ⋃ j, A j := by
    intro g hg
    have hg' : l g < 0 := hg
    refine Set.mem_iUnion.mpr ⟨⌊-l g⌋₊, ?_⟩
    have h1 := Nat.floor_le (show 0 ≤ -l g by linarith)
    have h2 := Nat.lt_floor_add_one (-l g)
    show l g ∈ Set.Icc _ _
    constructor <;> linarith
  have exists_opens_agree_mem : ∀ j : ℕ, ∫⁻ g in A j, ‖F g‖ₑ * ENNReal.ofReal (Real.exp (σ * l g)) ∂μ ≤
      ENNReal.ofReal (K * r ^ j) := by
    intro j
    calc ∫⁻ g in A j, ‖F g‖ₑ * ENNReal.ofReal (Real.exp (σ * l g)) ∂μ
        ≤ ∫⁻ g in A j, ‖F g‖ₑ * ENNReal.ofReal (r ^ j) ∂μ := by
          refine lintegral_mono_ae ((ae_restrict_iff' (hA j)).mpr (Eventually.of_forall fun g hg => ?_))
          gcongr
          rw [hr_def, ← Real.exp_nat_mul]
          apply Real.exp_le_exp.mpr
          have := hg.2; nlinarith
      _ = (∫⁻ g in A j, ‖F g‖ₑ ∂μ) * ENNReal.ofReal (r ^ j) := lintegral_mul_const'' _ hF.enorm.restrict
      _ ≤ ENNReal.ofReal K * ENNReal.ofReal (r ^ j) := by gcongr; exact hI _ (by linarith)
      _ = ENNReal.ofReal (K * r ^ j) := (ENNReal.ofReal_mul hK).symm
  have hsum : Summable fun j : ℕ => K * r ^ j := (summable_geometric_of_lt_one hr0 hr1).mul_left K
  calc _ ≤ ∫⁻ g in ⋃ j, A j, ‖F g‖ₑ * ENNReal.ofReal (Real.exp (σ * l g)) ∂μ := lintegral_mono_set hcov
    _ ≤ ∑' j, ∫⁻ g in A j, ‖F g‖ₑ * ENNReal.ofReal (Real.exp (σ * l g)) ∂μ := lintegral_iUnion_le _ _
    _ ≤ ∑' j, ENNReal.ofReal (K * r ^ j) := ENNReal.tsum_le_tsum exists_opens_agree_mem
    _ = ENNReal.ofReal (∑' j, K * r ^ j) := (ENNReal.ofReal_tsum_of_nonneg (fun j => by positivity) hsum).symm
    _ ≤ ENNReal.ofReal (K * (1 + 1 / σ)) := by
        apply ENNReal.ofReal_le_ofReal
        rw [tsum_mul_left, tsum_geometric_of_lt_one hr0 hr1]
        exact mul_le_mul_of_nonneg_left (geo σ hσ) hK

theorem norm_pt (g : X) (s : ℂ) :
    ‖F g * cexp (s * l g)‖ₑ = ‖F g‖ₑ * ENNReal.ofReal (Real.exp (s.re * l g)) := by
  rw [enorm_mul]; congr 1
  rw [← ofReal_norm, Complex.norm_exp]
  simp [Complex.mul_re]

theorem integ (hl : Measurable l) (hF : AEStronglyMeasurable F μ) (hK : 0 ≤ K)
    (hI : ∀ x : ℝ, x + 1 ≤ 0 → ∫⁻ g in {g | l g ∈ Set.Icc x (x + 1)}, ‖F g‖ₑ ∂μ ≤ ENNReal.ofReal K)
    (s : ℂ) (hs : 0 < s.re) : IntegrableOn (fun g => F g * cexp (s * l g)) {g | l g < 0} μ ∧
      ‖∫ g in {g | l g < 0}, F g * cexp (s * l g) ∂μ‖ ≤ K * (1 + 1 / s.re) := by
  have hL := lint hl hF hK hI s.re hs
  have hm : AEStronglyMeasurable (fun g => F g * cexp (s * l g)) (μ.restrict {g | l g < 0}) :=
    hF.restrict.mul (by fun_prop : Measurable fun g => cexp (s * (l g : ℂ))).aestronglyMeasurable
  have heq : ∫⁻ g in {g | l g < 0}, ‖F g * cexp (s * l g)‖ₑ ∂μ =
      ∫⁻ g in {g | l g < 0}, ‖F g‖ₑ * ENNReal.ofReal (Real.exp (s.re * l g)) ∂μ :=
    lintegral_congr fun g => norm_pt g s
  refine ⟨⟨hm, hasFiniteIntegral_iff_enorm.mpr (by rw [heq]; exact hL.trans_lt ENNReal.ofReal_lt_top)⟩, ?_⟩
  refine (norm_integral_le_lintegral_norm _).trans
    (ENNReal.toReal_le_of_le_ofReal (mul_nonneg hK (add_pos one_pos (one_div_pos.mpr hs)).le) ?_)
  simp_rw [ofReal_norm]
  rw [heq]; exact hL

end GeneralLinearForms.Proofs₂.RankinSelbergMellinTransform
