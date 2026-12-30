import Gln.AutomorphicForms.GeneralLinear.Proofs.GodementJacquet.RealCalculus.OneParameterDerivative

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.GodementJacquet.IntegrationByPartsRealGL
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ReductionTheory

variable {k : Type} [Field k] [NumberField k] {n : ℕ}

theorem integrable_of_continuous_of_norm_le (μ : Measure (G k n)) [IsFiniteMeasure μ] {f : G k n → ℂ} (c : Continuous f) {B : ℝ}
    (b : ∀ g, ‖f g‖ ≤ B) : Integrable f μ :=
  Integrable.of_bound c.aestronglyMeasurable B (Eventually.of_forall b)

theorem prod_bd {a b : ℂ} {A B : ℝ} (ha : ‖a‖ ≤ A) (hb : ‖b‖ ≤ B) : ‖a * conj b‖ ≤ A * B := by
  rw [norm_mul, RCLike.norm_conj]
  exact mul_le_mul ha hb (norm_nonneg _) ((norm_nonneg _).trans ha)

theorem part2 [AdeleTopologyProperties k] (h1 : ConverseTheoremPreliminaries.St_r1) (hsl : ConverseTheoremPreliminaries.SliceMeasureIntegration) (hsa : ConverseTheoremPreliminaries.ConvolutionPairingAdjoint) (hn : 0 < n) {j : GL (Fin n) ℝ →* G k n}
    {u w : G k n → ℂ} (hu : HasBoundedAutomorphicDerivatives j u) (hw : HasBoundedAutomorphicDerivatives j w) (p : Fin n × Fin n) :
    ip (wj j [p] u) w = -ip u (wj j [p] w) := by
  obtain ⟨a, b⟩ := p
  have := (hsl k n hn).1
  obtain ⟨cu, ⟨Bu, hBu⟩, qu, zu⟩ : IsBoundedAutomorphicScalarFixed u := by have := hu.2 []; rwa [wordDerivative_nil] at this
  obtain ⟨cw, ⟨Bw, hBw⟩, qw, zw⟩ : IsBoundedAutomorphicScalarFixed w := by have := hw.2 []; rwa [wordDerivative_nil] at this
  obtain ⟨cU, ⟨BU, hBU⟩, -, -⟩ := hu.2 [(a, b)]
  obtain ⟨cW, ⟨BW, hBW⟩, -, -⟩ := hw.2 [(a, b)]
  set U := wj j [(a, b)] u with hU
  set W := wj j [(a, b)] w with hW
  let F : ℝ → G k n → ℂ := fun t g => u (g * j (elementaryOneParameter a b t)) * conj (w (g * j (elementaryOneParameter a b t)))
  let F' : ℝ → G k n → ℂ := fun t g => (cc a b t : ℂ) * U (g * j (elementaryOneParameter a b t)) * conj (w (g * j (elementaryOneParameter a b t))) +
    u (g * j (elementaryOneParameter a b t)) * conj ((cc a b t : ℂ) * W (g * j (elementaryOneParameter a b t)))
  have ctr : ∀ {f : G k n → ℂ}, Continuous f → ∀ y : G k n, Continuous fun g => f (g * y) :=
    fun hf y => hf.comp (continuous_id.mul continuous_const)
  have cF : ∀ t, Continuous (F t) := fun t => (ctr cu _).mul (continuous_conj.comp (ctr cw _))
  have cF' : ∀ t, Continuous (F' t) := fun t =>
    ((continuous_const.mul (ctr cU _)).mul (continuous_conj.comp (ctr cw _))).add
      ((ctr cu _).mul (continuous_conj.comp (continuous_const.mul (ctr cW _))))
  let φ : AdelicBoundedContinuous k n := BoundedContinuousFunction.ofNormedAddCommGroup (fun g => conj (w g)) (continuous_conj.comp cw) Bw
    (fun g => by rw [RCLike.norm_conj]; exact hBw g)
  have hconst : ∀ t, ∫ g, F t g ∂mu0 k n = ∫ g, F 0 g ∂mu0 k n := by
    have h := (hsa k n u φ hn cu qu zu (integrable_of_continuous_of_norm_le _ cu hBu)
      (fun γ g hγ => by show conj (w _) = conj (w _); rw [qw γ g hγ])
      (fun x g => by show conj (w _) = conj (w _); rw [zw x g])).1
    intro t
    exact (h (j (elementaryOneParameter a b t))).trans (h (j (elementaryOneParameter a b 0))).symm
  have hd := hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := mu0 k n) (F := F) (F' := F') (x₀ := (0 : ℝ))
    (s := Metric.ball 0 (1 / 2)) (bound := fun _ => 2 * BU * Bw + Bu * (2 * BW))
    (Metric.ball_mem_nhds _ (by norm_num))
    (Eventually.of_forall fun t => (cF t).aestronglyMeasurable)
    (integrable_of_continuous_of_norm_le _ (cF 0) (fun g => prod_bd (hBu _) (hBw _)))
    (cF' 0).aestronglyMeasurable
    (Eventually.of_forall fun g t ht => by
      have ht' : |t| < 1 / 2 := by simpa [Real.norm_eq_abs] using ht
      have hc : ‖(cc a b t : ℂ)‖ ≤ 2 := by rw [Complex.norm_real]; exact cc_bd ht'
      have m : ∀ {x : ℂ} {X : ℝ}, ‖x‖ ≤ X → ‖(cc a b t : ℂ) * x‖ ≤ 2 * X := fun hx => by
        rw [norm_mul]; exact mul_le_mul hc hx (norm_nonneg _) (by norm_num)
      exact (norm_add_le _ _).trans (add_le_add (prod_bd (m (hBU _)) (hBw _)) (prod_bd (hBu _) (m (hBW _)))))
    (integrable_const _)
    (Eventually.of_forall fun g t ht => by
      have ht' : |t| < 1 := by
        have : |t| < 1 / 2 := by simpa [Real.norm_eq_abs] using ht
        linarith
      have d1 := der h1 (smo_comp_mul_of_smoothAt hu.1 g) a b ht'
      have d2 := der h1 (smo_comp_mul_of_smoothAt hw.1 g) a b ht'
      rw [← wj_apply_mul_eq_wd] at d1 d2
      exact d1.mul d2.star)
  have h0 : ∫ g, F' 0 g ∂mu0 k n = 0 := by
    have hc : HasDerivAt (fun t => ∫ g, F t g ∂mu0 k n) 0 0 := by
      rw [funext hconst]; exact hasDerivAt_const _ _
    exact hd.2.unique hc
  have e : F' 0 = fun g => U g * conj (w g) + u g * conj (W g) := by
    funext g
    simp only [F', zz_apply_zero_eq_one, cc_zero, map_one, mul_one, ofReal_one, one_mul]
  have i1 : Integrable (fun g => U g * conj (w g)) (mu0 k n) :=
    integrable_of_continuous_of_norm_le _ (cU.mul (continuous_conj.comp cw)) (fun g => prod_bd (hBU g) (hBw g))
  have i2 : Integrable (fun g => u g * conj (W g)) (mu0 k n) :=
    integrable_of_continuous_of_norm_le _ (cu.mul (continuous_conj.comp cW)) (fun g => prod_bd (hBu g) (hBW g))
  rw [e] at h0
  have h2 := (integral_add i1 i2).symm.trans h0
  exact eq_neg_of_add_eq_zero_left h2

theorem main : ConverseTheoremPreliminaries.St_r1 → ConverseTheoremPreliminaries.SliceMeasureIntegration → ConverseTheoremPreliminaries.ConvolutionPairingAdjoint → RealPlaceIntegrationByParts := by
  intro h1 hsl hsa k _ _ _ _ n τ e u w hn hu
  exact ⟨fun p => part1 h1 hu p, fun hw p => part2 h1 hsl hsa hn hu hw p⟩

end GeneralLinearForms.GodementJacquet.IntegrationByPartsRealGL
