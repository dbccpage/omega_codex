import Gln.AutomorphicForms.GeneralLinear.Proofs.GodementJacquet.ZetaConvergence.IntegrandBound

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.GodementJacquet.ZetaModerateGrowth
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ReductionTheory GeneralLinearForms.GodementJacquet

section
variable {k : Type} [Field k] [NumberField k] [AdeleTopologyProperties k] {K : Type} [NormedField K] [ProperSpace K] [MeasurableSpace K] [BorelSpace K]
  {μ : Measure K} [SigmaFinite μ] {m n : ℕ}

theorem swap_gen {X : Type} [TopologicalSpace X] [SecondCountableTopology X] [mX : MeasurableSpace X] [bX : BorelSpace X]
    (ρ : Measure X) [IsFiniteMeasure ρ] {j : GL (Fin m) K →* G k n} (hjc : Continuous j)
    {φ : Mx m K → ℂ} (hφm : Measurable φ) {p : ℕ}
    (hG0 : Integrable (fun x => ex0 (fun y => ((sz y : ℝ) : ℂ) ^ p) x * φ x) (muM μ m m)) {r : ℕ} {Φ : G k n → ℂ}
    (hΦc : Continuous Φ) {B : ℝ} (hB : ∀ g u, ‖Φ (g * j u)‖ ≤ B * hh g ^ r * sz u ^ p)
    (hI : ∀ g, Integrable (fun x => ex0 (fun y => Φ (g * j y)) x * φ x) (muM μ m m))
    (w : X → G k n) (hw : Continuous w) (hwI : Integrable (fun x => hh (w x) ^ r) ρ) :
    ∫ x, ZetaCutoffLimit.EmbeddedMatrixConvolution μ j Φ φ (w x) ∂ρ = ∫ y, ∫ x, ex0 (fun u => Φ (w x * j u)) y * φ y ∂ρ ∂muM μ m m := by
  have : SigmaFinite (muM μ m m) :=
    inferInstanceAs (SigmaFinite (Measure.pi fun _ : Fin m => Measure.pi fun _ : Fin m => μ))
  let f : X → Mx m K → ℂ := fun x y => ex0 (fun u => Φ (w x * j u)) y * φ y
  have hF : Continuous (Function.uncurry fun (x : X) (u : GL (Fin m) K) => Φ (w x * j u)) :=
    hΦc.comp ((hw.comp continuous_fst).mul (hjc.comp continuous_snd))
  have hmeas : AEStronglyMeasurable (Function.uncurry f) (ρ.prod (muM μ m m)) :=
    ((meas2 _ hF).mul (hφm.comp measurable_snd)).aestronglyMeasurable
  have hint : Integrable (Function.uncurry f) (ρ.prod (muM μ m m)) := by
    rw [integrable_prod_iff hmeas]
    refine ⟨Eventually.of_forall fun x => hI (w x), ?_⟩
    refine (hwI.mul_const (B * ∫ y, ‖ex0 (fun y => ((sz y : ℝ) : ℂ) ^ p) y * φ y‖ ∂muM μ m m)).mono'
      hmeas.norm.integral_prod_right' (Eventually.of_forall fun x => ?_)
    rw [Real.norm_of_nonneg (integral_nonneg fun _ => norm_nonneg _)]
    calc ∫ y, ‖Function.uncurry f (x, y)‖ ∂muM μ m m
        ≤ ∫ y, B * hh (w x) ^ r * ‖ex0 (fun y => ((sz y : ℝ) : ℂ) ^ p) y * φ y‖ ∂muM μ m m :=
          integral_mono (hI (w x)).norm (hG0.norm.const_mul _) (fun y => pt _ _ p (hB (w x)) φ y)
      _ = _ := by rw [integral_const_mul]; ring
  exact integral_integral_swap hint

theorem ct_Zj_comm {i : ℕ} (V : AdelicAverageProperties k (Blk n i)) (ht : AdelicHeightRules k n) {j : GL (Fin m) K →* G k n} (hjc : Continuous j)
    {φ : Mx m K → ℂ} (hφm : Measurable φ) {p : ℕ}
    (hG0 : Integrable (fun x => ex0 (fun y => ((sz y : ℝ) : ℂ) ^ p) x * φ x) (muM μ m m)) {r : ℕ} {Φ : G k n → ℂ}
    (hΦc : Continuous Φ) {B : ℝ} (hB : ∀ g u, ‖Φ (g * j u)‖ ≤ B * hh g ^ r * sz u ^ p)
    (hI : ∀ g, Integrable (fun x => ex0 (fun y => Φ (g * j y)) x * φ x) (muM μ m m)) :
    GodementJacquet.ct i (ZetaCutoffLimit.EmbeddedMatrixConvolution μ j Φ φ) = ZetaCutoffLimit.EmbeddedMatrixConvolution μ j (GodementJacquet.ct i Φ) φ := by
  have hP := V.prob
  funext g
  have hcont : Continuous fun x : Blk n i → Ad k => ((hh (uni x * g) ^ r : ℝ) : ℂ) :=
    Complex.continuous_ofReal.comp ((ht.cont.comp (cont_uni.mul continuous_const)).pow r)
  have hh_int := (V.int _ hcont).re
  have e := swap_gen (mX := MeasurableSpace.pi) ((muP k (Blk n i)).restrict (Set.univ.pi fun _ : Blk n i => D0 k))
    hjc hφm hG0 hΦc hB hI (fun x => uni x * g) (cont_uni.mul continuous_const) hh_int
  refine e.trans ?_
  unfold ZetaCutoffLimit.EmbeddedMatrixConvolution
  refine integral_congr_ae (Eventually.of_forall fun y => ?_)
  simp only [ex0, GodementJacquet.ct, RankinSelbergDefinitions.avg]
  split_ifs with h
  · rw [← integral_mul_const]
    simp only [mul_assoc]
  · simp

end

end GeneralLinearForms.GodementJacquet.ZetaModerateGrowth
