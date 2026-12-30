import Gln.AutomorphicForms.GeneralLinear.Proofs.GodementJacquet.ZetaConvergence.TranslateBound

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.GodementJacquet.ZetaModerateGrowth
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ReductionTheory GeneralLinearForms.GodementJacquet

section
variable {K : Type} [NormedField K] [ProperSpace K] [MeasurableSpace K] [BorelSpace K] {μ : Measure K}
  {Kp : ∀ n, Subgroup (GL (Fin n) K)} {Ts : ∀ n, Set (Mx n K → ℂ)} {m : ℕ}

variable (μ Ts) in
def ZetaIntegrandIntegrable₂ (m p : ℕ) (σ₀ : ℝ) : Prop := ∀ f : GL (Fin m) K → ℂ, Continuous f → ∀ A : ℝ, (∀ u, ‖f u‖ ≤ A * sz u ^ p) →
  ∀ Ψ ∈ Ts m, ∀ s : ℂ, σ₀ ≤ s.re - (m + 1) / 2 → Integrable (fun x => ex0 f x * (Ψ x * ZetaCutoffLimit.ew m s x)) (muM μ m m)

theorem ip (hzi : ZetaIntegrandIntegrable) (hL : Lc μ Kp Ts) (p : ℕ) : ∃ σ₀, ZetaIntegrandIntegrable₂ μ Ts m p σ₀ := by
  obtain ⟨σ₀, h⟩ := ZetaCutoffLimit.int_main (n := m) hzi hL p
  refine ⟨σ₀, fun f hf A hA Ψ hΨ s hs => ?_⟩
  have := h f A hf hA Ψ hΨ (fun _ => 1) measurable_const (fun _ => by simp) s hs
  exact this.congr (Eventually.of_forall fun x => by simp only [one_mul])

theorem integrable_sz_pow_mul_ew {p : ℕ} {σ₀ : ℝ} (h : ZetaIntegrandIntegrable₂ μ Ts m p σ₀) {Ψ} (hΨ : Ψ ∈ Ts m) {s : ℂ} (hs : σ₀ ≤ s.re - (m + 1) / 2) :
    Integrable (fun x => ex0 (fun y => ((sz y : ℝ) : ℂ) ^ p) x * (Ψ x * ZetaCutoffLimit.ew m s x)) (muM μ m m) :=
  h _ (ZetaIntegrability.cont_sz p) 1 (fun u => by rw [norm_pow, Complex.norm_real, Real.norm_of_nonneg (sz_nn u), one_mul]) Ψ hΨ s hs

end

section
variable {k : Type} [Field k] [NumberField k] [AdeleTopologyProperties k] {K : Type} [NormedField K] [ProperSpace K] [MeasurableSpace K] [BorelSpace K]
  {μ : Measure K} {m n : ℕ}

theorem continuous_Zj (ht : AdelicHeightRules k n) {j : GL (Fin m) K →* G k n} (hjc : Continuous j) {φ : Mx m K → ℂ} (hφm : Measurable φ) {p : ℕ}
    (hG0 : Integrable (fun x => ex0 (fun y => ((sz y : ℝ) : ℂ) ^ p) x * φ x) (muM μ m m)) {r : ℕ} {Φ : G k n → ℂ}
    (hΦc : Continuous Φ) {B : ℝ} (hB0 : 0 ≤ B) (hB : ∀ g u, ‖Φ (g * j u)‖ ≤ B * hh g ^ r * sz u ^ p) :
    Continuous (ZetaCutoffLimit.EmbeddedMatrixConvolution μ j Φ φ) := by
  rw [continuous_iff_continuousAt]
  intro g0
  have hn : {g : G k n | hh g < hh g0 + 1} ∈ 𝓝 g0 := (isOpen_lt ht.cont continuous_const).mem_nhds (show hh g0 < hh g0 + 1 from lt_add_one _)
  show ContinuousAt (fun g => ∫ x, ex0 (fun y => Φ (g * j y)) x * φ x ∂muM μ m m) g0
  apply continuousAt_of_dominated (bound := fun x => B * (hh g0 + 1) ^ r * ‖ex0 (fun y => ((sz y : ℝ) : ℂ) ^ p) x * φ x‖)
  · exact Eventually.of_forall fun g => ((ZetaIntegrability.measurable_ex0 _ (hΦc.comp (continuous_const.mul hjc))).mul hφm).aestronglyMeasurable
  · filter_upwards [hn] with g hg
    refine Eventually.of_forall fun x => le_trans (pt _ _ p (hB g) φ x) (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (le_trans zero_le_one (ht.one g).1) (le_of_lt hg) r) hB0) (norm_nonneg _))
  · exact hG0.norm.const_mul _
  · refine Eventually.of_forall fun x => ?_
    by_cases h : IsUnit (of x)
    · simp only [ex0, dif_pos h]
      exact ((hΦc.comp (continuous_id.mul continuous_const)).mul continuous_const).continuousAt
    · simp only [ex0, dif_neg h, zero_mul]
      exact continuousAt_const

theorem norm_Zj_le {j : GL (Fin m) K →* G k n} {φ : Mx m K → ℂ} {p : ℕ}
    (hG0 : Integrable (fun x => ex0 (fun y => ((sz y : ℝ) : ℂ) ^ p) x * φ x) (muM μ m m)) {r : ℕ} {Φ : G k n → ℂ}
    {B : ℝ} (hB : ∀ g u, ‖Φ (g * j u)‖ ≤ B * hh g ^ r * sz u ^ p) (g : G k n) :
    ‖ZetaCutoffLimit.EmbeddedMatrixConvolution μ j Φ φ g‖ ≤ (B * ∫ x, ‖ex0 (fun y => ((sz y : ℝ) : ℂ) ^ p) x * φ x‖ ∂muM μ m m) * hh g ^ r := by
  calc ‖ZetaCutoffLimit.EmbeddedMatrixConvolution μ j Φ φ g‖ ≤ ∫ x, B * hh g ^ r * ‖ex0 (fun y => ((sz y : ℝ) : ℂ) ^ p) x * φ x‖ ∂muM μ m m :=
        norm_integral_le_of_norm_le (hG0.norm.const_mul _) (Eventually.of_forall fun x => pt _ _ p (hB g) φ x)
    _ = _ := by rw [integral_const_mul]; ring

theorem Zj_smul_add {j : GL (Fin m) K →* G k n} {φ : Mx m K → ℂ} {Φ Φ' : G k n → ℂ} (c : ℂ)
    (h1 : ∀ g, Integrable (fun x => ex0 (fun y => Φ (g * j y)) x * φ x) (muM μ m m))
    (h2 : ∀ g, Integrable (fun x => ex0 (fun y => Φ' (g * j y)) x * φ x) (muM μ m m)) :
    ZetaCutoffLimit.EmbeddedMatrixConvolution μ j (c • Φ + Φ') φ = c • ZetaCutoffLimit.EmbeddedMatrixConvolution μ j Φ φ + ZetaCutoffLimit.EmbeddedMatrixConvolution μ j Φ' φ := by
  funext g
  simp only [ZetaCutoffLimit.EmbeddedMatrixConvolution, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  rw [← integral_const_mul, ← integral_add ((h1 g).const_mul c) (h2 g)]
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  simp only [ex0]
  split_ifs <;> ring

end

end GeneralLinearForms.GodementJacquet.ZetaModerateGrowth
