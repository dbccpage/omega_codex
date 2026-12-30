import Gln.AutomorphicForms.GeneralLinear.Proofs.JacquetFunctionals.Intertwining.AnnulusDerivativeBounds

open Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology SchwartzMap

noncomputable section
namespace GeneralLinearForms.Proofs₂.IntertwiningAnnulusIntegral
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.ArchimedeanWhittaker GeneralLinearForms.ArchimedeanWhittakerIntegrals GeneralLinearForms.JacquetFunctionals GeneralLinearForms.Proofs₂.SmoothFunctionsOfMatrixEntries GeneralLinearForms.Proofs₂.CellWordDerivatives

variable {𝕜 : Type} [RCLike 𝕜] {n : ℕ}

theorem zero_le_ss (v : 𝕜 × 𝕜) : 0 ≤ ss v := by unfold ss; positivity

theorem annulusCutoff_radial (ρ : ℝ → ℝ) (h1 : ContDiff ℝ tp ρ) (h2 : ∀ r, ρ r ≠ 0 → 1 / 2 ≤ r ∧ r ≤ 2) : IsSmoothAnnulusCutoff (fun v : 𝕜 × 𝕜 => (ρ √(ss v) : ℂ)) := by
  have sup : ∀ v : 𝕜 × 𝕜, ρ √(ss v) ≠ 0 → 1 / 4 ≤ ss v ∧ ss v ≤ 4 := fun v hv => by
    obtain ⟨a, b⟩ := h2 _ hv
    have e := Real.sq_sqrt (zero_le_ss v)
    constructor <;> nlinarith [Real.sqrt_nonneg (ss v)]
  refine ⟨?_, fun v hv => sup v (by
    intro h0
    exact hv (by show ((ρ √(ss v) : ℝ) : ℂ) = 0; rw [h0]; rfl))⟩
  suffices h : ContDiff ℝ tp (fun v : 𝕜 × 𝕜 => ρ √(ss v)) from Complex.ofRealCLM.contDiff.comp h
  refine contDiff_iff_contDiffAt.2 fun v => ?_
  by_cases hv : ss v = 0
  · refine (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq ?_
    have : ∀ᶠ w in 𝓝 v, ss w < 1 / 4 := (contDiff_sumSq.continuous.tendsto v).eventually (gt_mem_nhds (by rw [hv]; norm_num))
    filter_upwards [this] with w hw
    by_contra h
    linarith [(sup w h).1]
  · exact h1.contDiffAt.comp v ((Real.contDiffAt_sqrt hv).comp v contDiff_sumSq.contDiffAt)

theorem main : St_k1 → LieDerivativeRules → ChainRuleAlongCurve → InducedSpaceStability → St_k2 → SmoothNormPolynomialGrowth → St_psi := by
  intro _ k1b _ k1d _ k3 𝕜 _ _ _ μ n _ p q ρ hμ hq hρ
  have := hμ
  have := FiniteDimensional.proper_rclike 𝕜 𝕜
  have hpq : p ≠ q := by intro h; rw [h] at hq; omega
  have hc := annulusCutoff_radial (𝕜 := 𝕜) ρ hρ.1 hρ.2.1
  have e : ∀ f : GL (Fin n) 𝕜 → ℂ, rankOneRadialIntegral μ p q ρ f = FibreIntegral₃ μ (fun v => (ρ √(ss v) : ℂ) * hv p q f v) := fun f => by
    funext t
    unfold rankOneRadialIntegral FibreIntegral₃
    refine integral_congr_ae (Eventually.of_forall fun y => ?_)
    simp only [hv, ss]
    ring
  constructor
  · intro f hf
    rw [e f]
    have hT := annulusCutoff_mul_of_smooth hpq hc hf
    refine ⟨⟨contDiff_fibreIntegral μ hT, ?_⟩, fun t ht => Ps_zero μ hT t ht⟩
    refine HasCompactSupport.intro (isCompact_closedBall (0 : 𝕜) 2) fun t ht => Ps_zero μ hT t ?_
    rw [mem_closedBall_zero_iff, not_le] at ht
    exact ht
  · intro L R K
    choose Cs cs0 hCs using fun j : ℕ => bound μ k1b k1d k3 hpq L R j _ hc
    refine ⟨∑ j ∈ Finset.range (K + 1), Cs j, fun M hM f hf B hB j hj t => ?_⟩
    rw [e f]
    have hBj : PBk j f B := fun w hw x hx => hB w (by omega) x hx
    refine le_trans (hCs j M hM f hf B hBj t) (mul_le_mul_of_nonneg_right ?_ (nonneg_of_derivBound₂ hB))
    exact Finset.single_le_sum (f := Cs) (fun i _ => cs0 i) (Finset.mem_range.2 (by omega))

end GeneralLinearForms.Proofs₂.IntertwiningAnnulusIntegral
