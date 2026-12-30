import Gln.ArtinConjecture.GaloisFields.TraceFormula.SplitLatticeAverageFubini.IteratedBound
set_option autoImplicit false
set_option maxHeartbeats 800000
open MeasureTheory Matrix Filter Topology
open scoped ENNReal NNReal
noncomputable section
namespace ArtinGaloisProofs.SplitLatticeFubini
set_option linter.unusedSectionVars false

attribute [local instance 2000] LocalCorrespondence.LF.instMeasurableSpaceSubtypeGeneralLinearGroupFinAdicCompletionRingOfIntegersFVMemSubgroupKO
local instance instBorelSpaceSubtypeGeneralLinearGroupFinAdicCompletionRingOfIntegersFVMemSubgroupKO_artinConjecture {x : LocalCorrespondence.LF} {m : ℕ} : BorelSpace (RamanujanSelberg.KO x.v m) := ⟨rfl⟩

variable {x : LocalCorrespondence.LF} (D : LocalCorrespondence.Ms x) {r : ℕ}
variable {Z P : Type} [TopologicalSpace Z] [MeasurableSpace Z] [BorelSpace Z] [SecondCountableTopology Z]
  [TopologicalSpace P] [MeasurableSpace P] [BorelSpace P] [SecondCountableTopology P]
variable (ν : Measure Z) [SFinite ν] (π : Measure P) [SFinite π]
variable (B : Z → x.G r → x.G r → P → ℂ) (W₁ W₂ : x.G r → ℂ) (ψz : Z → ℂ) (c : ℂ)

theorem enorm_le_iteratedBoundIntegrand (hψ1 : ∀ z, ‖ψz z‖ = 1) (z : Z) (μ₁ : Fin r → ℤ) (k₁ : RamanujanSelberg.KO x.v r) (μ₂ : Fin r → ℤ) (k₂ : RamanujanSelberg.KO x.v r) :
    ‖wt x μ₁‖ₑ * ‖wt x μ₂‖ₑ * ‖g3 π B W₁ W₂ ψz c z (ptG D μ₁ k₁) (ptG D μ₂ k₂)‖ₑ ≤ IteratedBoundIntegrand D π B W₁ W₂ c z μ₁ k₁ μ₂ k₂ := by
  unfold g3 IteratedBoundIntegrand
  simp only [val_iwasawaPointUnit]
  have hI : ‖∫ p, B z (ptG D μ₁ k₁) (ptG D μ₂ k₂) p ∂π‖ₑ ≤ ∫⁻ p, ‖B z (ptG D μ₁ k₁) (ptG D μ₂ k₂) p‖ₑ ∂π :=
    enorm_integral_le_lintegral_enorm _
  have ht : 0 < ‖(pt D μ₁ k₁).det‖ * ‖(pt D μ₂ k₂).det‖ :=
    mul_pos (norm_pos_iff.2 (pt_det_ne D μ₁ k₁)) (norm_pos_iff.2 (pt_det_ne D μ₂ k₂))
  have hc : ‖(((‖(pt D μ₁ k₁).det‖ * ‖(pt D μ₂ k₂).det‖ : ℝ) : ℂ) ^ c)‖ₑ =
      ENNReal.ofReal ((‖(pt D μ₁ k₁).det‖ * ‖(pt D μ₂ k₂).det‖) ^ c.re) := by
    rw [← ofReal_norm, Complex.norm_cpow_eq_rpow_re_of_pos ht]
  have hψ : ‖ψz z‖ₑ = 1 := by rw [← ofReal_norm, hψ1 z, ENNReal.ofReal_one]
  have hw : (‖wt x μ₁ * wt x μ₂‖₊ : ℝ≥0∞) = ‖wt x μ₁‖ₑ * ‖wt x μ₂‖ₑ := by
    rw [nnnorm_mul, ENNReal.coe_mul, enorm_eq_nnnorm, enorm_eq_nnnorm]
  simp only [enorm_mul, hc, hψ, one_mul, hw, ← enorm_eq_nnnorm]
  calc ‖wt x μ₁‖ₑ * ‖wt x μ₂‖ₑ * (‖∫ p, B z (ptG D μ₁ k₁) (ptG D μ₂ k₂) p ∂π‖ₑ * ‖W₁ (ptG D μ₁ k₁)‖ₑ *
        ‖W₂ (ptG D μ₂ k₂)‖ₑ * ENNReal.ofReal ((‖(pt D μ₁ k₁).det‖ * ‖(pt D μ₂ k₂).det‖) ^ c.re))
      = ‖wt x μ₁‖ₑ * ‖wt x μ₂‖ₑ * ‖∫ p, B z (ptG D μ₁ k₁) (ptG D μ₂ k₂) p ∂π‖ₑ * ‖W₁ (ptG D μ₁ k₁)‖ₑ *
        ‖W₂ (ptG D μ₂ k₂)‖ₑ * ENNReal.ofReal ((‖(pt D μ₁ k₁).det‖ * ‖(pt D μ₂ k₂).det‖) ^ c.re) := by ring
    _ ≤ _ := by gcongr

section derive
variable (hB : Continuous fun q : Z × x.G r × x.G r × P => B q.1 q.2.1 q.2.2.1 q.2.2.2)
  (hW₁ : Continuous W₁) (hW₂ : Continuous W₂) (hψ : Continuous ψz)

include hB hW₁ hW₂ hψ

theorem measurable_integrand_comp_iwasawaPoint (μ₁ μ₂ : Fin r → ℤ) {T : Type} [MeasurableSpace T]
    {zf : T → Z} {f₁ f₂ : T → RamanujanSelberg.KO x.v r} (hz : Measurable zf) (h₁ : Measurable f₁) (h₂ : Measurable f₂) :
    Measurable fun t => g3 π B W₁ W₂ ψz c (zf t) (ptG D μ₁ (f₁ t)) (ptG D μ₂ (f₂ t)) := by
  unfold g3
  have hm : Measurable fun q : T × P => (zf q.1, f₁ q.1, f₂ q.1, q.2) :=
    (hz.comp measurable_fst).prodMk ((h₁.comp measurable_fst).prodMk ((h₂.comp measurable_fst).prodMk measurable_snd))
  have hO : Measurable fun t => ∫ p, B (zf t) (ptG D μ₁ (f₁ t)) (ptG D μ₂ (f₂ t)) p ∂π :=
    (((meas_B D B hB μ₁ μ₂).comp hm).stronglyMeasurable.integral_prod_right').measurable
  have hw₁ : Measurable fun t => W₁ (ptG D μ₁ (f₁ t)) := (hW₁.comp (continuous_iwasawaPointUnit D μ₁)).measurable.comp h₁
  have hw₂ : Measurable fun t => W₂ (ptG D μ₂ (f₂ t)) := (hW₂.comp (continuous_iwasawaPointUnit D μ₂)).measurable.comp h₂
  have hd : Measurable fun t => (((‖(ptG D μ₁ (f₁ t)).val.det‖ * ‖(ptG D μ₂ (f₂ t)).val.det‖ : ℝ) : ℂ) ^ c) := by
    have c1 : Continuous fun k : RamanujanSelberg.KO x.v r => ‖(ptG D μ₁ k).val.det‖ := (pt_cont D μ₁).matrix_det.norm
    have c2 : Continuous fun k : RamanujanSelberg.KO x.v r => ‖(ptG D μ₂ k).val.det‖ := (pt_cont D μ₂).matrix_det.norm
    exact (Complex.measurable_ofReal.comp ((c1.measurable.comp h₁).mul (c2.measurable.comp h₂))).pow_const c
  exact (hψ.measurable.comp hz).mul (((hO.mul hw₁).mul hw₂).mul hd)

end derive

end ArtinGaloisProofs.SplitLatticeFubini
