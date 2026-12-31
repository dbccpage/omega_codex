import Gln.ArtinConjecture.GaloisFields.TraceFormula.SplitLatticeAverageFubini.PointwiseBound
set_option autoImplicit false
set_option maxHeartbeats 800000
open MeasureTheory Matrix Filter Topology
open scoped ENNReal NNReal
noncomputable section
namespace ArtinGaloisProofs.SplitLatticeFubini
set_option linter.unusedSectionVars false

attribute [local instance 2000] LocalCorrespondence.LF.instMeasurableSpaceSubtypeGeneralLinearGroupFinAdicCompletionRingOfIntegersFVMemSubgroupKO
local instance instBorelSpaceSubtypeGeneralLinearGroupFinAdicCompletionRingOfIntegersFVMemSubgroupKO_artinConjecture_1 {x : LocalCorrespondence.LF} {m : ℕ} : BorelSpace (RamanujanSelberg.KO x.v m) := ⟨rfl⟩

variable {x : LocalCorrespondence.LF} (D : LocalCorrespondence.Ms x) {r : ℕ}
variable {Z P : Type} [TopologicalSpace Z] [MeasurableSpace Z] [BorelSpace Z] [SecondCountableTopology Z]
  [TopologicalSpace P] [MeasurableSpace P] [BorelSpace P] [SecondCountableTopology P]
variable (ν : Measure Z) [SFinite ν] (π : Measure P) [SFinite π]
variable (B : Z → x.G r → x.G r → P → ℂ) (W₁ W₂ : x.G r → ℂ) (ψz : Z → ℂ) (c : ℂ)

theorem enorm_mul_cancel {a b C : ℝ≥0∞} (ha : a ≠ 0) (h : a * b ≤ C) (hC : C < ⊤) : b < ⊤ := by
  rcases ENNReal.mul_lt_top_iff.1 (lt_of_le_of_lt h hC) with ⟨-, h'⟩ | h' | h'
  · exact h'
  · exact absurd h' ha
  · rw [h']; exact ENNReal.zero_lt_top

theorem wt_enorm_ne (μ : Fin r → ℤ) : ‖wt x μ‖ₑ ≠ 0 := enorm_ne_zero.2 (wt_ne μ)

section derive
variable (hB : Continuous fun q : Z × x.G r × x.G r × P => B q.1 q.2.1 q.2.2.1 q.2.2.2)
  (hW₁ : Continuous W₁) (hW₂ : Continuous W₂) (hψ : Continuous ψz)

include hB hW₁ hW₂ hψ

theorem H3g (hψ1 : ∀ z, ‖ψz z‖ = 1)
    (hN : ∫⁻ z, ∑' μ₁, ∑' μ₂, ∫⁻ k₁, ∫⁻ k₂, IteratedBoundIntegrand D π B W₁ W₂ c z μ₁ k₁ μ₂ k₂ ∂D.dk r ∂D.dk r ∂ν < ⊤) (μ₁ : Fin r → ℤ) :
    ∀ᵐ k₁ ∂D.dk r, IwasawaIntegrable D ν (fun z a₂ => g3 π B W₁ W₂ ψz c z (ptG D μ₁ k₁) a₂) := by
  have := sFinite_dk D r
  have mZK : ∀ μ₂ : Fin r → ℤ, Measurable fun q : RamanujanSelberg.KO x.v r × Z => ∫⁻ k₂, IteratedBoundIntegrand D π B W₁ W₂ c q.2 μ₁ q.1 μ₂ k₂ ∂D.dk r :=
    fun μ₂ => (measurable_iteratedBoundIntegrand_comp D π B W₁ W₂ c hB hW₁ hW₂ μ₁ μ₂ (T := (RamanujanSelberg.KO x.v r × Z) × RamanujanSelberg.KO x.v r)
      (zf := fun q => q.1.2) (f₁ := fun q => q.1.1) (f₂ := Prod.snd)
      measurable_fst.snd measurable_fst.fst measurable_snd).lintegral_prod_right'
  have mF : ∀ μ₂ : Fin r → ℤ, Measurable fun k₁ => ∫⁻ z, ∫⁻ k₂, IteratedBoundIntegrand D π B W₁ W₂ c z μ₁ k₁ μ₂ k₂ ∂D.dk r ∂ν :=
    fun μ₂ => (mZK μ₂).lintegral_prod_right'
  have mZ : ∀ μ₂ : Fin r → ℤ, Measurable fun z => ∫⁻ k₁, ∫⁻ k₂, IteratedBoundIntegrand D π B W₁ W₂ c z μ₁ k₁ μ₂ k₂ ∂D.dk r ∂D.dk r :=
    fun μ₂ => ((measurable_iteratedBoundIntegrand_comp D π B W₁ W₂ c hB hW₁ hW₂ μ₁ μ₂ (T := (Z × RamanujanSelberg.KO x.v r) × RamanujanSelberg.KO x.v r)
      (zf := fun q => q.1.1) (f₁ := fun q => q.1.2) (f₂ := Prod.snd)
      measurable_fst.fst measurable_fst.snd measurable_snd).lintegral_prod_right').lintegral_prod_right'
  have hR : ∫⁻ k₁, ∑' μ₂, ∫⁻ z, ∫⁻ k₂, IteratedBoundIntegrand D π B W₁ W₂ c z μ₁ k₁ μ₂ k₂ ∂D.dk r ∂ν ∂D.dk r < ⊤ := by
    rw [lintegral_tsum fun μ₂ => (mF μ₂).aemeasurable]
    have e : ∀ μ₂ : Fin r → ℤ, ∫⁻ k₁, ∫⁻ z, ∫⁻ k₂, IteratedBoundIntegrand D π B W₁ W₂ c z μ₁ k₁ μ₂ k₂ ∂D.dk r ∂ν ∂D.dk r =
        ∫⁻ z, ∫⁻ k₁, ∫⁻ k₂, IteratedBoundIntegrand D π B W₁ W₂ c z μ₁ k₁ μ₂ k₂ ∂D.dk r ∂D.dk r ∂ν := fun μ₂ =>
      lintegral_lintegral_swap (f := fun k₁ z => ∫⁻ k₂, IteratedBoundIntegrand D π B W₁ W₂ c z μ₁ k₁ μ₂ k₂ ∂D.dk r) (mZK μ₂).aemeasurable
    simp only [e]
    rw [← lintegral_tsum fun μ₂ => (mZ μ₂).aemeasurable]
    refine lt_of_le_of_lt (lintegral_mono fun z => ENNReal.le_tsum (f := fun μ₁ => ∑' μ₂, ∫⁻ k₁, ∫⁻ k₂,
      IteratedBoundIntegrand D π B W₁ W₂ c z μ₁ k₁ μ₂ k₂ ∂D.dk r ∂D.dk r) μ₁) hN
  refine (ae_lt_top (Measurable.ennreal_tsum mF) hR.ne).mono fun k₁ hk₁ => ?_
  have hev : ∀ (μ₂ : Fin r → ℤ) (z : Z) (k₂ : RamanujanSelberg.KO x.v r),
      LocalCorrespondence.ev (fun a₂ => g3 π B W₁ W₂ ψz c z (ptG D μ₁ k₁) a₂) (pt D μ₂ k₂) =
        g3 π B W₁ W₂ ψz c z (ptG D μ₁ k₁) (ptG D μ₂ k₂) := fun μ₂ z k₂ => ev_pt D _ μ₂ k₂
  have hm : ∀ μ₂ : Fin r → ℤ, Measurable fun q : Z × RamanujanSelberg.KO x.v r => g3 π B W₁ W₂ ψz c q.1 (ptG D μ₁ k₁) (ptG D μ₂ q.2) :=
    fun μ₂ => measurable_integrand_comp_iwasawaPoint D π B W₁ W₂ ψz c hB hW₁ hW₂ hψ μ₁ μ₂ (T := Z × RamanujanSelberg.KO x.v r) (zf := Prod.fst) (f₁ := fun _ => k₁)
      (f₂ := Prod.snd) measurable_fst measurable_const measurable_snd
  have hA : ∀ μ₂ : Fin r → ℤ, ‖wt x μ₁‖ₑ * (‖wt x μ₂‖ₑ *
      ∫⁻ q, ‖g3 π B W₁ W₂ ψz c q.1 (ptG D μ₁ k₁) (ptG D μ₂ q.2)‖ₑ ∂(ν.prod (D.dk r))) ≤
      ∫⁻ z, ∫⁻ k₂, IteratedBoundIntegrand D π B W₁ W₂ c z μ₁ k₁ μ₂ k₂ ∂D.dk r ∂ν := by
    intro μ₂
    calc ‖wt x μ₁‖ₑ * (‖wt x μ₂‖ₑ * ∫⁻ q, ‖g3 π B W₁ W₂ ψz c q.1 (ptG D μ₁ k₁) (ptG D μ₂ q.2)‖ₑ ∂(ν.prod (D.dk r)))
        ≤ ‖wt x μ₁‖ₑ * (‖wt x μ₂‖ₑ * ∫⁻ z, ∫⁻ k₂, ‖g3 π B W₁ W₂ ψz c z (ptG D μ₁ k₁) (ptG D μ₂ k₂)‖ₑ ∂D.dk r ∂ν) := by
          gcongr; exact lintegral_prod_le _
      _ = ∫⁻ z, ∫⁻ k₂, ‖wt x μ₁‖ₑ * ‖wt x μ₂‖ₑ * ‖g3 π B W₁ W₂ ψz c z (ptG D μ₁ k₁) (ptG D μ₂ k₂)‖ₑ ∂D.dk r ∂ν := by
          rw [← mul_assoc, ← lintegral_const_mul' _ _ (ENNReal.mul_ne_top enorm_ne_top enorm_ne_top)]
          refine lintegral_congr fun z => ?_
          rw [← lintegral_const_mul' _ _ (ENNReal.mul_ne_top enorm_ne_top enorm_ne_top)]
      _ ≤ _ := lintegral_mono fun z => lintegral_mono fun k₂ => enorm_le_iteratedBoundIntegrand D π B W₁ W₂ ψz c hψ1 z μ₁ k₁ μ₂ k₂
  have hS : ∑' μ₂ : Fin r → ℤ, ‖wt x μ₂‖ₑ * ∫⁻ q, ‖g3 π B W₁ W₂ ψz c q.1 (ptG D μ₁ k₁) (ptG D μ₂ q.2)‖ₑ ∂(ν.prod (D.dk r)) < ⊤ :=
    enorm_mul_cancel (wt_enorm_ne μ₁)
      (by rw [← ENNReal.tsum_mul_left]; exact ENNReal.tsum_le_tsum hA) hk₁
  have hAf : ∀ μ₂ : Fin r → ℤ, ∫⁻ q, ‖g3 π B W₁ W₂ ψz c q.1 (ptG D μ₁ k₁) (ptG D μ₂ q.2)‖ₑ ∂(ν.prod (D.dk r)) < ⊤ :=
    fun μ₂ => enorm_mul_cancel (wt_enorm_ne μ₂) (ENNReal.le_tsum (f := fun μ₂ : Fin r → ℤ => ‖wt x μ₂‖ₑ *
      ∫⁻ q, ‖g3 π B W₁ W₂ ψz c q.1 (ptG D μ₁ k₁) (ptG D μ₂ q.2)‖ₑ ∂(ν.prod (D.dk r))) μ₂) hS
  refine ⟨fun μ₂ => ?_, ?_⟩
  · simp only [hev]
    exact ⟨(hm μ₂).aestronglyMeasurable, hAf μ₂⟩
  · simp only [hev]
    have e : ∀ μ₂ : Fin r → ℤ, ‖wt x μ₂‖ * ∫ q, ‖g3 π B W₁ W₂ ψz c q.1 (ptG D μ₁ k₁) (ptG D μ₂ q.2)‖ ∂(ν.prod (D.dk r)) =
        (‖wt x μ₂‖ₑ * ∫⁻ q, ‖g3 π B W₁ W₂ ψz c q.1 (ptG D μ₁ k₁) (ptG D μ₂ q.2)‖ₑ ∂(ν.prod (D.dk r))).toReal := by
      intro μ₂
      rw [integral_norm_eq_lintegral_enorm (hm μ₂).aestronglyMeasurable, ENNReal.toReal_mul, toReal_enorm]
    simp only [e]
    exact ENNReal.summable_toReal hS.ne

end derive

end ArtinGaloisProofs.SplitLatticeFubini
