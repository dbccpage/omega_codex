import Gln.ArtinConjecture.GaloisFields.TraceFormula.SplitLatticeAverageFubini.InnerIntegrability
set_option autoImplicit false
set_option maxHeartbeats 800000
open MeasureTheory Matrix Filter Topology
open scoped ENNReal NNReal
noncomputable section
namespace ArtinGaloisProofs.SplitLatticeFubini
set_option linter.unusedSectionVars false

attribute [local instance 2000] LocalCorrespondence.LF.instMeasurableSpaceSubtypeGeneralLinearGroupFinAdicCompletionRingOfIntegersFVMemSubgroupKO
local instance instBorelSpaceSubtypeGeneralLinearGroupFinAdicCompletionRingOfIntegersFVMemSubgroupKO_artinConjecture_2 {x : LocalCorrespondence.LF} {m : ℕ} : BorelSpace (RamanujanSelberg.KO x.v m) := ⟨rfl⟩

variable {x : LocalCorrespondence.LF} (D : LocalCorrespondence.Ms x) {r : ℕ}
variable {Z P : Type} [TopologicalSpace Z] [MeasurableSpace Z] [BorelSpace Z] [SecondCountableTopology Z]
  [TopologicalSpace P] [MeasurableSpace P] [BorelSpace P] [SecondCountableTopology P]
variable (ν : Measure Z) [SFinite ν] (π : Measure P) [SFinite π]
variable (B : Z → x.G r → x.G r → P → ℂ) (W₁ W₂ : x.G r → ℂ) (ψz : Z → ℂ) (c : ℂ)

section derive
variable (hB : Continuous fun q : Z × x.G r × x.G r × P => B q.1 q.2.1 q.2.2.1 q.2.2.2)
  (hW₁ : Continuous W₁) (hW₂ : Continuous W₂) (hψ : Continuous ψz)

include hB hW₁ hW₂ hψ

theorem H1g (hψ1 : ∀ z, ‖ψz z‖ = 1)
    (hN : ∫⁻ z, ∑' μ₁, ∑' μ₂, ∫⁻ k₁, ∫⁻ k₂, IteratedBoundIntegrand D π B W₁ W₂ c z μ₁ k₁ μ₂ k₂ ∂D.dk r ∂D.dk r ∂ν < ⊤) :
    IwasawaIntegrable D ν (fun z a₁ => LocalCorrespondence.iwasawaIntegral₂ D (fun a₂ => g3 π B W₁ W₂ ψz c z a₁ a₂)) := by
  have := sFinite_dk D r
  have hev : ∀ (μ₁ : Fin r → ℤ) (q : Z × RamanujanSelberg.KO x.v r),
      LocalCorrespondence.ev (fun a₁ => LocalCorrespondence.iwasawaIntegral₂ D (fun a₂ => g3 π B W₁ W₂ ψz c q.1 a₁ a₂)) (pt D μ₁ q.2) =
        ∑' μ₂ : Fin r → ℤ, wt x μ₂ * ∫ k₂, g3 π B W₁ W₂ ψz c q.1 (ptG D μ₁ q.2) (ptG D μ₂ k₂) ∂D.dk r := by
    intro μ₁ q
    rw [ev_pt, iwasawaIntegral_eq_tsum]
    simp only [ev_pt]
  have hmg : ∀ μ₁ μ₂ : Fin r → ℤ, Measurable fun q : (Z × RamanujanSelberg.KO x.v r) × RamanujanSelberg.KO x.v r =>
      g3 π B W₁ W₂ ψz c q.1.1 (ptG D μ₁ q.1.2) (ptG D μ₂ q.2) := fun μ₁ μ₂ =>
    measurable_integrand_comp_iwasawaPoint D π B W₁ W₂ ψz c hB hW₁ hW₂ hψ μ₁ μ₂ (T := (Z × RamanujanSelberg.KO x.v r) × RamanujanSelberg.KO x.v r) (zf := fun q => q.1.1)
      (f₁ := fun q => q.1.2) (f₂ := Prod.snd) measurable_fst.fst measurable_fst.snd measurable_snd
  have hTm : ∀ μ₁ μ₂ : Fin r → ℤ, AEStronglyMeasurable (fun q : Z × RamanujanSelberg.KO x.v r =>
      wt x μ₂ * ∫ k₂, g3 π B W₁ W₂ ψz c q.1 (ptG D μ₁ q.2) (ptG D μ₂ k₂) ∂D.dk r) (ν.prod (D.dk r)) := fun μ₁ μ₂ =>
    (((hmg μ₁ μ₂).stronglyMeasurable.integral_prod_right').const_mul _).aestronglyMeasurable
  have hY : ∀ μ₁ : Fin r → ℤ, Measurable fun q : Z × RamanujanSelberg.KO x.v r => ∑' μ₂ : Fin r → ℤ, ‖wt x μ₂‖ₑ *
      ∫⁻ k₂, ‖g3 π B W₁ W₂ ψz c q.1 (ptG D μ₁ q.2) (ptG D μ₂ k₂)‖ₑ ∂D.dk r := fun μ₁ =>
    Measurable.ennreal_tsum fun μ₂ => measurable_const.mul (hmg μ₁ μ₂).enorm.lintegral_prod_right'
  have hle : ∀ (μ₁ : Fin r → ℤ) (q : Z × RamanujanSelberg.KO x.v r), ∑' μ₂ : Fin r → ℤ,
      ‖wt x μ₂ * ∫ k₂, g3 π B W₁ W₂ ψz c q.1 (ptG D μ₁ q.2) (ptG D μ₂ k₂) ∂D.dk r‖ₑ ≤
      ∑' μ₂ : Fin r → ℤ, ‖wt x μ₂‖ₑ * ∫⁻ k₂, ‖g3 π B W₁ W₂ ψz c q.1 (ptG D μ₁ q.2) (ptG D μ₂ k₂)‖ₑ ∂D.dk r :=
    fun μ₁ q => ENNReal.tsum_le_tsum fun μ₂ => by
      rw [enorm_mul]; gcongr; exact enorm_integral_le_lintegral_enorm _
  have mK : ∀ (z : Z) (μ₁ μ₂ : Fin r → ℤ), Measurable fun k₁ => ∫⁻ k₂, IteratedBoundIntegrand D π B W₁ W₂ c z μ₁ k₁ μ₂ k₂ ∂D.dk r :=
    fun z μ₁ μ₂ => (measurable_iteratedBoundIntegrand_comp D π B W₁ W₂ c hB hW₁ hW₂ μ₁ μ₂ (T := RamanujanSelberg.KO x.v r × RamanujanSelberg.KO x.v r) (zf := fun _ => z)
      (f₁ := Prod.fst) (f₂ := Prod.snd) measurable_const measurable_fst measurable_snd).lintegral_prod_right'
  have mZ : ∀ μ₁ : Fin r → ℤ, Measurable fun z => ∑' μ₂ : Fin r → ℤ, ∫⁻ k₁, ∫⁻ k₂, IteratedBoundIntegrand D π B W₁ W₂ c z μ₁ k₁ μ₂ k₂ ∂D.dk r ∂D.dk r :=
    fun μ₁ => Measurable.ennreal_tsum fun μ₂ => ((measurable_iteratedBoundIntegrand_comp D π B W₁ W₂ c hB hW₁ hW₂ μ₁ μ₂ (T := (Z × RamanujanSelberg.KO x.v r) × RamanujanSelberg.KO x.v r)
      (zf := fun q => q.1.1) (f₁ := fun q => q.1.2) (f₂ := Prod.snd)
      measurable_fst.fst measurable_fst.snd measurable_snd).lintegral_prod_right').lintegral_prod_right'
  have hwY : ∀ μ₁ : Fin r → ℤ, ‖wt x μ₁‖ₑ * ∫⁻ q, ∑' μ₂ : Fin r → ℤ, ‖wt x μ₂‖ₑ *
      ∫⁻ k₂, ‖g3 π B W₁ W₂ ψz c q.1 (ptG D μ₁ q.2) (ptG D μ₂ k₂)‖ₑ ∂D.dk r ∂(ν.prod (D.dk r)) ≤
      ∫⁻ z, ∑' μ₂ : Fin r → ℤ, ∫⁻ k₁, ∫⁻ k₂, IteratedBoundIntegrand D π B W₁ W₂ c z μ₁ k₁ μ₂ k₂ ∂D.dk r ∂D.dk r ∂ν := by
    intro μ₁
    calc _ ≤ ‖wt x μ₁‖ₑ * ∫⁻ z, ∫⁻ k₁, ∑' μ₂ : Fin r → ℤ, ‖wt x μ₂‖ₑ *
          ∫⁻ k₂, ‖g3 π B W₁ W₂ ψz c z (ptG D μ₁ k₁) (ptG D μ₂ k₂)‖ₑ ∂D.dk r ∂D.dk r ∂ν := by
          gcongr; exact lintegral_prod_le _
      _ = ∫⁻ z, ∫⁻ k₁, ∑' μ₂ : Fin r → ℤ, ∫⁻ k₂, ‖wt x μ₁‖ₑ * ‖wt x μ₂‖ₑ *
          ‖g3 π B W₁ W₂ ψz c z (ptG D μ₁ k₁) (ptG D μ₂ k₂)‖ₑ ∂D.dk r ∂D.dk r ∂ν := by
          rw [← lintegral_const_mul' _ _ enorm_ne_top]
          refine lintegral_congr fun z => ?_
          rw [← lintegral_const_mul' _ _ enorm_ne_top]
          refine lintegral_congr fun k₁ => ?_
          rw [← ENNReal.tsum_mul_left]
          refine tsum_congr fun μ₂ => ?_
          rw [← mul_assoc, ← lintegral_const_mul' _ _ (ENNReal.mul_ne_top enorm_ne_top enorm_ne_top)]
      _ ≤ ∫⁻ z, ∫⁻ k₁, ∑' μ₂ : Fin r → ℤ, ∫⁻ k₂, IteratedBoundIntegrand D π B W₁ W₂ c z μ₁ k₁ μ₂ k₂ ∂D.dk r ∂D.dk r ∂ν :=
          lintegral_mono fun z => lintegral_mono fun k₁ => ENNReal.tsum_le_tsum fun μ₂ =>
            lintegral_mono fun k₂ => enorm_le_iteratedBoundIntegrand D π B W₁ W₂ ψz c hψ1 z μ₁ k₁ μ₂ k₂
      _ = _ := by
          refine lintegral_congr fun z => ?_
          exact lintegral_tsum fun μ₂ => (mK z μ₁ μ₂).aemeasurable
  have hsum : ∑' μ₁ : Fin r → ℤ, ‖wt x μ₁‖ₑ * ∫⁻ q, ∑' μ₂ : Fin r → ℤ, ‖wt x μ₂‖ₑ *
      ∫⁻ k₂, ‖g3 π B W₁ W₂ ψz c q.1 (ptG D μ₁ q.2) (ptG D μ₂ k₂)‖ₑ ∂D.dk r ∂(ν.prod (D.dk r)) < ⊤ := by
    refine lt_of_le_of_lt (ENNReal.tsum_le_tsum hwY) ?_
    rw [← lintegral_tsum fun μ₁ => (mZ μ₁).aemeasurable]
    exact hN
  have hYf : ∀ μ₁ : Fin r → ℤ, ∫⁻ q, ∑' μ₂ : Fin r → ℤ, ‖wt x μ₂‖ₑ *
      ∫⁻ k₂, ‖g3 π B W₁ W₂ ψz c q.1 (ptG D μ₁ q.2) (ptG D μ₂ k₂)‖ₑ ∂D.dk r ∂(ν.prod (D.dk r)) < ⊤ :=
    fun μ₁ => enorm_mul_cancel (wt_enorm_ne μ₁) (ENNReal.le_tsum (f := fun μ₁ : Fin r → ℤ => ‖wt x μ₁‖ₑ * ∫⁻ q, ∑' μ₂ : Fin r → ℤ, ‖wt x μ₂‖ₑ *
      ∫⁻ k₂, ‖g3 π B W₁ W₂ ψz c q.1 (ptG D μ₁ q.2) (ptG D μ₂ k₂)‖ₑ ∂D.dk r ∂(ν.prod (D.dk r))) μ₁) hsum
  have hEv : ∀ μ₁ : Fin r → ℤ, AEStronglyMeasurable (fun q : Z × RamanujanSelberg.KO x.v r =>
      LocalCorrespondence.ev (fun a₁ => LocalCorrespondence.iwasawaIntegral₂ D (fun a₂ => g3 π B W₁ W₂ ψz c q.1 a₁ a₂)) (pt D μ₁ q.2)) (ν.prod (D.dk r)) := by
    intro μ₁
    simp only [hev]
    refine aestronglyMeasurable_tsum_of_ae_summable₂ (hTm μ₁) ?_
    refine (ae_lt_top (hY μ₁) (hYf μ₁).ne).mono fun q hq => ?_
    have h1 := lt_of_le_of_lt (hle μ₁ q) hq
    refine Summable.of_norm ?_
    have h2 := ENNReal.summable_toReal h1.ne
    simpa only [toReal_enorm] using h2
  have hEb : ∀ μ₁ : Fin r → ℤ, ∫⁻ q, ‖LocalCorrespondence.ev (fun a₁ => LocalCorrespondence.iwasawaIntegral₂ D (fun a₂ => g3 π B W₁ W₂ ψz c q.1 a₁ a₂)) (pt D μ₁ q.2)‖ₑ
      ∂(ν.prod (D.dk r)) ≤ ∫⁻ q, ∑' μ₂ : Fin r → ℤ, ‖wt x μ₂‖ₑ *
      ∫⁻ k₂, ‖g3 π B W₁ W₂ ψz c q.1 (ptG D μ₁ q.2) (ptG D μ₂ k₂)‖ₑ ∂D.dk r ∂(ν.prod (D.dk r)) := by
    intro μ₁
    refine lintegral_mono fun q => ?_
    rw [hev]
    exact enorm_tsum_le_tsum_enorm.trans (hle μ₁ q)
  refine ⟨fun μ₁ => ⟨hEv μ₁, lt_of_le_of_lt (hEb μ₁) (hYf μ₁)⟩, ?_⟩
  have e : ∀ μ₁ : Fin r → ℤ, ‖wt x μ₁‖ * ∫ q, ‖LocalCorrespondence.ev (fun a₁ => LocalCorrespondence.iwasawaIntegral₂ D (fun a₂ => g3 π B W₁ W₂ ψz c q.1 a₁ a₂))
      (pt D μ₁ q.2)‖ ∂(ν.prod (D.dk r)) = (‖wt x μ₁‖ₑ * ∫⁻ q, ‖LocalCorrespondence.ev (fun a₁ => LocalCorrespondence.iwasawaIntegral₂ D (fun a₂ =>
        g3 π B W₁ W₂ ψz c q.1 a₁ a₂)) (pt D μ₁ q.2)‖ₑ ∂(ν.prod (D.dk r))).toReal := by
    intro μ₁
    rw [integral_norm_eq_lintegral_enorm (hEv μ₁), ENNReal.toReal_mul, toReal_enorm]
  simp only [e]
  exact ENNReal.summable_toReal (lt_of_le_of_lt (ENNReal.tsum_le_tsum fun μ₁ => mul_le_mul (le_refl _) (hEb μ₁) zero_le zero_le) hsum).ne

end derive

end ArtinGaloisProofs.SplitLatticeFubini
