import Gln.ArtinConjecture.GaloisFields.TraceFormula.SplitLatticeAverageFubini.JointContinuity
set_option autoImplicit false
set_option maxHeartbeats 800000
open MeasureTheory Matrix Filter Topology
open scoped ENNReal NNReal
noncomputable section
namespace ArtinGaloisProofs.SplitLatticeFubini
set_option linter.unusedSectionVars false

attribute [local instance 2000] LocalCorrespondence.LF.instMeasurableSpaceSubtypeGeneralLinearGroupFinAdicCompletionRingOfIntegersFVMemSubgroupKO
local instance instBorelSpaceSubtypeGeneralLinearGroupFinAdicCompletionRingOfIntegersFVMemSubgroupKO {x : LocalCorrespondence.LF} {m : ℕ} : BorelSpace (RamanujanSelberg.KO x.v m) := ⟨rfl⟩

theorem aestronglyMeasurable_tsum_of_ae_summable₂ {α ι : Type} [MeasurableSpace α] {μ : Measure α} [Countable ι] {f : ι → α → ℂ}
    (hf : ∀ i, AEStronglyMeasurable (f i) μ) (hs : ∀ᵐ a ∂μ, Summable fun i => f i a) :
    AEStronglyMeasurable (fun a => ∑' i, f i a) μ :=
  aestronglyMeasurable_of_tendsto_ae (u := (atTop : Filter (Finset ι)))
    (f := fun s a => ∑ i ∈ s, f i a) (fun s => by
      have h := Finset.aestronglyMeasurable_sum s (fun i _ => hf i)
      convert h using 1
      funext a; simp [Finset.sum_apply])
    (hs.mono fun a ha => ha.hasSum)

variable {x : LocalCorrespondence.LF} (D : LocalCorrespondence.Ms x) {r : ℕ}
variable {Z P : Type} [TopologicalSpace Z] [MeasurableSpace Z] [BorelSpace Z] [SecondCountableTopology Z]
  [TopologicalSpace P] [MeasurableSpace P] [BorelSpace P] [SecondCountableTopology P]

variable (ν : Measure Z) [SFinite ν] (π : Measure P) [SFinite π]
variable (B : Z → x.G r → x.G r → P → ℂ) (W₁ W₂ : x.G r → ℂ) (ψz : Z → ℂ) (c : ℂ)

def g3 (z : Z) (a₁ a₂ : x.G r) : ℂ :=
  ψz z * ((∫ p, B z a₁ a₂ p ∂π) * W₁ a₁ * W₂ a₂ * ((‖a₁.val.det‖ * ‖a₂.val.det‖ : ℝ) : ℂ) ^ c)

def IteratedBoundIntegrand (z : Z) (μ₁ : Fin r → ℤ) (k₁ : RamanujanSelberg.KO x.v r) (μ₂ : Fin r → ℤ) (k₂ : RamanujanSelberg.KO x.v r) : ℝ≥0∞ :=
  (‖wt x μ₁ * wt x μ₂‖₊ : ℝ≥0∞) * (∫⁻ p, (‖B z (ptG D μ₁ k₁) (ptG D μ₂ k₂) p‖₊ : ℝ≥0∞) ∂π) *
    (‖W₁ (ptG D μ₁ k₁)‖₊ : ℝ≥0∞) * (‖W₂ (ptG D μ₂ k₂)‖₊ : ℝ≥0∞) *
    ENNReal.ofReal ((‖(pt D μ₁ k₁).det‖ * ‖(pt D μ₂ k₂).det‖) ^ c.re)

theorem pt_cont (μ : Fin r → ℤ) : Continuous fun k : RamanujanSelberg.KO x.v r => pt D μ k :=
  Units.continuous_val.comp (continuous_iwasawaPointUnit D μ)

theorem meas_B (hB : Continuous fun q : Z × x.G r × x.G r × P => B q.1 q.2.1 q.2.2.1 q.2.2.2) (μ₁ μ₂ : Fin r → ℤ) :
    Measurable fun q : Z × RamanujanSelberg.KO x.v r × RamanujanSelberg.KO x.v r × P => B q.1 (ptG D μ₁ q.2.1) (ptG D μ₂ q.2.2.1) q.2.2.2 := by
  have h1 := continuous_iwasawaPointUnit D μ₁
  have h2 := continuous_iwasawaPointUnit D μ₂
  have : Continuous fun q : Z × RamanujanSelberg.KO x.v r × RamanujanSelberg.KO x.v r × P => (q.1, ptG D μ₁ q.2.1, ptG D μ₂ q.2.2.1, q.2.2.2) := by
    fun_prop
  exact (hB.comp this).measurable

theorem measurable_iteratedBoundIntegrand_comp (hB : Continuous fun q : Z × x.G r × x.G r × P => B q.1 q.2.1 q.2.2.1 q.2.2.2)
    (hW₁ : Continuous W₁) (hW₂ : Continuous W₂) (μ₁ μ₂ : Fin r → ℤ) {T : Type} [MeasurableSpace T]
    {zf : T → Z} {f₁ f₂ : T → RamanujanSelberg.KO x.v r} (hz : Measurable zf) (h₁ : Measurable f₁) (h₂ : Measurable f₂) :
    Measurable fun t => IteratedBoundIntegrand D π B W₁ W₂ c (zf t) μ₁ (f₁ t) μ₂ (f₂ t) := by
  unfold IteratedBoundIntegrand
  have hI : Measurable fun t => ∫⁻ p, (‖B (zf t) (ptG D μ₁ (f₁ t)) (ptG D μ₂ (f₂ t)) p‖₊ : ℝ≥0∞) ∂π := by
    have hm : Measurable fun q : T × P => (zf q.1, f₁ q.1, f₂ q.1, q.2) :=
      (hz.comp measurable_fst).prodMk ((h₁.comp measurable_fst).prodMk ((h₂.comp measurable_fst).prodMk measurable_snd))
    exact (((meas_B D B hB μ₁ μ₂).comp hm).nnnorm.coe_nnreal_ennreal).lintegral_prod_right'
  have hw₁ : Measurable fun t => (‖W₁ (ptG D μ₁ (f₁ t))‖₊ : ℝ≥0∞) :=
    ((hW₁.comp (continuous_iwasawaPointUnit D μ₁)).measurable.comp h₁).nnnorm.coe_nnreal_ennreal
  have hw₂ : Measurable fun t => (‖W₂ (ptG D μ₂ (f₂ t))‖₊ : ℝ≥0∞) :=
    ((hW₂.comp (continuous_iwasawaPointUnit D μ₂)).measurable.comp h₂).nnnorm.coe_nnreal_ennreal
  have hd : Measurable fun t => ENNReal.ofReal ((‖(pt D μ₁ (f₁ t)).det‖ * ‖(pt D μ₂ (f₂ t)).det‖) ^ c.re) := by
    have c1 : Continuous fun k : RamanujanSelberg.KO x.v r => ‖(pt D μ₁ k).det‖ := (pt_cont D μ₁).matrix_det.norm
    have c2 : Continuous fun k : RamanujanSelberg.KO x.v r => ‖(pt D μ₂ k).det‖ := (pt_cont D μ₂).matrix_det.norm
    exact (((c1.measurable.comp h₁).mul (c2.measurable.comp h₂)).pow_const _).ennreal_ofReal
  exact (((measurable_const.mul hI).mul hw₁).mul hw₂).mul hd

theorem wt_ne (μ : Fin r → ℤ) : wt x μ ≠ 0 := by
  have h : (1 : ℝ) < x.q := SymplecticTransfer.one_lt_residueCard₇ x.v
  have hq : (x.q : ℂ) ≠ 0 := by exact_mod_cast (show (x.q : ℝ) ≠ 0 by linarith)
  exact Finset.prod_ne_zero_iff.2 fun i _ => zpow_ne_zero _ hq

theorem pt_det_ne (μ : Fin r → ℤ) (k : RamanujanSelberg.KO x.v r) : (pt D μ k).det ≠ 0 := by
  rw [← val_iwasawaPointUnit]; exact (ptG D μ k).det_ne_zero

section derive
variable (hB : Continuous fun q : Z × x.G r × x.G r × P => B q.1 q.2.1 q.2.2.1 q.2.2.2)
  (hW₁ : Continuous W₁) (hW₂ : Continuous W₂)

include hB hW₁ hW₂

theorem measurable_lintegral_iteratedBoundIntegrand (μ₁ μ₂ : Fin r → ℤ) : Measurable fun q : RamanujanSelberg.KO x.v r × RamanujanSelberg.KO x.v r =>
    ∫⁻ z, IteratedBoundIntegrand D π B W₁ W₂ c z μ₁ q.1 μ₂ q.2 ∂ν :=
  (measurable_iteratedBoundIntegrand_comp D π B W₁ W₂ c hB hW₁ hW₂ μ₁ μ₂ (T := Z × (RamanujanSelberg.KO x.v r × RamanujanSelberg.KO x.v r)) measurable_fst
    measurable_snd.fst measurable_snd.snd).lintegral_prod_left'

theorem lintegral_iteratedBoundIntegrand_swap (μ₁ μ₂ : Fin r → ℤ) :
    ∫⁻ z, ∫⁻ k₁, ∫⁻ k₂, IteratedBoundIntegrand D π B W₁ W₂ c z μ₁ k₁ μ₂ k₂ ∂D.dk r ∂D.dk r ∂ν =
      ∫⁻ k₁, ∫⁻ k₂, ∫⁻ z, IteratedBoundIntegrand D π B W₁ W₂ c z μ₁ k₁ μ₂ k₂ ∂ν ∂D.dk r ∂D.dk r := by
  have := sFinite_dk D r
  have m1 : Measurable fun q : Z × RamanujanSelberg.KO x.v r => ∫⁻ k₂, IteratedBoundIntegrand D π B W₁ W₂ c q.1 μ₁ q.2 μ₂ k₂ ∂D.dk r :=
    (measurable_iteratedBoundIntegrand_comp D π B W₁ W₂ c hB hW₁ hW₂ μ₁ μ₂ (T := (Z × RamanujanSelberg.KO x.v r) × RamanujanSelberg.KO x.v r) measurable_fst.fst
      measurable_fst.snd measurable_snd).lintegral_prod_right'
  rw [lintegral_lintegral_swap (f := fun z k₁ => ∫⁻ k₂, IteratedBoundIntegrand D π B W₁ W₂ c z μ₁ k₁ μ₂ k₂ ∂D.dk r) m1.aemeasurable]
  refine lintegral_congr fun k₁ => ?_
  have m2 : Measurable fun q : Z × RamanujanSelberg.KO x.v r => IteratedBoundIntegrand D π B W₁ W₂ c q.1 μ₁ k₁ μ₂ q.2 :=
    measurable_iteratedBoundIntegrand_comp D π B W₁ W₂ c hB hW₁ hW₂ μ₁ μ₂ measurable_fst measurable_const measurable_snd
  exact lintegral_lintegral_swap (f := fun z k₂ => IteratedBoundIntegrand D π B W₁ W₂ c z μ₁ k₁ μ₂ k₂) m2.aemeasurable

theorem fin_term (hN : ∫⁻ z, ∑' μ₁, ∑' μ₂, ∫⁻ k₁, ∫⁻ k₂, IteratedBoundIntegrand D π B W₁ W₂ c z μ₁ k₁ μ₂ k₂ ∂D.dk r ∂D.dk r ∂ν < ⊤)
    (μ₁ μ₂ : Fin r → ℤ) : ∫⁻ z, ∫⁻ k₁, ∫⁻ k₂, IteratedBoundIntegrand D π B W₁ W₂ c z μ₁ k₁ μ₂ k₂ ∂D.dk r ∂D.dk r ∂ν < ⊤ :=
  lt_of_le_of_lt (lintegral_mono fun z => (ENNReal.le_tsum (f := fun μ₂ => ∫⁻ k₁, ∫⁻ k₂,
    IteratedBoundIntegrand D π B W₁ W₂ c z μ₁ k₁ μ₂ k₂ ∂D.dk r ∂D.dk r) μ₂).trans (ENNReal.le_tsum (f := fun μ₁ => ∑' μ₂, ∫⁻ k₁, ∫⁻ k₂,
    IteratedBoundIntegrand D π B W₁ W₂ c z μ₁ k₁ μ₂ k₂ ∂D.dk r ∂D.dk r) μ₁)) hN

theorem ae_fin (hN : ∫⁻ z, ∑' μ₁, ∑' μ₂, ∫⁻ k₁, ∫⁻ k₂, IteratedBoundIntegrand D π B W₁ W₂ c z μ₁ k₁ μ₂ k₂ ∂D.dk r ∂D.dk r ∂ν < ⊤)
    (μ₁ : Fin r → ℤ) : ∀ᵐ k₁ ∂D.dk r, ∀ μ₂ : Fin r → ℤ, ∀ᵐ k₂ ∂D.dk r, ∫⁻ z, IteratedBoundIntegrand D π B W₁ W₂ c z μ₁ k₁ μ₂ k₂ ∂ν < ⊤ := by
  have := sFinite_dk D r
  refine ae_all_iff.2 fun μ₂ => ?_
  have h : ∫⁻ k₁, ∫⁻ k₂, ∫⁻ z, IteratedBoundIntegrand D π B W₁ W₂ c z μ₁ k₁ μ₂ k₂ ∂ν ∂D.dk r ∂D.dk r < ⊤ :=
    lt_of_eq_of_lt (lintegral_iteratedBoundIntegrand_swap D ν π B W₁ W₂ c hB hW₁ hW₂ μ₁ μ₂).symm (fin_term D ν π B W₁ W₂ c hB hW₁ hW₂ hN μ₁ μ₂)
  have m1 : Measurable fun k₁ => ∫⁻ k₂, ∫⁻ z, IteratedBoundIntegrand D π B W₁ W₂ c z μ₁ k₁ μ₂ k₂ ∂ν ∂D.dk r :=
    (measurable_lintegral_iteratedBoundIntegrand D ν π B W₁ W₂ c hB hW₁ hW₂ μ₁ μ₂).lintegral_prod_right'
  have a1 : ∀ᵐ k₁ ∂D.dk r, (∫⁻ k₂, ∫⁻ z, IteratedBoundIntegrand D π B W₁ W₂ c z μ₁ k₁ μ₂ k₂ ∂ν ∂D.dk r) < ⊤ := ae_lt_top m1 h.ne
  refine a1.mono fun k₁ hk₁ => ?_
  have m2 : Measurable fun k₂ => ∫⁻ z, IteratedBoundIntegrand D π B W₁ W₂ c z μ₁ k₁ μ₂ k₂ ∂ν :=
    (measurable_iteratedBoundIntegrand_comp D π B W₁ W₂ c hB hW₁ hW₂ μ₁ μ₂ (T := Z × RamanujanSelberg.KO x.v r) (zf := Prod.fst) (f₁ := fun _ => k₁)
      (f₂ := Prod.snd) measurable_fst measurable_const measurable_snd).lintegral_prod_left'
  exact ae_lt_top m2 hk₁.ne

theorem integrable_prod_of_iterated_bound (hψ : Continuous ψz) (hψ1 : ∀ z, ‖ψz z‖ = 1)
    (hN : ∫⁻ z, ∑' μ₁, ∑' μ₂, ∫⁻ k₁, ∫⁻ k₂, IteratedBoundIntegrand D π B W₁ W₂ c z μ₁ k₁ μ₂ k₂ ∂D.dk r ∂D.dk r ∂ν < ⊤) (μ₁ : Fin r → ℤ) :
    ∀ᵐ k₁ ∂D.dk r, ∀ μ₂ : Fin r → ℤ, ∀ᵐ k₂ ∂D.dk r, W₁ (ptG D μ₁ k₁) * W₂ (ptG D μ₂ k₂) ≠ 0 →
      Integrable (fun q : Z × P => ψz q.1 * B q.1 (ptG D μ₁ k₁) (ptG D μ₂ k₂) q.2) (ν.prod π) := by
  refine (ae_fin D ν π B W₁ W₂ c hB hW₁ hW₂ hN μ₁).mono fun k₁ h1 μ₂ => (h1 μ₂).mono fun k₂ h2 hW => ?_
  have hc : Continuous fun q : Z × P => B q.1 (ptG D μ₁ k₁) (ptG D μ₂ k₂) q.2 :=
    hB.comp (f := fun q : Z × P => (q.1, ptG D μ₁ k₁, ptG D μ₂ k₂, q.2)) (by fun_prop)
  refine ⟨((hψ.comp continuous_fst).mul hc).aestronglyMeasurable, ?_⟩
  unfold HasFiniteIntegral
  have e : ∀ q : Z × P, ‖ψz q.1 * B q.1 (ptG D μ₁ k₁) (ptG D μ₂ k₂) q.2‖ₑ =
      (‖B q.1 (ptG D μ₁ k₁) (ptG D μ₂ k₂) q.2‖₊ : ℝ≥0∞) := by
    intro q
    rw [enorm_eq_nnnorm, nnnorm_mul, show ‖ψz q.1‖₊ = 1 from NNReal.eq (by simpa using hψ1 q.1), one_mul]
  rw [lintegral_congr e, lintegral_prod _ hc.measurable.nnnorm.coe_nnreal_ennreal.aemeasurable]
  set Cst : ℝ≥0∞ := (‖wt x μ₁ * wt x μ₂‖₊ : ℝ≥0∞) * (‖W₁ (ptG D μ₁ k₁)‖₊ : ℝ≥0∞) * (‖W₂ (ptG D μ₂ k₂)‖₊ : ℝ≥0∞) *
    ENNReal.ofReal ((‖(pt D μ₁ k₁).det‖ * ‖(pt D μ₂ k₂).det‖) ^ c.re) with hCst
  have eE : ∀ z, IteratedBoundIntegrand D π B W₁ W₂ c z μ₁ k₁ μ₂ k₂ =
      Cst * ∫⁻ p, (‖B z (ptG D μ₁ k₁) (ptG D μ₂ k₂) p‖₊ : ℝ≥0∞) ∂π := fun z => by
    unfold IteratedBoundIntegrand; rw [hCst]; ring
  have hCt : Cst ≠ ⊤ := by
    rw [hCst]
    exact ENNReal.mul_ne_top (ENNReal.mul_ne_top (ENNReal.mul_ne_top ENNReal.coe_ne_top ENNReal.coe_ne_top)
      ENNReal.coe_ne_top) ENNReal.ofReal_ne_top
  have hC0 : Cst ≠ 0 := by
    rw [hCst]
    refine mul_ne_zero (mul_ne_zero (mul_ne_zero ?_ ?_) ?_) ?_
    · exact ENNReal.coe_ne_zero.2 (nnnorm_ne_zero_iff.2 (mul_ne_zero (wt_ne μ₁) (wt_ne μ₂)))
    · exact ENNReal.coe_ne_zero.2 (nnnorm_ne_zero_iff.2 (left_ne_zero_of_mul hW))
    · exact ENNReal.coe_ne_zero.2 (nnnorm_ne_zero_iff.2 (right_ne_zero_of_mul hW))
    · exact (ENNReal.ofReal_pos.2 (Real.rpow_pos_of_pos (mul_pos (norm_pos_iff.2 (pt_det_ne D μ₁ k₁))
        (norm_pos_iff.2 (pt_det_ne D μ₂ k₂))) _)).ne'
  rw [lintegral_congr eE, lintegral_const_mul' _ _ hCt] at h2
  rcases ENNReal.mul_lt_top_iff.1 h2 with ⟨-, h⟩ | h | h
  · exact h
  · exact absurd h hC0
  · rw [h]; exact ENNReal.zero_lt_top

end derive

end ArtinGaloisProofs.SplitLatticeFubini
