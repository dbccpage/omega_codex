import Gln.ArtinConjecture.GaloisFields.Statements.Orbits.UnfoldingAbsoluteConvergence
set_option autoImplicit false
open NumberField MeasureTheory
open scoped ENNReal
noncomputable section
namespace ArtinGaloisProofs.RationalBoxUnfolding
open ArtinGalois.AutomorphicHeckeAnalysis.UnipotentMeasureInputs ArtinGalois.AutomorphicHeckeAnalysis.StabiliserUnfolding₂ ArtinGalois.SliceCentralCharacter DworkFamily.St

instance mat_countable (k : Fld) [NumberField k] (N : ℕ) : Countable (Matrix (Fin N) (Fin N) k) :=
  inferInstanceAs (Countable (Fin N → Fin N → k))

instance rationalCoordinates_countable (k : Fld) [NumberField k] [IsCMField k] (N r : ℕ) : Countable (UnipotentSliceQuotient k N r) :=
  Function.Surjective.countable (f := Quot.mk _) fun q => Quot.exists_rep q

def BoxUnfoldingLintegral : Prop := ∀ (k : Fld) [NumberField k] [IsCMField k] (g : GlobalChoices k) (N r : ℕ), 1 ≤ r → 2 * r < N →
  (∀ x, g.c (g.c x) = x) → ∀ D : Set (RamanujanSelberg.Ad k), IsAddFundamentalDomain (kA k) D g.μ →
  ∀ φ : RamanujanSelberg.G k N → ℝ≥0∞, (∀ h, StA g N r h → ∀ y, φ (h * y) = φ y) →
    (∀ q : UnipotentSliceQuotient k N r, AEMeasurable (fun c => φ (gQ q.out.1 * yfull N r c)) (fundamentalBoxMeasure g N r D)) →
    AEMeasurable (fun b => φ (ubA g N r b)) (bM g N r) ∧
      ∫⁻ c, ∑' q : UnipotentSliceQuotient k N r, φ (gQ q.out.1 * yfull N r c) ∂(fundamentalBoxMeasure g N r D) = ∫⁻ b, φ (ubA g N r b) ∂(bM g N r)

theorem real_eq {α β ι : Type} [MeasurableSpace α] [MeasurableSpace β] [Countable ι]
    {μ : Measure α} {ν : Measure β} (u : ι → α → ℝ) (v : β → ℝ)
    (hu : ∀ q, AEMeasurable (u q) μ) (hv : Integrable v ν)
    (hfin : ∫⁻ a, ∑' q, ‖u q a‖ₑ ∂μ ≠ ⊤)
    (hP : ∫⁻ a, ∑' q, ENNReal.ofReal (u q a) ∂μ = ∫⁻ b, ENNReal.ofReal (v b) ∂ν)
    (hN : ∫⁻ a, ∑' q, ENNReal.ofReal (-u q a) ∂μ = ∫⁻ b, ENNReal.ofReal (-v b) ∂ν) :
    ∫ a, ∑' q, u q a ∂μ = ∫ b, v b ∂ν := by
  have hmn : AEMeasurable (fun a => ∑' q, ‖u q a‖ₑ) μ := AEMeasurable.ennreal_tsum fun q => (hu q).enorm
  have hlt : ∀ᵐ a ∂μ, ∑' q, ‖u q a‖ₑ < ⊤ := ae_lt_top' hmn hfin
  have hbdP : ∀ a, ∑' q, ENNReal.ofReal (u q a) ≤ ∑' q, ‖u q a‖ₑ := fun a =>
    ENNReal.tsum_le_tsum fun q => by
      rw [Real.enorm_eq_ofReal_abs]; exact ENNReal.ofReal_le_ofReal (le_abs_self _)
  have hbdN : ∀ a, ∑' q, ENNReal.ofReal (-u q a) ≤ ∑' q, ‖u q a‖ₑ := fun a =>
    ENNReal.tsum_le_tsum fun q => by
      rw [Real.enorm_eq_ofReal_abs]; exact ENNReal.ofReal_le_ofReal (neg_le_abs _)
  have hmP : AEMeasurable (fun a => ∑' q, ENNReal.ofReal (u q a)) μ :=
    AEMeasurable.ennreal_tsum fun q => (hu q).ennreal_ofReal
  have hmN : AEMeasurable (fun a => ∑' q, ENNReal.ofReal (-u q a)) μ :=
    AEMeasurable.ennreal_tsum fun q => (hu q).neg.ennreal_ofReal
  have hfP : ∫⁻ a, ∑' q, ENNReal.ofReal (u q a) ∂μ ≠ ⊤ :=
    ne_top_of_le_ne_top hfin (lintegral_mono hbdP)
  have hfN : ∫⁻ a, ∑' q, ENNReal.ofReal (-u q a) ∂μ ≠ ⊤ :=
    ne_top_of_le_ne_top hfin (lintegral_mono hbdN)
  have hpt : ∀ᵐ a ∂μ, ∑' q, u q a =
      (∑' q, ENNReal.ofReal (u q a)).toReal - (∑' q, ENNReal.ofReal (-u q a)).toReal := by
    filter_upwards [hlt] with a ha
    have hsn : Summable fun q => ‖u q a‖₊ := by
      have : ∑' q, (‖u q a‖₊ : ℝ≥0∞) ≠ ⊤ := by simpa [enorm] using ha.ne
      exact ENNReal.tsum_coe_ne_top_iff_summable.mp this
    have hs : Summable fun q => u q a := Summable.of_nnnorm hsn
    have habs : Summable fun q => |u q a| := hs.abs
    have h1 : Summable fun q => (ENNReal.ofReal (u q a)).toReal := by
      refine Summable.of_nonneg_of_le (fun q => ENNReal.toReal_nonneg) (fun q => ?_) habs
      rw [ENNReal.toReal_ofReal']; exact max_le (le_abs_self _) (abs_nonneg _)
    have h2 : Summable fun q => (ENNReal.ofReal (-u q a)).toReal := by
      refine Summable.of_nonneg_of_le (fun q => ENNReal.toReal_nonneg) (fun q => ?_) habs
      rw [ENNReal.toReal_ofReal']; exact max_le (neg_le_abs _) (abs_nonneg _)
    rw [ENNReal.tsum_toReal_eq (fun _ => ENNReal.ofReal_ne_top),
      ENNReal.tsum_toReal_eq (fun _ => ENNReal.ofReal_ne_top), ← h1.tsum_sub h2]
    congr 1; funext q
    rw [ENNReal.toReal_ofReal', ENNReal.toReal_ofReal', max_zero_sub_max_neg_zero_eq_self]
  calc ∫ a, ∑' q, u q a ∂μ
      = ∫ a, ((∑' q, ENNReal.ofReal (u q a)).toReal - (∑' q, ENNReal.ofReal (-u q a)).toReal) ∂μ :=
        integral_congr_ae hpt
    _ = ∫ a, (∑' q, ENNReal.ofReal (u q a)).toReal ∂μ - ∫ a, (∑' q, ENNReal.ofReal (-u q a)).toReal ∂μ :=
        integral_sub (integrable_toReal_of_lintegral_ne_top hmP hfP)
          (integrable_toReal_of_lintegral_ne_top hmN hfN)
    _ = (∫⁻ a, ∑' q, ENNReal.ofReal (u q a) ∂μ).toReal - (∫⁻ a, ∑' q, ENNReal.ofReal (-u q a) ∂μ).toReal := by
        rw [integral_toReal hmP (ae_lt_top' hmP hfP), integral_toReal hmN (ae_lt_top' hmN hfN)]
    _ = ∫ b, v b ∂ν := by
        rw [hP, hN]; exact (integral_eq_lintegral_pos_part_sub_lintegral_neg_part hv).symm

theorem stabiliserUnfoldingENNReal_of_L (hL : BoxUnfoldingLintegral) : StabiliserUnfoldingENNReal := by
  intro k _ _ g N r hr hN hc D hD φ hφ hm hfin
  have app : ∀ P : ℂ → ℝ≥0∞, Measurable P → AEMeasurable (fun b => P (φ (ubA g N r b))) (bM g N r) ∧
      ∫⁻ c, ∑' q : UnipotentSliceQuotient k N r, P (φ (gQ q.out.1 * yfull N r c)) ∂(fundamentalBoxMeasure g N r D) =
        ∫⁻ b, P (φ (ubA g N r b)) ∂(bM g N r) := fun P hP =>
    hL k g N r hr hN hc D hD (fun x => P (φ x)) (fun h hh y => by rw [hφ h hh y])
      (fun q => hP.comp_aemeasurable (hm q).aemeasurable)
  have hA := app (fun z => ‖z‖ₑ) measurable_enorm
  have hLm : ∀ L : ℂ →L[ℝ] ℝ, AEMeasurable (fun b => L (φ (ubA g N r b))) (bM g N r) := by
    intro L
    have h1 := (app (fun z => ENNReal.ofReal (L z)) (ENNReal.measurable_ofReal.comp L.measurable)).1
    have h2 := (app (fun z => ENNReal.ofReal (-L z)) (ENNReal.measurable_ofReal.comp L.measurable.neg)).1
    have : (fun b => L (φ (ubA g N r b))) = fun b => (ENNReal.ofReal (L (φ (ubA g N r b)))).toReal -
        (ENNReal.ofReal (-L (φ (ubA g N r b)))).toReal := by
      funext b; rw [ENNReal.toReal_ofReal', ENNReal.toReal_ofReal', max_zero_sub_max_neg_zero_eq_self]
    rw [this]; exact h1.ennreal_toReal.sub h2.ennreal_toReal
  have hAE : AEMeasurable (fun b => φ (ubA g N r b)) (bM g N r) := by
    have hre := hLm Complex.reCLM
    have him := hLm Complex.imCLM
    have : (fun b => φ (ubA g N r b)) = fun b => ((Complex.reCLM (φ (ubA g N r b)) : ℝ) : ℂ) +
        ((Complex.imCLM (φ (ubA g N r b)) : ℝ) : ℂ) * Complex.I := by
      funext b; simp [Complex.re_add_im]
    rw [this]
    exact (Complex.measurable_ofReal.comp_aemeasurable hre).add
      ((Complex.measurable_ofReal.comp_aemeasurable him).mul_const _)
  have hInt : Integrable (fun b => φ (ubA g N r b)) (bM g N r) := by
    refine ⟨hAE.aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_enorm, ← hA.2]; exact hfin.lt_top
  refine ⟨hInt, ?_⟩
  set f : UnipotentSliceQuotient k N r → YCo k N r → ℂ := fun q c => φ (gQ q.out.1 * yfull N r c) with hf
  have hmf : ∀ q, AEMeasurable (f q) (fundamentalBoxMeasure g N r D) := fun q => (hm q).aemeasurable
  have hFm : AEMeasurable (fun c => ∑' q, f q c) (fundamentalBoxMeasure g N r D) := AEMeasurable.tsum hmf
  have hFint : Integrable (fun c => ∑' q, f q c) (fundamentalBoxMeasure g N r D) := by
    refine ⟨hFm.aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_enorm]
    refine lt_of_le_of_lt (lintegral_mono fun c => enorm_tsum_le_tsum_enorm) hfin.lt_top
  have hlt : ∀ᵐ c ∂(fundamentalBoxMeasure g N r D), ∑' q, ‖f q c‖ₑ < ⊤ :=
    ae_lt_top' (AEMeasurable.tsum fun q => (hmf q).enorm) hfin
  have key : ∀ L : ℂ →L[ℝ] ℝ, (∀ z, ‖L z‖ₑ ≤ ‖z‖ₑ) →
      L (∫ c, ∑' q, f q c ∂(fundamentalBoxMeasure g N r D)) = L (∫ b, φ (ubA g N r b) ∂(bM g N r)) := by
    intro L hLb
    rw [← L.integral_comp_comm hInt, ← L.integral_comp_comm hFint]
    have hsum : ∀ᵐ c ∂(fundamentalBoxMeasure g N r D), L (∑' q, f q c) = ∑' q, L (f q c) := by
      filter_upwards [hlt] with c hc'
      have hsn : Summable fun q => ‖f q c‖₊ := by
        have : ∑' q, (‖f q c‖₊ : ℝ≥0∞) ≠ ⊤ := by simpa [enorm] using hc'.ne
        exact ENNReal.tsum_coe_ne_top_iff_summable.mp this
      exact L.map_tsum (Summable.of_nnnorm hsn)
    rw [integral_congr_ae hsum]
    refine real_eq (fun q c => L (f q c)) (fun b => L (φ (ubA g N r b)))
      (fun q => L.measurable.comp_aemeasurable (hmf q)) (L.integrable_comp hInt) ?_ ?_ ?_
    · exact ne_top_of_le_ne_top hfin (lintegral_mono fun c => ENNReal.tsum_le_tsum fun q => hLb _)
    · exact (app (fun z => ENNReal.ofReal (L z)) (ENNReal.measurable_ofReal.comp L.measurable)).2
    · exact (app (fun z => ENNReal.ofReal (-L z)) (ENNReal.measurable_ofReal.comp L.measurable.neg)).2
  apply Complex.ext
  · exact key Complex.reCLM fun z => by
      simp only [Complex.reCLM_apply]; rw [Real.enorm_eq_ofReal_abs, ← ofReal_norm_eq_enorm]
      exact ENNReal.ofReal_le_ofReal (Complex.abs_re_le_norm z)
  · exact key Complex.imCLM fun z => by
      simp only [Complex.imCLM_apply]; rw [Real.enorm_eq_ofReal_abs, ← ofReal_norm_eq_enorm]
      exact ENNReal.ofReal_le_ofReal (Complex.abs_im_le_norm z)

end ArtinGaloisProofs.RationalBoxUnfolding
