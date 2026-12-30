import Gln.ArtinConjecture.GaloisFields.LFunctions.SquareIntegralRepresentation.FiniteMonomialSets
set_option autoImplicit false
set_option maxHeartbeats 800000
open MeasureTheory Complex Filter
open scoped Classical ComplexConjugate
noncomputable section
namespace ArtinGaloisProofs.A6Flat
open ArtinGalois.AW ArtinGalois.AW.Places ArtinGalois.AW.TowerWithFamilies ArtinGalois.A6 ArtinGalois.LabelledConfigurationBounds ArtinGalois.A9 ArtinGalois.HankelTransformContinuation

set_option linter.unusedSectionVars false

theorem core (hMono : ArtinGalois.MeanValueSeriesProperties.Mono) (hMexp : ArtinGalois.MeanValueSeriesProperties.FormalExponentialProperties) (hPoly : ArtinGalois.MeanValueSeriesProperties.Poly) (hMeanStatement : ArtinGalois.MeanValueSeriesProperties.Mean)
    (hPoint : ArtinGalois.MeanValueSeriesProperties.Point) (hMI : ArtinGalois.CoefficientwiseIntegralClaims.MeanInt) (hPI : ArtinGalois.CoefficientwiseIntegralClaims.ProdInt)
    {B : Base} (c : Consts) (W : TowerWithFamilies B) (hW : W.Ax c) (i : W.Fam) (Y : Set (Option B.Form)) (hY : IsFormClass₂ B c.R Y)
    (e₂ e₃ e₄ : ℝ) (Kβ : ℝ) (hβ : ∀ p, β W c i e₂ p ∈ W.Len i Kβ ∧ β W c i e₂ (bar p) = star (β W c i e₂ p))
    (vdm : Bool) {h : ℕ} (ψ : Fin h → Option B.Form) (η : Fin h → ℝ → ℂ) (j : ℤ) (hψ : ∀ a, ψ a ∈ Y)
    (hFM : ∃ L : ℝ, 1 ≤ L ∧ ∀ (u : ℂ) (κ μ₁ μ₂ : B.P →₀ ℕ), u.re = σ W → L < len (κ + μ₁ + μ₂) →
      ∫ t, ArtinGalois.CoefficientwiseIntegralClaims.ParametricLineWeight W i vdm ψ η j 0 e₄ u t * mono (ArtinGalois.CoefficientwiseIntegralClaims.Θ W i ψ 0 u t) κ * mono (ArtinGalois.CoefficientwiseIntegralClaims.Θφ W i 0 u t) μ₁ *
        mono (ArtinGalois.CoefficientwiseIntegralClaims.Θψ W i ψ 0 u t) μ₂ = 0)
    (hQ0 : ∀ (y' : ℝ) (u : ℂ), u.re = σ W → 0 ≤ y' → y' ≤ c.y →
      Integrable (ArtinGalois.CoefficientwiseIntegralClaims.ParametricLineWeight W i vdm ψ η j y' e₄ u) ∧
        ∫ t, ArtinGalois.CoefficientwiseIntegralClaims.ParametricLineWeight W i vdm ψ η j y' e₄ u t = ηlo W i 0 * ss W.S vdm h ψ η j)
    (hKm : ∀ (y' : ℝ) (u : ℂ) (ν κ μ₁ μ₂ : B.P →₀ ℕ), u.re = σ W → 0 ≤ y' → y' ≤ c.y →
      (∀ p ∈ ν.support, W.X i ^ (1 / 2 : ℝ) < nm p) →
      ∫ t, ArtinGalois.CoefficientwiseIntegralClaims.ParametricLineWeight W i vdm ψ η j 0 e₄ u t * mono (ArtinGalois.CoefficientwiseIntegralClaims.Θ W i ψ 0 u t) ν * mono (ArtinGalois.CoefficientwiseIntegralClaims.Θ W i ψ 0 u t) κ *
          mono (ArtinGalois.CoefficientwiseIntegralClaims.Θφ W i 0 u t) μ₁ * mono (ArtinGalois.CoefficientwiseIntegralClaims.Θψ W i ψ 0 u t) μ₂ =
        if ArtinGalois.MonomialIntegralShift.Kept W c i ν then ∫ t, ArtinGalois.CoefficientwiseIntegralClaims.ParametricLineWeight W i vdm ψ η j y' e₄ u t * mono (ArtinGalois.MonomialIntegralShift.φp W i y' u t) ν *
          mono (ArtinGalois.CoefficientwiseIntegralClaims.Θ W i ψ y' u t) κ * mono (ArtinGalois.CoefficientwiseIntegralClaims.Θφ W i y' u t) μ₁ * mono (ArtinGalois.CoefficientwiseIntegralClaims.Θψ W i ψ y' u t) μ₂ else 0)
    (hLo : ∀ (y' : ℝ) (u : ℂ) (ν : B.P →₀ ℕ), u.re = σ W → 0 ≤ y' → y' ≤ c.y → ν ≠ 0 →
      (∀ p ∈ ν.support, W.X i ^ (1 / 2 : ℝ) < nm p) →
      ∫ t, ArtinGalois.CoefficientwiseIntegralClaims.ParametricLineWeight W i vdm ψ η j y' e₄ u t * mono (ArtinGalois.MonomialIntegralShift.φp W i y' u t) ν = 0)
    (hZ : ∀ (y' : ℝ) (u : ℂ) (ν κ μ₁ μ₂ : B.P →₀ ℕ), u.re = σ W → 0 ≤ y' → y' ≤ c.y →
      (∀ p ∈ ν.support, W.X i ^ (1 / 2 : ℝ) < nm p) → ¬ ArtinGalois.MonomialIntegralShift.Kept W c i ν →
      ∫ t, ArtinGalois.CoefficientwiseIntegralClaims.ParametricLineWeight W i vdm ψ η j y' e₄ u t * mono (ArtinGalois.MonomialIntegralShift.φp W i y' u t) ν * mono (ArtinGalois.CoefficientwiseIntegralClaims.Θ W i ψ y' u t) κ *
        mono (ArtinGalois.CoefficientwiseIntegralClaims.Θφ W i y' u t) μ₁ * mono (ArtinGalois.CoefficientwiseIntegralClaims.Θψ W i ψ y' u t) μ₂ = 0)
    (u u' : ℂ) (y' l M : ℝ) (f : W.Pt i → ℂ) (Θ₀ : B.P → ℂ) (hu : u.re = σ W) (hu' : u'.re = σ W) (hy : 0 ≤ y')
    (hyc : y' ≤ c.y) (hl : 1 ≤ l) (hf : f ∈ W.Len i l) (hΘ : ∀ p, ‖Θ₀ p‖ ≤ M * (nm p : ℝ) ^ (-c.ϑ / 2))
    (hΘs : Summable (fun p => ‖sh Θ₀ (y' + W.ι i / 2 : ℝ) p‖ ^ 2)) :
    (∀ k k', Integrable (ArtinGalois.CoefficientwiseIntegralClaims.flatBracketTerm W c i vdm ψ η j y' e₂ e₃ e₄ u u' f Θ₀ k k')) ∧
    W.mean i (fun z => f z * Flat W c i vdm ψ η j e₂ e₃ e₄ u u' z) Θ₀ =
      ∑ k ∈ Finset.range (2 * c.A + 1), ∑ k' ∈ Finset.range (2 * c.A + 1),
        (-1) ^ (k + k') / ((k.factorial : ℂ) * k'.factorial) *
          ∫ t, ArtinGalois.CoefficientwiseIntegralClaims.flatBracketTerm W c i vdm ψ η j y' e₂ e₃ e₄ u u' f Θ₀ k k' t := by
  obtain ⟨hM1, hM2, -⟩ := hMono B.toPlaces hW.pl
  have hn : ∀ p : B.P, 2 ≤ nm p := fun p => (hM1 p).2.2.2
  have hnm : ∀ p : B.P, 1 ≤ nm p := fun p => le_trans one_le_two (hn p)
  have hPax := hW.pl
  have hA3 := hW.a3
  have hι : 0 < W.ι i := by
    unfold TowerWithFamilies.ι TowerWithFamilies.𝓛
    have : 0 < Real.log (W.T i) := Real.log_pos (by linarith [hW.T1 i])
    positivity
  have hϑ : 0 ≤ c.ϑ := by unfold Consts.ϑ; positivity
  have hcy : 0 ≤ c.y := by unfold Consts.y; linarith
  obtain ⟨K, hK, hFb⟩ := exists_Fb_le_mul_rpow W c ψ hW Y hY hψ
  set Lb := max 1 Kβ with hLbd
  have hLb : 1 ≤ Lb := le_max_left _ _
  have hβL : ∀ p, β W c i e₂ p ∈ W.Len i Lb := fun p => mem_len_of_le W c i hPoly hPax hA3 (le_max_right _ _) (hβ p).1
  have hxs : ∀ p g, W.x i (bar p) g = conj (W.x i p g) := fun p g => (((hPoly B c W hPax hA3).2 i).2.2.1 p g).1
  have hβs : ∀ p, β W c i e₂ (bar p) = star (β W c i e₂ p) := fun p => (hβ p).2
  obtain ⟨o, -, -, hall⟩ := hPoint B c W hW i
  have hmean : ∀ (F : W.Pt i → ℂ) a, W.mean i F a = W.placewiseMean i (fun g => F (o, g)) a := fun F a => (hall F).2.2.1 a
  obtain ⟨L, hL, hF⟩ := hFM
  have hfin : ∀ Y : ℝ, {μ : B.P →₀ ℕ | (len μ : ℝ) ≤ Y}.Finite := fun Y => (hM2 Y).2
  obtain ⟨S, hS⟩ := exists_finset_mem_iff_len_le hfin L
  obtain ⟨S₂, hS₂⟩ := exists_finset_mem_iff_len_le hfin (L * L)
  have hParameterPos : 0 < W.T i ^ e₃ := Real.rpow_pos_of_pos (by linarith [hW.T1 i]) _
  obtain ⟨SY, hSY'⟩ := exists_finset_mem_iff_len_le hfin (3 * W.T i ^ e₃)
  have hSY : ∀ μ ∉ SY, η₀ (Real.log (len μ / W.T i ^ e₃)) = 0 := fun μ hμ =>
    η₀_log_zero _ hParameterPos _ (by rw [hSY'] at hμ; push Not at hμ; exact hμ)
  have hP₀fin : {p : B.P | W.X i ^ (1 / 2 : ℝ) < nm p ∧ (nm p : ℝ) ≤ W.X i ^ c.A}.Finite :=
    ((hM2 (W.X i ^ c.A)).1).subset (fun p hp => hp.2)
  set P₀ := hP₀fin.toFinset with hP₀d
  have hP₀ : ∀ p, p ∈ P₀ ↔ W.X i ^ (1 / 2 : ℝ) < nm p ∧ (nm p : ℝ) ≤ W.X i ^ c.A := fun p => by
    rw [hP₀d, Set.Finite.mem_toFinset]; rfl
  set TT := (Finset.range (2 * c.A + 1)).biUnion fun k => P₀.finsuppAntidiag k with hTTd
  have hTT : ∀ ν, ν ∈ TT ↔ ArtinGalois.MonomialIntegralShift.Kept W c i ν := by
    intro ν
    rw [hTTd, Finset.mem_biUnion]
    simp only [Finset.mem_range, Finset.mem_finsuppAntidiag', ArtinGalois.MonomialIntegralShift.Kept]
    constructor
    · rintro ⟨k, hk, hsum, hsupp⟩
      exact ⟨fun p hp => (hP₀ p).1 (hsupp hp), by omega⟩
    · rintro ⟨h1, h2⟩
      exact ⟨_, by omega, rfl, fun p hp => (hP₀ p).2 (h1 p hp)⟩
  have hTTdg : ∀ ν ∈ TT, dg ν ≤ 2 * c.A := fun ν hν => ((hTT ν).1 hν).2
  have hbigTT : ∀ ν ∈ TT, ∀ p ∈ ν.support, W.X i ^ (1 / 2 : ℝ) < nm p := fun ν hν p hp =>
    (((hTT ν).1 hν).1 p hp).1
  have hbigN : ∀ (k : ℕ) (ν : B.P →₀ ℕ), ν ∈ P₀.finsuppAntidiag k → ∀ p ∈ ν.support, W.X i ^ (1 / 2 : ℝ) < nm p :=
    fun k ν hν p hp => ((hP₀ p).1 ((Finset.mem_finsuppAntidiag.mp hν).2 hp)).1
  have hF' : ∀ (u : ℂ) (κ μ₁ μ₂ : B.P →₀ ℕ), u.re = σ W → L < len (κ + μ₁ + μ₂) →
      ∫ t, ArtinGalois.CoefficientwiseIntegralClaims.ParametricLineWeight W i vdm ψ η j 0 e₄ u t * mono (ArtinGalois.CoefficientwiseIntegralClaims.Θ W i ψ 0 u t) κ * mono (ArtinGalois.CoefficientwiseIntegralClaims.Θφ W i 0 u t) μ₁ *
        mono (ArtinGalois.CoefficientwiseIntegralClaims.Θψ W i ψ 0 u t) μ₂ = 0 := hF
  have hX := side_valid W c i vdm ψ η j e₄ hn hι.le y' u hu hy hyc L TT hTT hKm hZ hF'
    (hQ0 0 u hu le_rfl hcy).1 (hQ0 y' u hu hy hyc).1
  have hX' := side_valid W c i vdm ψ η j e₄ hn hι.le y' u' hu' hy hyc L TT hTT hKm hZ hF'
    (hQ0 0 u' hu' le_rfl hcy).1 (hQ0 y' u' hu' hy hyc).1
  have hF0 : ∀ u : ℂ, u.re = σ W → ∀ κ : B.P →₀ ℕ, L < len κ →
      ∫ t, ArtinGalois.CoefficientwiseIntegralClaims.ParametricLineWeight W i vdm ψ η j 0 e₄ u t * mono (ArtinGalois.CoefficientwiseIntegralClaims.Θ W i ψ 0 u t) κ = 0 := by
    intro u hu κ hκ
    have := hF u κ 0 0 hu (by simpa using hκ)
    simpa [mono_zero] using this
  obtain ⟨hFu, -⟩ := fam_side W c i vdm ψ η j e₄ hn hι.le hϑ K hK hFb u L (hQ0 0 u hu le_rfl hcy).1 (hF0 u hu)
  obtain ⟨hFu', hFc⟩ := fam_side W c i vdm ψ η j e₄ hn hι.le hϑ K hK hFb u' L (hQ0 0 u' hu' le_rfl hcy).1 (hF0 u' hu')
  have hw := (summable_Fb_mul_rpow_sq W c ψ hW Y hY hψ (W.ι i) hι hn).mul_left 4
  have hLHS := lhs_eq W c i vdm ψ η j e₂ e₃ e₄ hMI hMexp hPI hPoly hMeanStatement hPax hW o hmean Y hY hψ hn hnm hι hϑ K hK
    hFb hxs hβs Lb hLb hβL y' hy u u' L hL S S₂ hS hS₂ hFu hFu' hFc _ hw
    (fun t t' p => prod_major W i ψ hn hι.le u u' t t' p) TT hTTdg hX hX' SY hSY (hQ0 0 u hu le_rfl hcy).2
    (hQ0 0 u' hu' le_rfl hcy).2 f l hl hf Θ₀ M hΘ hΘs
  have hFt := fun ν₁ ν₂ => Ftf_mem W c i e₂ hPoly hPax hA3 Lb hLb hβL f l hf ν₁ ν₂ o
  have hTint : ∀ (q : Fin 4) (ν₁ ν₂ : B.P →₀ ℕ), (∀ p ∈ ν₁.support, W.X i ^ (1 / 2 : ℝ) < nm p) →
      (∀ p ∈ ν₂.support, W.X i ^ (1 / 2 : ℝ) < nm p) →
      Integrable (TermOnShiftedLines W c i vdm ψ η j e₂ e₄ y' u u' f Θ₀ (termKindData SY (W.T i ^ e₃) q) ν₁ ν₂) (volume.prod volume) :=
    fun q ν₁ ν₂ h₁ h₂ => (termwise_mean_integral W c i vdm ψ η j e₂ e₄ hMI hMexp hPax hA3 o hmean hW Y hY hψ hn hnm hι hϑ K hK
      hFb y' hy u u' _ TT L hL hX hX' S₂ hS₂ (termKindData SY _ q) (norm_termKindData_fst_le_one SY _ q) (norm_termKindData_snd_le_one SY _ q) ν₁ ν₂ h₁ h₂ Θ₀ M hΘ hΘs f _
      (one_le_mul_of_one_le_of_one_le hl (one_le_mul_of_one_le_of_one_le (one_le_pow₀ hLb) (one_le_pow₀ hLb)))
      (hFt ν₁ ν₂)).1
  have ha : ∀ (t : LineParameters h × LineParameters h) p, ‖ArtinGalois.CoefficientwiseIntegralClaims.Θ W i ψ y' u t.1 p‖ ≤ (2 * K) * (nm p : ℝ) ^ (-c.ϑ / 2) :=
    fun t p => Θ_decay W c i ψ hn hι.le hϑ K hK hFb y' hy u t.1 p
  have ha' : ∀ (t : LineParameters h × LineParameters h) p, ‖st (ArtinGalois.CoefficientwiseIntegralClaims.Θ W i ψ y' u' t.2) p‖ ≤ (2 * K) * (nm p : ℝ) ^ (-c.ϑ / 2) := by
    intro t p
    have := Θ_decay W c i ψ hn hι.le hϑ K hK hFb y' hy u' t.2 (bar p)
    rw [ArtinGaloisProofs.A6Flat.norm_bar₃] at this
    simpa [st] using this
  have hpt : ∀ k k' (t : LineParameters h × LineParameters h), (-1) ^ (k + k') / ((k.factorial : ℂ) * k'.factorial) *
      ArtinGalois.CoefficientwiseIntegralClaims.flatBracketTerm W c i vdm ψ η j y' e₂ e₃ e₄ u u' f Θ₀ k k' t =
      ∑ ν₁ ∈ P₀.finsuppAntidiag k, ∑ ν₂ ∈ P₀.finsuppAntidiag k', ∑ q : Fin 4,
        (termKindData SY (W.T i ^ e₃) q).sg * TermOnShiftedLines W c i vdm ψ η j e₂ e₄ y' u u' f Θ₀ (termKindData SY (W.T i ^ e₃) q) ν₁ ν₂ t :=
    fun k k' t => rightSide_term_pointwise W c i vdm ψ η j e₂ e₃ e₄ hMeanStatement hPax hA3 o hmean hn P₀ hP₀ f l hl Lb hLb hFt SY hSY y' u u'
      Θ₀ t k k' M (2 * K) hΘ (ha t) (ha' t)
  have hc0 : ∀ k k' : ℕ, (-1) ^ (k + k') / ((k.factorial : ℂ) * k'.factorial) ≠ 0 := fun k k' =>
    div_ne_zero (pow_ne_zero _ (by norm_num)) (mul_ne_zero (by exact_mod_cast k.factorial_ne_zero)
      (by exact_mod_cast k'.factorial_ne_zero))
  have hsumint : ∀ k k', Integrable (fun t => ∑ ν₁ ∈ P₀.finsuppAntidiag k, ∑ ν₂ ∈ P₀.finsuppAntidiag k', ∑ q : Fin 4,
      (termKindData SY (W.T i ^ e₃) q).sg * TermOnShiftedLines W c i vdm ψ η j e₂ e₄ y' u u' f Θ₀ (termKindData SY (W.T i ^ e₃) q) ν₁ ν₂ t)
      (volume.prod volume) := fun k k' =>
    integrable_finsetSum _ fun ν₁ h₁ => integrable_finsetSum _ fun ν₂ h₂ => integrable_finsetSum _ fun q _ =>
      (hTint q ν₁ ν₂ (hbigN k ν₁ h₁) (hbigN k' ν₂ h₂)).const_mul _
  have hbrk : ∀ k k', ArtinGalois.CoefficientwiseIntegralClaims.flatBracketTerm W c i vdm ψ η j y' e₂ e₃ e₄ u u' f Θ₀ k k' = fun t =>
      ((-1) ^ (k + k') / ((k.factorial : ℂ) * k'.factorial))⁻¹ * ∑ ν₁ ∈ P₀.finsuppAntidiag k,
        ∑ ν₂ ∈ P₀.finsuppAntidiag k', ∑ q : Fin 4,
          (termKindData SY (W.T i ^ e₃) q).sg * TermOnShiftedLines W c i vdm ψ η j e₂ e₄ y' u u' f Θ₀ (termKindData SY (W.T i ^ e₃) q) ν₁ ν₂ t := by
    intro k k'; funext t
    rw [← hpt, ← mul_assoc, inv_mul_cancel₀ (hc0 k k'), one_mul]
  refine ⟨fun k k' => by rw [hbrk]; exact (hsumint k k').const_mul _, ?_⟩
  have hI : ∀ k k', (-1) ^ (k + k') / ((k.factorial : ℂ) * k'.factorial) *
      ∫ t, ArtinGalois.CoefficientwiseIntegralClaims.flatBracketTerm W c i vdm ψ η j y' e₂ e₃ e₄ u u' f Θ₀ k k' t =
      ∑ ν₁ ∈ P₀.finsuppAntidiag k, ∑ ν₂ ∈ P₀.finsuppAntidiag k', ∑ q : Fin 4,
        (termKindData SY (W.T i ^ e₃) q).sg *
          ∫ t, TermOnShiftedLines W c i vdm ψ η j e₂ e₄ y' u u' f Θ₀ (termKindData SY (W.T i ^ e₃) q) ν₁ ν₂ t ∂(volume.prod volume) := by
    intro k k'
    rw [← integral_const_mul]
    show ∫ t, (-1) ^ (k + k') / ((k.factorial : ℂ) * k'.factorial) *
      ArtinGalois.CoefficientwiseIntegralClaims.flatBracketTerm W c i vdm ψ η j y' e₂ e₃ e₄ u u' f Θ₀ k k' t ∂(volume.prod volume) = _
    simp only [hpt]
    rw [integral_finsetSum _ fun ν₁ h₁ => integrable_finsetSum _ fun ν₂ h₂ => integrable_finsetSum _ fun q _ =>
      (hTint q ν₁ ν₂ (hbigN k ν₁ h₁) (hbigN k' ν₂ h₂)).const_mul _]
    refine Finset.sum_congr rfl fun ν₁ h₁ => ?_
    rw [integral_finsetSum _ fun ν₂ h₂ => integrable_finsetSum _ fun q _ =>
      (hTint q ν₁ ν₂ (hbigN k ν₁ h₁) (hbigN k' ν₂ h₂)).const_mul _]
    refine Finset.sum_congr rfl fun ν₂ h₂ => ?_
    rw [integral_finsetSum _ fun q _ => (hTint q ν₁ ν₂ (hbigN k ν₁ h₁) (hbigN k' ν₂ h₂)).const_mul _]
    refine Finset.sum_congr rfl fun q _ => ?_
    rw [integral_const_mul]
  simp only [hI]
  rw [hLHS]
  have hdisj : ((Finset.range (2 * c.A + 1) : Finset ℕ) : Set ℕ).PairwiseDisjoint fun k => P₀.finsuppAntidiag k := by
    intro k _ k' _ hkk'
    refine Finset.disjoint_left.mpr fun ν h h' => hkk' ?_
    rw [← dg_eq_of_mem_finsuppAntidiag P₀ k ν h, ← dg_eq_of_mem_finsuppAntidiag P₀ k' ν h']
  set g : (B.P →₀ ℕ) → (B.P →₀ ℕ) → ℂ := fun ν₁ ν₂ => ∑ q : Fin 4, (termKindData SY (W.T i ^ e₃) q).sg *
    ∫ t, TermOnShiftedLines W c i vdm ψ η j e₂ e₄ y' u u' f Θ₀ (termKindData SY (W.T i ^ e₃) q) ν₁ ν₂ t ∂(volume.prod volume) with hg
  have hR : ∑ k ∈ Finset.range (2 * c.A + 1), ∑ k' ∈ Finset.range (2 * c.A + 1),
      ∑ ν₁ ∈ P₀.finsuppAntidiag k, ∑ ν₂ ∈ P₀.finsuppAntidiag k', g ν₁ ν₂ = ∑ ν₁ ∈ TT, ∑ ν₂ ∈ TT, g ν₁ ν₂ := by
    rw [hTTd, Finset.sum_biUnion hdisj]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun ν₁ _ => ?_
    rw [Finset.sum_biUnion hdisj]
  rw [hR]
  have hL' : ∀ q : Fin 4, ∑ ν₁ ∈ TT, ∑ ν₂ ∈ TT,
      ((termKindData SY (W.T i ^ e₃) q).l₁ ^ dg ν₁ * (termKindData SY (W.T i ^ e₃) q).l₂ ^ dg ν₂) *
        ∫ t, TermOnShiftedLines W c i vdm ψ η j e₂ e₄ y' u u' f Θ₀ (termKindData SY (W.T i ^ e₃) q) ν₁ ν₂ t ∂(volume.prod volume) =
      ∑ ν₁ ∈ TT, ∑ ν₂ ∈ TT,
        ∫ t, TermOnShiftedLines W c i vdm ψ η j e₂ e₄ y' u u' f Θ₀ (termKindData SY (W.T i ^ e₃) q) ν₁ ν₂ t ∂(volume.prod volume) := by
    intro q
    refine Finset.sum_congr rfl fun ν₁ h₁ => Finset.sum_congr rfl fun ν₂ h₂ => ?_
    exact low_term W c i vdm ψ η j e₂ e₄ SY (W.T i ^ e₃) y' u u' f Θ₀ ν₁ ν₂
      (fun hne => hLo y' u ν₁ hu hy hyc hne (hbigTT _ h₁)) (fun hne => hLo y' u' ν₂ hu' hy hyc hne (hbigTT _ h₂)) q
  simp only [hL', Finset.mul_sum, hg]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun ν₁ _ => ?_
  rw [Finset.sum_comm]

end ArtinGaloisProofs.A6Flat
