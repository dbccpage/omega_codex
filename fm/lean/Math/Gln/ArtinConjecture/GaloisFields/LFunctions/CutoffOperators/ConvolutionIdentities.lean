import Gln.ArtinConjecture.GaloisFields.LFunctions.CutoffOperators.ExponentialSumProduct
set_option autoImplicit false
open MeasureTheory Complex Real
open scoped Classical ContDiff
noncomputable section
namespace ArtinGaloisProofs.CutoffOperatorEstimate
open ArtinGalois.AW ArtinGalois.AW.Places ArtinGalois.AW.TowerWithFamilies ArtinGalois.A9 ArtinGalois.LabelledConfigurationBounds ArtinGalois.HankelTransformContinuation

variable {B : Base} (W : TowerWithFamilies B) (i : W.Fam)

lemma isExponentialSumOnLine_add {α β : Type} (σ : ℝ) (s : Finset α) (ν : α → ℝ) (f : α → ℂ) (F : ℂ → ℂ)
    (t : Finset β) (ν' : β → ℝ) (g : β → ℂ) (G : ℂ → ℂ) (hF : IsExponentialSumOnLine σ s ν f F) (hG : IsExponentialSumOnLine σ t ν' g G) :
    IsExponentialSumOnLine σ (s.disjSum t) (Sum.elim ν ν') (Sum.elim f g) (fun u => F u + G u) := by
  intro u hu
  simp only
  rw [Finset.sum_disjSum, hF u hu, hG u hu]
  simp

lemma two_le_aa : 2 ≤ aa B := by unfold aa; omega

lemma ηP_mul_one (x y : ℝ) (hl : 1 ≤ lX W i) (hxy : x + 1 ≤ y) (hx : 0 ≤ x) (ν : ℝ) (hν : 0 ≤ ν) :
    ηP W i y ν * ηP W i x ν = ηP W i x ν := by
  by_cases h : ν ≤ y * lX W i
  · rw [ηP_one W i y ν hν h, one_mul]
  · rw [ηP_zero_above W i x ν (by nlinarith), mul_zero]

section fields2
variable (c : Consts) (e₂ e₄ : ℝ) (vdm : Bool) {h : ℕ} (ψ : Fin h → Option B.Form) (η : Fin h → ℝ → ℂ) (j : ℤ)
  (z : W.Pt i) (hM : ArtinGalois.MeanValueSeriesProperties.Mono) (hA : B.toPlaces.HasBoundedNormMultiplicity) (hG : Grid) (hn : 1 ≤ ng W i) (hl : 1 ≤ lX W i)
  (hfreq : 3 * ((A₁ B : ℝ) * lX W i) + 10 * (aa B : ℝ) * lX W i + 10 < π * ng W i)
  (Kc Cc : ℝ) (hCr : ∀ x : ℕ, x ≤ 3 * aa B + 5 → ∀ Φ ∈ [V0 W c i e₂, V0i W c i e₂, BiasedQuadraticExpSeries W c i e₂],
    ExpSum (σ W) (A₁ B * lX W i) (Kc * W.X i ^ Cc) fun u => act W i (ηP W i x) Φ u z)
include hM hA hG hn hl hfreq hCr

lemma A1_le : (A₁ B : ℝ) * lX W i < π * ng W i := by
  have : (0 : ℝ) ≤ aa B * lX W i := by positivity
  have : (0 : ℝ) ≤ A₁ B * lX W i := by positivity
  linarith

lemma one_add_mul_lX_lt_pi_mul_ng (x : ℝ) (hx0 : 0 ≤ x) (hx : x ≤ 3 * aa B + 5) : 1 + x * lX W i < π * ng W i := by
  have h1 : (0 : ℝ) ≤ A₁ B * lX W i := by positivity
  have h2 : (2 : ℝ) ≤ aa B := by exact_mod_cast two_le_aa
  have h3 : x * lX W i ≤ (3 * aa B + 5) * lX W i := mul_le_mul_of_nonneg_right hx (by linarith)
  nlinarith

lemma exists_ES_act_abs_le_mul_lX (x : ℕ) (hx : x ≤ 3 * aa B + 5) (Φ : MvPowerSeries B.P (W.Pt i → ℂ))
    (hΦ : Φ ∈ [V0 W c i e₂, V0i W c i e₂, BiasedQuadraticExpSeries W c i e₂]) :
    ∃ (s : Finset ℝ) (f : ℝ → ℂ), IsExponentialSumOnLine (σ W) s id f (fun u => act W i (ηP W i x) Φ u z) ∧
      ∀ ν ∈ s, |id ν| ≤ A₁ B * lX W i := by
  obtain ⟨s, f, h1, h2, -⟩ := exists_isExponentialSumOnLine_of_expSum _ _ _ _ (hCr x hx Φ hΦ)
  exact ⟨s, f, h1, h2⟩

lemma abs_freq_lt_pi_mul (ν : ℝ) (h : |id ν| ≤ A₁ B * lX W i) : |id ν| < π * ng W i :=
  lt_of_le_of_lt h (A1_le W i c e₂ z hM hA hG hn hl hfreq Kc Cc hCr)

lemma abs_add_freq_lt_pi_mul (ν ν' : ℝ) (h : |ν| ≤ A₁ B * lX W i) (h' : |ν'| ≤ A₁ B * lX W i) : |ν + ν'| < π * ng W i := by
  have : (0 : ℝ) ≤ aa B * lX W i := by positivity
  have : (0 : ℝ) ≤ A₁ B * lX W i := by positivity
  calc |ν + ν'| ≤ |ν| + |ν'| := abs_add_le _ _
    _ < π * ng W i := by linarith

lemma conv_xa (t k : ℤ) :
    HasSum (fun m => kap (ηP W i (aa B)) (ng W i) m * gridValuesAtThreeAAddThree W i c e₂ z t (k + m)) (gridValuesAtA W i c e₂ z t k) := by
  have h3 : (3 * aa B + 3 : ℝ) = ((3 * aa B + 3 : ℕ) : ℝ) := by push_cast; ring
  obtain ⟨s, f, hF, hs⟩ := exists_ES_act_abs_le_mul_lX W i c e₂ z hM hA hG hn hl hfreq Kc Cc hCr (3 * aa B + 3) (by omega)
    (BiasedQuadraticExpSeries W c i e₂) (by simp)
  have ha : (0 : ℝ) ≤ aa B * lX W i := by positivity
  have hc := conv_P W i hG (aa B) ha hn
    (one_add_mul_lX_lt_pi_mul_ng W i c e₂ z hM hA hG hn hl hfreq Kc Cc hCr _ (by positivity) (by linarith)) s id f _ hF
    (fun ν hν => abs_freq_lt_pi_mul W i c e₂ z hM hA hG hn hl hfreq Kc Cc hCr ν (hs ν hν)) t k
  have e1 : gridValuesAtA W i c e₂ z t k = op (ηP W i (aa B)) (fun u => act W i (ηP W i ((3 * aa B + 3 : ℕ) : ℝ)) (BiasedQuadraticExpSeries W c i e₂) u z)
      (gp W i t k) := by
    unfold gridValuesAtA CutoffExpSeriesValue
    apply act_op hM W hA i _ _ ((3 * aa B + 3 : ℕ) * lX W i + 1) (ηP_hint W i _ ha) (fourier_inversion_cutoff W i _ ha)
    · intro x hx; exact ηP_zero_above W i _ x (by push_cast at hx ⊢; nlinarith)
    · intro x hx; exact ηP_zero_above W i _ x hx
    · intro x hx; exact ηP_mul_one W i _ _ hl (by push_cast; linarith) (by positivity) x hx
  rw [e1]
  convert hc using 3 with m
  simp only [gridValuesAtThreeAAddThree, CutoffExpSeriesValue, h3]


lemma coeff_zero_Ws_eq_one : MvPowerSeries.coeff 0 (BiasedQuadraticExpSeries W c i e₂) z = 1 := by
  unfold BiasedQuadraticExpSeries
  rw [coeff_formalExp_eq_sum_range_sum]
  simp

omit hfreq in
lemma conv_one (hfreq : 3 * ((A₁ B : ℝ) * lX W i) + 10 * (aa B : ℝ) * lX W i + 10 < π * ng W i) (t : ℤ) :
    HasSum (fun m => kap χ (ng W i) m * gridValuesAtA W i c e₂ z t (0 + m)) 1 := by
  obtain ⟨s, f, hF, hs⟩ := exists_ES_act_abs_le_mul_lX W i c e₂ z hM hA hG hn hl hfreq Kc Cc hCr (aa B) (by omega)
    (BiasedQuadraticExpSeries W c i e₂) (by simp)
  have h2 : (2 : ℝ) ≤ aa B := by exact_mod_cast two_le_aa
  have hc := conv_χ W i hG hn (by nlinarith [Real.pi_gt_three, (by exact_mod_cast hn : (1:ℝ) ≤ ng W i)]) s id f _ hF
    (fun ν hν => abs_freq_lt_pi_mul W i c e₂ z hM hA hG hn hl hfreq Kc Cc hCr ν (hs ν hν)) t 0
  have e1 : op χ (fun u => act W i (ηP W i (aa B)) (BiasedQuadraticExpSeries W c i e₂) u z) (gp W i t 0) = 1 :=
    op_const hM W hA i _ (aa B * lX W i + 1) (by positivity) (fun x hx => ηP_zero_above W i _ x hx)
      (ηP_one W i _ 0 le_rfl (by positivity)) _ z (coeff_zero_Ws_eq_one W i c e₂ z hM hA hG hn hl hfreq Kc Cc hCr) _
  rw [e1] at hc
  exact hc

lemma conv_I (t k : ℤ) :
    HasSum (fun m => kap (ηP W i (aa B - 1)) (ng W i) m * (SeriesCutoffValue W i c e₂ z (gp W i t (k + m)) * gridValuesAtA W i c e₂ z t (k + m)))
      (innerOperatorValue W i c e₂ z (gp W i t k)) := by
  obtain ⟨s, f, hF, hs⟩ := exists_ES_act_abs_le_mul_lX W i c e₂ z hM hA hG hn hl hfreq Kc Cc hCr (aa B) (by omega)
    (V0 W c i e₂) (by simp)
  obtain ⟨s', f', hF', hs'⟩ := exists_ES_act_abs_le_mul_lX W i c e₂ z hM hA hG hn hl hfreq Kc Cc hCr (aa B) (by omega)
    (BiasedQuadraticExpSeries W c i e₂) (by simp)
  have hP := isExponentialSumOnLine_mul (σ W) s id f _ s' id f' _ hF hF'
  have h2 : (2 : ℝ) ≤ aa B := by exact_mod_cast two_le_aa
  have ha : (0 : ℝ) ≤ (aa B - 1) * lX W i := by nlinarith
  have hA1 : ((A₁ B : ℝ)) * lX W i + (A₁ B : ℝ) * lX W i < π * ng W i := by
    have : (0 : ℝ) ≤ aa B * lX W i := by positivity
    have : (0 : ℝ) ≤ A₁ B * lX W i := by positivity
    linarith
  have hc := conv_P W i hG (aa B - 1) ha hn
    (one_add_mul_lX_lt_pi_mul_ng W i c e₂ z hM hA hG hn hl hfreq Kc Cc hCr _ (by linarith) (by linarith)) _ _ _ _ hP (by
      intro p hp
      rw [Finset.mem_product] at hp
      exact abs_add_freq_lt_pi_mul W i c e₂ z hM hA hG hn hl hfreq Kc Cc hCr _ _ (hs p.1 hp.1) (hs' p.2 hp.2)) t k
  exact hc


lemma abs_add_add_freq_lt_pi_mul (ν ν' ν'' : ℝ) (h : |ν| ≤ A₁ B * lX W i) (h' : |ν'| ≤ A₁ B * lX W i) (h'' : |ν''| ≤ A₁ B * lX W i) :
    |ν + (ν' + ν'')| < π * ng W i := by
  have : (0 : ℝ) ≤ aa B * lX W i := by positivity
  have : (0 : ℝ) ≤ A₁ B * lX W i := by positivity
  calc |ν + (ν' + ν'')| ≤ |ν| + (|ν'| + |ν''|) := (abs_add_le _ _).trans (add_le_add le_rfl (abs_add_le _ _))
    _ < π * ng W i := by linarith

lemma conv_O (x : ℕ) (hx : x ≤ 3 * aa B + 4) (t k : ℤ) :
    HasSum (fun m => kap (ηP W i x) (ng W i) m * (InverseSeriesCutoffValue W i c e₂ z x (gp W i t (k + m)) * innerOperatorValue W i c e₂ z (gp W i t (k + m))))
      (CutoffProductGrid W i c e₂ z x t k) := by
  obtain ⟨s, f, hF, hs⟩ := exists_ES_act_abs_le_mul_lX W i c e₂ z hM hA hG hn hl hfreq Kc Cc hCr (aa B) (by omega)
    (V0 W c i e₂) (by simp)
  obtain ⟨s', f', hF', hs'⟩ := exists_ES_act_abs_le_mul_lX W i c e₂ z hM hA hG hn hl hfreq Kc Cc hCr (aa B) (by omega)
    (BiasedQuadraticExpSeries W c i e₂) (by simp)
  obtain ⟨s'', f'', hF'', hs''⟩ := exists_ES_act_abs_le_mul_lX W i c e₂ z hM hA hG hn hl hfreq Kc Cc hCr (x + 1) (by omega)
    (V0i W c i e₂) (by simp)
  have h2 : (2 : ℝ) ≤ aa B := by exact_mod_cast two_le_aa
  have ha : (0 : ℝ) ≤ (aa B - 1) * lX W i := by nlinarith
  have hI := isExponentialSumOnLine_cutoffOperator _ (ηP_hint W i _ ha) (fourier_inversion_cutoff W i _ ha) (σ W) _ _ _ _ (isExponentialSumOnLine_mul (σ W) s id f _ s' id f' _ hF hF')
  have hAF : IsExponentialSumOnLine (σ W) s'' id f'' (InverseSeriesCutoffValue W i c e₂ z x) := by
    have e : (InverseSeriesCutoffValue W i c e₂ z x) = (fun u => act W i (ηP W i ((x + 1 : ℕ) : ℝ)) (V0i W c i e₂) u z) := by
      funext u; simp only [InverseSeriesCutoffValue]; push_cast; rfl
    rw [e]; exact hF''
  have hP := isExponentialSumOnLine_mul (σ W) _ _ _ _ _ _ _ _ hAF hI
  have hx0 : (0 : ℝ) ≤ (x : ℝ) * lX W i := by positivity
  have hc := conv_P W i hG x hx0 hn
    (one_add_mul_lX_lt_pi_mul_ng W i c e₂ z hM hA hG hn hl hfreq Kc Cc hCr _ (by positivity) (by exact_mod_cast (by omega : x ≤ 3 * aa B + 5)))
    _ _ _ _ hP (by
      intro p hp
      rw [Finset.mem_product, Finset.mem_product] at hp
      exact abs_add_add_freq_lt_pi_mul W i c e₂ z hM hA hG hn hl hfreq Kc Cc hCr _ _ _ (hs'' p.1 hp.1) (hs p.2.1 hp.2.1) (hs' p.2.2 hp.2.2)) t k
  exact hc

lemma conv_91 (hCr2 : ∀ ζ ∈ [ηlo W i, ηhi W i], ExpSum (σ W) (A₁ B * lX W i) (Kc * W.X i ^ Cc)
    fun u => CenteredKernelCutoff W c i vdm ψ η j e₂ e₄ ζ u z) (t k : ℤ) :
    HasSum (fun m => kap (ηP W i (aa B)) (ng W i) m *
      ((lowPartGrid W i c e₂ e₄ vdm ψ η j z t (k + m) + highPartGrid W i c e₂ e₄ vdm ψ η j z t (k + m)) * gridValuesAtThreeAAddThree W i c e₂ z t (k + m)))
      (cutoffSumGrid W i c e₂ e₄ vdm ψ η j z t k) := by
  obtain ⟨s, f, hF, hs, -⟩ := exists_isExponentialSumOnLine_of_expSum _ _ _ _ (hCr2 (ηlo W i) (by simp))
  obtain ⟨s', f', hF', hs', -⟩ := exists_isExponentialSumOnLine_of_expSum _ _ _ _ (hCr2 (ηhi W i) (by simp))
  have h3 : (3 * aa B + 3 : ℝ) = ((3 * aa B + 3 : ℕ) : ℝ) := by push_cast; ring
  obtain ⟨s'', f'', hF'', hs''⟩ := exists_ES_act_abs_le_mul_lX W i c e₂ z hM hA hG hn hl hfreq Kc Cc hCr (3 * aa B + 3) (by omega)
    (BiasedQuadraticExpSeries W c i e₂) (by simp)
  have hS := isExponentialSumOnLine_add (σ W) s id f _ s' id f' _ hF hF'
  have hW3 : IsExponentialSumOnLine (σ W) s'' id f'' (fun v => CutoffExpSeriesValue W c i e₂ (3 * aa B + 3) v z) := by
    rw [h3]; exact hF''
  have hP := isExponentialSumOnLine_mul (σ W) _ _ _ _ _ _ _ _ hS hW3
  have ha : (0 : ℝ) ≤ aa B * lX W i := by positivity
  have hc := conv_P W i hG (aa B) ha hn
    (one_add_mul_lX_lt_pi_mul_ng W i c e₂ z hM hA hG hn hl hfreq Kc Cc hCr _ (by positivity) (by linarith)) _ _ _ _ hP (by
      intro p hp
      rw [Finset.mem_product] at hp
      have h1 : |Sum.elim (id : ℝ → ℝ) id p.1| ≤ A₁ B * lX W i := by
        rcases p with ⟨a | a, b⟩
        · simp only [Finset.mem_disjSum] at hp; exact hs a (by simpa using hp.1)
        · simp only [Finset.mem_disjSum] at hp; exact hs' a (by simpa using hp.1)
      exact abs_add_freq_lt_pi_mul W i c e₂ z hM hA hG hn hl hfreq Kc Cc hCr _ _ h1 (hs'' p.2 hp.2)) t k
  exact hc

end fields2
end ArtinGaloisProofs.CutoffOperatorEstimate
