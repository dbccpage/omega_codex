import Gln.ArtinConjecture.GaloisFields.LFunctions.CutoffOperators.ConvolutionIdentities
set_option autoImplicit false
open MeasureTheory Complex Real
open scoped Classical ContDiff
noncomputable section
namespace ArtinGaloisProofs.CutoffOperatorEstimate
open ArtinGalois.AW ArtinGalois.AW.Places ArtinGalois.AW.TowerWithFamilies ArtinGalois.A9 ArtinGalois.LabelledConfigurationBounds ArtinGalois.HankelTransformContinuation

variable {B : Base} (W : TowerWithFamilies B) (i : W.Fam)

section fields3
variable (c : Consts) (e₂ : ℝ) (z : W.Pt i) (hM : ArtinGalois.MeanValueSeriesProperties.Mono) (hX : ArtinGalois.MeanValueSeriesProperties.FormalExponentialProperties) (hA : B.toPlaces.HasBoundedNormMultiplicity) (hG : Grid)
  (hn : 1 ≤ ng W i) (hl : 1 ≤ lX W i)
  (hfreq : 3 * ((A₁ B : ℝ) * lX W i) + 10 * (aa B : ℝ) * lX W i + 10 < π * ng W i)
  (Kc Cc : ℝ) (hCr : ∀ x : ℕ, x ≤ 3 * aa B + 5 → ∀ Φ ∈ [V0 W c i e₂, V0i W c i e₂, BiasedQuadraticExpSeries W c i e₂],
    ExpSum (σ W) (A₁ B * lX W i) (Kc * W.X i ^ Cc) fun u => act W i (ηP W i x) Φ u z)
include hM hX hA hG hn hl hfreq hCr

def ExponentialFactorGrid (w : W.Pt i) : ℤ → ℤ → ℂ := fun t k => act W i (ηP W i (3 * aa B + 4)) (BiasDifferenceExpSeries W i c e₂ z w) (gp W i t k) z
def pointGridValuesAtThreeAAddThree (w : W.Pt i) : ℤ → ℤ → ℂ := fun t k => CutoffExpSeriesValue W c i e₂ (3 * aa B + 3) (gp W i t k) w

lemma conv_pt (w : W.Pt i) (t k : ℤ) :
    HasSum (fun m => kap (ηP W i (3 * aa B + 3)) (ng W i) m * (gridValuesAtThreeAAddFour W i c e₂ z t (k + m) * ExponentialFactorGrid W i c e₂ z w t (k + m)))
      (pointGridValuesAtThreeAAddThree W i c e₂ w t k) := by
  have h2 : (2 : ℝ) ≤ aa B := by exact_mod_cast two_le_aa
  have h4 : (3 * aa B + 4 : ℝ) = ((3 * aa B + 4 : ℕ) : ℝ) := by push_cast; ring
  set Y0 := (3 * aa B + 3 : ℝ) * lX W i + 1
  set Y1 := (3 * aa B + 4 : ℝ) * lX W i + 1
  have ha3 : (0 : ℝ) ≤ (3 * aa B + 3) * lX W i := by positivity
  obtain ⟨s, f, hF, hs⟩ := exists_ES_act_abs_le_mul_lX W i c e₂ z hM hA hG hn hl hfreq Kc Cc hCr (3 * aa B + 4) (by omega)
    (BiasedQuadraticExpSeries W c i e₂) (by simp)
  have hF4 : IsExponentialSumOnLine (σ W) s id f (fun v => CutoffExpSeriesValue W c i e₂ (3 * aa B + 4) v z) := by rw [h4]; exact hF
  have hE := isExponentialSumOnLine_action hM W hA i (ηP W i (3 * aa B + 4)) Y1 (fun x hx => ηP_zero_above W i _ x hx)
    (BiasDifferenceExpSeries W i c e₂ z w) z (σ W)
  have hP := isExponentialSumOnLine_mul (σ W) _ _ _ _ _ _ _ _ hF4 hE
  have e1 : pointGridValuesAtThreeAAddThree W i c e₂ w t k = op (ηP W i (3 * aa B + 3))
      (fun v => CutoffExpSeriesValue W c i e₂ (3 * aa B + 4) v z * act W i (ηP W i (3 * aa B + 4)) (BiasDifferenceExpSeries W i c e₂ z w) v z) (gp W i t k) := by
    unfold pointGridValuesAtThreeAAddThree CutoffExpSeriesValue
    rw [act_point W i hM hX hA c e₂ _ Y0 (fun x hx => ηP_zero_above W i _ x hx) z w]
    apply act_mul_op W i hM hA _ _ Y0 Y1 (by simp only [Y0, Y1]; nlinarith) (ηP_hint W i _ ha3) (fourier_inversion_cutoff W i _ ha3)
      (fun x hx => ηP_zero_above W i _ x hx) (fun x hx => ηP_zero_above W i _ x hx)
    intro a b ha hb
    by_cases hab : a + b ≤ Y0
    · rw [ηP_one W i _ a ha (by simp only [Y0] at hab; nlinarith), ηP_one W i _ b hb (by simp only [Y0] at hab; nlinarith)]
      ring
    · have hz : ηP W i (3 * aa B + 3) (a + b) = 0 :=
        ηP_zero_above W i (3 * aa B + 3) (a + b) (by simp only [Y0] at hab; linarith)
      rw [hz]; ring
  rw [e1]
  have hx0 : (0 : ℝ) ≤ (3 * aa B + 3) * lX W i := ha3
  refine conv_P W i hG _ hx0 hn
    (one_add_mul_lX_lt_pi_mul_ng W i c e₂ z hM hA hG hn hl hfreq Kc Cc hCr _ (by positivity) (by linarith)) _ _ _ _ hP ?_ t k
  intro p hp
  rw [Finset.mem_product] at hp
  have b1 := hs p.1 hp.1
  have hμ := hp.2
  rw [mem_shortMonomials_iff_length_le] at hμ
  have l1 : (1 : ℝ) ≤ len p.2 := by exact_mod_cast len_ge_one hM hA p.2
  have b2 : Real.log (len p.2) ≤ Y1 := by
    rw [Real.log_le_iff_le_exp (by linarith)]; exact hμ
  have b3 : 0 ≤ Real.log (len p.2) := Real.log_nonneg l1
  simp only [id] at b1 ⊢
  have : (0 : ℝ) ≤ A₁ B * lX W i := by positivity
  calc |p.1 + Real.log (len p.2)| ≤ |p.1| + |Real.log (len p.2)| := abs_add_le _ _
    _ < π * ng W i := by rw [abs_of_nonneg b3]; simp only [Y1] at b2; nlinarith

end fields3

lemma norm_EF_le_mul_pow (c : Consts) (e₂ : ℝ) (z : W.Pt i) (hM : ArtinGalois.MeanValueSeriesProperties.Mono) (hX : ArtinGalois.MeanValueSeriesProperties.FormalExponentialProperties) (hA : B.toPlaces.HasBoundedNormMultiplicity)
    (Ksh Csh : ℝ) (hSh : ∀ x : ℕ, x ≤ A₁ B → ∀ u : ℂ, u.re = σ W → ∀ z z' : W.Pt i,
      ‖act W i (ηP W i x) (powerSeriesExp (lin fun p _ => β W c i e₂ p z - β W c i e₂ p z')) u z‖ ≤ Ksh * W.T i ^ Csh)
    (w : W.Pt i) (t k : ℤ) : ‖ExponentialFactorGrid W i c e₂ z w t k‖ ≤ Ksh * W.T i ^ Csh := by
  have h4 : (3 * aa B + 4 : ℝ) = ((3 * aa B + 4 : ℕ) : ℝ) := by push_cast; ring
  unfold ExponentialFactorGrid
  rw [act_const W i hM hX hA c e₂ z w z w _ ((3 * aa B + 4 : ℝ) * lX W i + 1) (fun x hx => ηP_zero_above W i _ x hx), h4]
  exact hSh _ (by unfold A₁; omega) _ (gp_re_eq_sigma W i t k) w z

end ArtinGaloisProofs.CutoffOperatorEstimate
