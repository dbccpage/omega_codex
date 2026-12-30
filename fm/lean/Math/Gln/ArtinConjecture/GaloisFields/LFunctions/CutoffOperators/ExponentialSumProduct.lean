import Gln.ArtinConjecture.GaloisFields.LFunctions.CutoffOperators.GridPoints
set_option autoImplicit false
open MeasureTheory Complex Real
open scoped Classical ContDiff
noncomputable section
namespace ArtinGaloisProofs.CutoffOperatorEstimate
open ArtinGalois.AW ArtinGalois.AW.Places ArtinGalois.AW.TowerWithFamilies ArtinGalois.A9 ArtinGalois.LabelledConfigurationBounds ArtinGalois.HankelTransformContinuation

variable {B : Base} (W : TowerWithFamilies B) (i : W.Fam)

lemma exists_isExponentialSumOnLine_of_expSum (σ₀ a b : ℝ) (F : ℂ → ℂ) (h : ExpSum σ₀ a b F) :
    ∃ (s : Finset ℝ) (f : ℝ → ℂ), IsExponentialSumOnLine σ₀ s id f F ∧ (∀ ν ∈ s, |ν| ≤ a) ∧ ∑ ν ∈ s, ‖f ν‖ ≤ b := by
  obtain ⟨s, f, h1, h2, h3⟩ := h
  exact ⟨s, f, fun u hu => by simpa using h3 u hu, h1, h2⟩

lemma norm_le_exp_mul_of_expSum (σ₀ a b : ℝ) (F : ℂ → ℂ) (h : ExpSum σ₀ a b F) (u : ℂ) (hu : u.re = σ₀) :
    ‖F u‖ ≤ Real.exp (a * |σ₀|) * b := by
  obtain ⟨s, f, hF, hs, hb⟩ := exists_isExponentialSumOnLine_of_expSum σ₀ a b F h
  exact (norm_le_of_isExponentialSumOnLine σ₀ s id f F hF a hs u hu).trans (mul_le_mul_of_nonneg_left hb (Real.exp_pos _).le)

lemma op_prod_val (η : ℝ → ℂ) (hint : Integrable (fun θ : ℝ => hat η (θ * I)))
    (hinv : ∀ ν : ℝ, ∫ θ : ℝ, exp (-((ν : ℂ) * (θ * I))) * hat η (θ * I) = 2 * π * η ν)
    (hη : ∀ ν, ‖η ν‖ ≤ 1) (σ₀ a b : ℝ) (F G : ℂ → ℂ) (hF : ExpSum σ₀ a b F) (hG : ExpSum σ₀ a b G)
    (u : ℂ) (hu : u.re = σ₀) : ‖op η (fun v => F v * G v) u‖ ≤ Real.exp (2 * a * |σ₀|) * (b * b) := by
  obtain ⟨s, f, hF', hs, hb⟩ := exists_isExponentialSumOnLine_of_expSum σ₀ a b F hF
  obtain ⟨s', g, hG', hs', hb'⟩ := exists_isExponentialSumOnLine_of_expSum σ₀ a b G hG
  have hP := isExponentialSumOnLine_mul σ₀ s id f F s' id g G hF' hG'
  rw [cutoffOperator_eq_sum_exp η hint hinv σ₀ _ _ _ _ hP u hu]
  have hb0 : 0 ≤ b := (Finset.sum_nonneg fun _ _ => norm_nonneg _).trans hb
  have key := norm_le_of_isExponentialSumOnLine σ₀ (s ×ˢ s') (fun p => id p.1 + id p.2) (fun p => f p.1 * g p.2 * η (id p.1 + id p.2))
    (fun u => ∑ p ∈ s ×ˢ s', f p.1 * g p.2 * η (id p.1 + id p.2) * exp (-(((id p.1 + id p.2 : ℝ) : ℂ) * u)))
    (fun u _ => rfl) (2 * a) (fun p hp => by
      rw [Finset.mem_product] at hp
      simp only [id]
      calc |p.1 + p.2| ≤ |p.1| + |p.2| := abs_add_le _ _
        _ ≤ a + a := add_le_add (hs _ hp.1) (hs' _ hp.2)
        _ = 2 * a := by ring) u hu
  refine key.trans (mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le)
  calc ∑ p ∈ s ×ˢ s', ‖f p.1 * g p.2 * η (id p.1 + id p.2)‖ ≤ ∑ p ∈ s ×ˢ s', ‖f p.1‖ * ‖g p.2‖ := by
        refine Finset.sum_le_sum fun p _ => ?_
        rw [norm_mul, norm_mul]
        exact mul_le_of_le_one_right (by positivity) (hη _)
    _ = (∑ ν ∈ s, ‖f ν‖) * ∑ ν ∈ s', ‖g ν‖ := by rw [Finset.sum_mul_sum, Finset.sum_product]
    _ ≤ b * b := mul_le_mul hb hb' (Finset.sum_nonneg fun _ _ => norm_nonneg _) hb0

section fields
variable (c : Consts) (e₂ e₄ : ℝ) (vdm : Bool) {h : ℕ} (ψ : Fin h → Option B.Form) (η : Fin h → ℝ → ℂ) (j : ℤ)
  (z : W.Pt i)

def gridValuesAtA : ℤ → ℤ → ℂ := fun t k => CutoffExpSeriesValue W c i e₂ (aa B) (gp W i t k) z
def gridValuesAtThreeAAddThree : ℤ → ℤ → ℂ := fun t k => CutoffExpSeriesValue W c i e₂ (3 * aa B + 3) (gp W i t k) z
def gridValuesAtThreeAAddFour : ℤ → ℤ → ℂ := fun t k => CutoffExpSeriesValue W c i e₂ (3 * aa B + 4) (gp W i t k) z
def lowPartGrid : ℤ → ℤ → ℂ := fun t k => CenteredKernelCutoff W c i vdm ψ η j e₂ e₄ (ηlo W i) (gp W i t k) z
def highPartGrid : ℤ → ℤ → ℂ := fun t k => CenteredKernelCutoff W c i vdm ψ η j e₂ e₄ (ηhi W i) (gp W i t k) z
def InverseSeriesCutoffValue (x : ℕ) : ℂ → ℂ := fun v => act W i (ηP W i (x + 1)) (V0i W c i e₂) v z
def SeriesCutoffValue : ℂ → ℂ := fun v => act W i (ηP W i (aa B)) (V0 W c i e₂) v z
def innerOperatorValue : ℂ → ℂ := fun v => op (ηP W i (aa B - 1)) (fun v' => act W i (ηP W i (aa B)) (V0 W c i e₂) v' z *
  CutoffExpSeriesValue W c i e₂ (aa B) v' z) v
def CutoffProductGrid (x : ℕ) : ℤ → ℤ → ℂ := fun t k => op (ηP W i x) (fun v => InverseSeriesCutoffValue W i c e₂ z x v * innerOperatorValue W i c e₂ z v) (gp W i t k)
def cutoffSumGrid : ℤ → ℤ → ℂ := fun t k => op (ηP W i (aa B)) (fun v => (CenteredKernelCutoff W c i vdm ψ η j e₂ e₄ (ηlo W i) v z +
  CenteredKernelCutoff W c i vdm ψ η j e₂ e₄ (ηhi W i) v z) * CutoffExpSeriesValue W c i e₂ (3 * aa B + 3) v z) (gp W i t k)

end fields
end ArtinGaloisProofs.CutoffOperatorEstimate
