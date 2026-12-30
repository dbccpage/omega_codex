import Gln.ArtinConjecture.GaloisFields.LFunctions.CutoffOperators.ProductAction
import Gln.ArtinConjecture.GaloisFields.LFunctions.CutoffOperators.WeightedKernelSum
set_option autoImplicit false
open MeasureTheory Complex Real
open scoped Classical ContDiff
noncomputable section
namespace ArtinGaloisProofs.CutoffOperatorEstimate
open ArtinGalois.AW ArtinGalois.AW.Places ArtinGalois.AW.TowerWithFamilies ArtinGalois.A9 ArtinGalois.LabelledConfigurationBounds ArtinGalois.HankelTransformContinuation

variable {B : Base} (W : TowerWithFamilies B) (i : W.Fam)

abbrev ng : ℕ := ⌊W.𝓛 i ^ 2⌋₊

lemma gp_add_div_mul_I (t k m : ℤ) : gp W i t k + (((m : ℝ) / (ng W i : ℝ) : ℝ) : ℂ) * I = gp W i t (k + m) := by
  simp only [gp]; push_cast; ring

lemma gp_re_eq_sigma (t k : ℤ) : (gp W i t k).re = σ W := by simp [gp]

lemma ηP_hint (x : ℝ) (hx : 0 ≤ x * lX W i) : Integrable (fun θ : ℝ => hat (ηP W i x) (θ * I)) := by
  rw [ηP_eq]
  exact kern_hat_int 1 1 1 _ le_rfl le_rfl (by norm_num) (by norm_num) (by norm_num; linarith)

lemma fourier_inversion_cutoff (x : ℝ) (hx : 0 ≤ x * lX W i) (ν : ℝ) :
    ∫ θ : ℝ, exp (-((ν : ℂ) * (θ * I))) * hat (ηP W i x) (θ * I) = 2 * π * ηP W i x ν := by
  rw [ηP_eq]
  exact kern_inv 1 1 1 _ le_rfl le_rfl (by norm_num) (by norm_num) (by norm_num; linarith) ν

lemma contDiff_cutoff₂ (x : ℝ) : ContDiff ℝ ∞ (ηP W i x) := by rw [ηP_eq]; exact contDiff_complexSmoothBump _ _ _ _

lemma ηP_supp (x : ℝ) (hx : 1 + x * lX W i < π * ng W i) (hn : 1 ≤ ng W i) :
    tsupport (ηP W i x) ⊆ Set.Ioo (-π * ng W i) (π * ng W i) := by
  rw [ηP_eq]
  refine (kern_supp 1 1 1 _ (by norm_num) (by norm_num)).trans ?_
  intro ν hν
  simp only [Set.mem_Icc, div_one] at hν
  have : (1 : ℝ) ≤ ng W i := by exact_mod_cast hn
  constructor <;> nlinarith [Real.pi_gt_three]

lemma ηP_abs (x ν : ℝ) : ‖ηP W i x ν‖ ≤ 1 := by
  rw [ηP_eq]; simp only [complexSmoothBump, kern, Complex.norm_real, Real.norm_eq_abs]
  rw [abs_mul]
  have a1 := Real.smoothTransition.nonneg (1 * ν + 1)
  have a2 := Real.smoothTransition.le_one (1 * ν + 1)
  have b1 := Real.smoothTransition.nonneg (1 + x * lX W i - 1 * ν)
  have b2 := Real.smoothTransition.le_one (1 + x * lX W i - 1 * ν)
  rw [abs_of_nonneg a1, abs_of_nonneg b1]
  nlinarith

lemma conv_P (hG : Grid) (x : ℝ) (hx : 0 ≤ x * lX W i) (hn : 1 ≤ ng W i) (hxn : 1 + x * lX W i < π * ng W i)
    {α : Type} (s : Finset α) (ν : α → ℝ) (f : α → ℂ) (Fu : ℂ → ℂ) (hF : IsExponentialSumOnLine (σ W) s ν f Fu)
    (hs : ∀ a ∈ s, |ν a| < π * ng W i) (t k : ℤ) :
    HasSum (fun m : ℤ => kap (ηP W i x) (ng W i) m * Fu (gp W i t (k + m))) (op (ηP W i x) Fu (gp W i t k)) := by
  have := grid_conv hG (ng W i) hn (ηP W i x) (contDiff_cutoff₂ W i x) (ηP_supp W i x hxn hn) (ηP_hint W i x hx)
    (fourier_inversion_cutoff W i x hx) (σ W) s ν f Fu hF hs (gp W i t k) (gp_re_eq_sigma W i t k)
  simp only [gp_add_div_mul_I] at this
  exact this

lemma conv_χ (hG : Grid) (hn : 1 ≤ ng W i) (hn2 : 1 < π * ng W i)
    {α : Type} (s : Finset α) (ν : α → ℝ) (f : α → ℂ) (Fu : ℂ → ℂ) (hF : IsExponentialSumOnLine (σ W) s ν f Fu)
    (hs : ∀ a ∈ s, |ν a| < π * ng W i) (t k : ℤ) :
    HasSum (fun m : ℤ => kap χ (ng W i) m * Fu (gp W i t (k + m))) (op χ Fu (gp W i t k)) := by
  have hsupp : tsupport χ ⊆ Set.Ioo (-π * ng W i) (π * ng W i) := by
    refine (kern_supp 4 1 4 1 (by norm_num) (by norm_num)).trans ?_
    intro ν hν
    simp only [Set.mem_Icc] at hν
    constructor <;> nlinarith
  have := grid_conv hG (ng W i) hn χ (contDiff_complexSmoothBump _ _ _ _) hsupp
    (kern_hat_int 4 1 4 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num))
    (kern_inv 4 1 4 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num))
    (σ W) s ν f Fu hF hs (gp W i t k) (gp_re_eq_sigma W i t k)
  simp only [gp_add_div_mul_I] at this
  exact this

end ArtinGaloisProofs.CutoffOperatorEstimate
