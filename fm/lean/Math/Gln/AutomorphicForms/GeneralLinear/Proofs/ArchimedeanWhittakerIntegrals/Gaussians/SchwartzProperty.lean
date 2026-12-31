import Gln.AutomorphicForms.GeneralLinear.ArchimedeanWhittakerIntegrals.TateFunctionalEquation
import Gln.AutomorphicForms.GeneralLinear.Proofs.ArchimedeanWhittakerIntegrals.Gaussians.PolynomialDecay

open Complex Function SchwartzMap
open scoped ComplexConjugate ContDiff

noncomputable section
namespace GeneralLinearForms.Proofs₂.GaussianTemperateGrowth
open GeneralLinearForms.ArchimedeanWhittaker GeneralLinearForms.ArchimedeanWhittakerIntegrals GeneralLinearForms.Proofs₂.GaussianDecay

variable {𝕜 : Type} [RCLike 𝕜]

def qq (b : ℝ) (t : 𝕜) : ℝ := -b * ((RCLike.reCLM (K := 𝕜) t) ^ 2 + (RCLike.imCLM (K := 𝕜) t) ^ 2)

def LL (b : ℝ) (t : 𝕜) : 𝕜 →L[ℝ] ℝ :=
  (-b * (2 * RCLike.reCLM (K := 𝕜) t)) • RCLike.reCLM (K := 𝕜) + (-b * (2 * RCLike.imCLM (K := 𝕜) t)) • RCLike.imCLM (K := 𝕜)

lemma gaussian_exponent_eq_neg_mul_norm_sq (b : ℝ) (t : 𝕜) : qq b t = -b * ‖t‖ ^ 2 := by
  rw [qq, RCLike.norm_sq_eq_def]; simp [sq]

lemma hasFDerivAt_qq (b : ℝ) (t : 𝕜) : HasFDerivAt (qq b) (LL b t) t := by
  have h1 := ((RCLike.reCLM (K := 𝕜)).hasFDerivAt (x := t)).pow 2
  have h2 := ((RCLike.imCLM (K := 𝕜)).hasFDerivAt (x := t)).pow 2
  have h := (h1.add h2).const_mul (-b)
  refine h.congr_fderiv ?_
  ext v
  simp [LL]
  ring

lemma hasTemperateGrowth_LL (b : ℝ) : (LL (𝕜 := 𝕜) b).HasTemperateGrowth := by
  unfold LL
  have h1 : (fun t : 𝕜 => RCLike.reCLM (K := 𝕜) t).HasTemperateGrowth := (RCLike.reCLM (K := 𝕜)).hasTemperateGrowth
  have h2 : (fun t : 𝕜 => RCLike.imCLM (K := 𝕜) t).HasTemperateGrowth := (RCLike.imCLM (K := 𝕜)).hasTemperateGrowth
  fun_prop

lemma hasTemperateGrowth_cc : (cc : 𝕜 → ℂ).HasTemperateGrowth := by
  have h : (cc : 𝕜 → ℂ) = fun t => (Complex.ofRealCLM.comp (RCLike.reCLM (K := 𝕜))
      + (I : ℂ) • Complex.ofRealCLM.comp (RCLike.imCLM (K := 𝕜))) t := by
    funext t; simp [cc, mul_comm]
  rw [h]
  exact ContinuousLinearMap.hasTemperateGrowth _

lemma hasTemperateGrowth_conj_cc : (fun t : 𝕜 => conj (cc t)).HasTemperateGrowth :=
  (Complex.conjCLE.toContinuousLinearMap.hasTemperateGrowth).comp hasTemperateGrowth_cc

theorem main : St_rc → GaussianIsSchwartz := by
  intro _ 𝕜 _ i
  have hd : 0 < (dd 𝕜 : ℝ) := by
    have : 0 < Module.finrank ℝ 𝕜 := Module.finrank_pos
    unfold dd; exact_mod_cast this
  set b : ℝ := Real.pi * dd 𝕜 with hb
  have hb0 : 0 < b := mul_pos Real.pi_pos hd
  set e : 𝕜 → ℝ := fun t => Real.exp (qq b t) with he
  set P : 𝕜 → ℂ := fun t => (if 0 ≤ i then conj (cc t) else cc t) ^ wt 𝕜 i with hP
  have hPt : P.HasTemperateGrowth := by
    by_cases h : 0 ≤ i
    · simp only [hP, h, if_true]; exact hasTemperateGrowth_conj_cc.pow _
    · simp only [hP, h, if_false]; exact hasTemperateGrowth_cc.pow _
  have hed : ∀ x, HasFDerivAt e (e x • LL b x) x := fun x => (hasFDerivAt_qq b x).exp
  have hes : ContDiff ℝ ∞ e := by
    apply ContDiff.exp
    unfold qq
    fun_prop
  have hdec : ∀ N : ℕ, ∃ C, ∀ x : 𝕜, (1 + ‖x‖) ^ N * |e x| ≤ C := by
    intro N
    obtain ⟨C, hC⟩ := gauss_dec hb0 N
    refine ⟨C, fun x => ?_⟩
    rw [he]
    simp only [gaussian_exponent_eq_neg_mul_norm_sq, Real.abs_exp]
    exact hC _ (norm_nonneg _)
  refine ⟨⟨fun t => e t • P t, hes.smul hPt.1, fun k n => decay_of e (LL b) hed (hasTemperateGrowth_LL b) hdec n ℂ P hPt k⟩, fun t => ?_⟩
  show e t • P t = gau i t
  rw [gau, Complex.real_smul, mul_comm, he]
  simp only [gaussian_exponent_eq_neg_mul_norm_sq, hP, hb]
  congr 3
  ring

end GeneralLinearForms.Proofs₂.GaussianTemperateGrowth
