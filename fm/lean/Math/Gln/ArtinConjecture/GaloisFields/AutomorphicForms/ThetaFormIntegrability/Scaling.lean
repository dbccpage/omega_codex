import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.ThetaFormIntegrability.Invariance
import Gln.ArtinConjecture.GaloisFields.Analysis.ThetaSeries.TermDerivative
set_option autoImplicit false
open NumberField Matrix MeasureTheory Complex ArtinSoluble.Z.K Metric
open scoped Classical ComplexOrder ContDiff
noncomputable section
namespace ArtinGaloisProofs.OmegaIntegrability
open ArtinGalois.Z ArtinGalois.QuotientStokesForms ArtinGaloisProofs.StabilizerFiniteness ArtinGaloisProofs.ThetaIntegralHolomorphy
set_option linter.unusedSectionVars false
variable {K : Type} [Field K] [NumberField K] {N : ℕ} (X : Setup K N)

lemma contDiff_hm_entry₂ (σ : X.Φ) (i j : Fin N) : ContDiff ℝ ∞ fun x : X.H => hm (x σ) i j := by
  have h : ∀ a b, ContDiff ℝ ∞ fun x : X.H => x σ a b := fun a b =>
    contDiff_pi.1 (contDiff_pi.1 (contDiff_pi.1 contDiff_id σ) a) b
  have hc : ∀ f : X.H → ℝ, ContDiff ℝ ∞ f → ContDiff ℝ ∞ fun y => (f y : ℂ) :=
    fun f hf => Complex.ofRealCLM.contDiff.comp hf
  exact (hc _ (((h i j).add (h j i)).div_const _)).add (contDiff_const.mul (hc _ (((h i j).sub (h j i)).div_const _)))

lemma contDiff_matrix_det_of_entries {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {M : E → Matrix (Fin N) (Fin N) ℂ}
    (hM : ∀ i j, ContDiff ℝ ∞ fun y => M y i j) : ContDiff ℝ ∞ fun y => (M y).det := by
  simp only [det_apply']
  exact ContDiff.sum fun s _ => contDiff_const.mul (contDiff_prod fun i _ => hM _ _)

lemma contDiffAt_hm_inv {x : X.H} (hx : x ∈ X.cone) (σ : X.Φ) (i j : Fin N) :
    ContDiffAt ℝ ∞ (fun y : X.H => (hm (y σ))⁻¹ i j) x := by
  have e : (fun y : X.H => (hm (y σ))⁻¹ i j) = fun y => (hm (y σ)).det⁻¹ * (hm (y σ)).adjugate i j := by
    funext y; rw [Matrix.inv_def, Ring.inverse_eq_inv', Matrix.smul_apply, smul_eq_mul]
  rw [e]
  simp only [adjugate_apply]
  refine ((contDiff_matrix_det_of_entries fun a b => contDiff_hm_entry₂ X σ a b).contDiffAt.inv ?_).mul ?_
  · exact (Matrix.isUnit_iff_isUnit_det _).1 (hx σ).isUnit |>.ne_zero
  · refine (contDiff_matrix_det_of_entries fun a b => ?_).contDiffAt
    by_cases h : a = j
    · simp only [h, updateRow_self]; exact contDiff_const
    · simp only [updateRow_ne h]; exact contDiff_hm_entry₂ X σ a b

lemma contDiffAt_form {p : X.H × X.H} (hp : p.1 ∈ X.cone) :
    ContDiffAt ℝ ∞ (fun p : X.H × X.H => fun i j => X.form p.1 p.2 i j) p := by
  refine contDiffAt_pi.2 fun i => contDiffAt_pi.2 fun j => ?_
  simp only [Setup.form, Matrix.of_apply]
  by_cases h : i.1 = j.1
  · simp only [h, if_true]
    exact ((contDiff_hm_entry₂ X j.1 _ _).comp contDiff_snd).contDiffAt.mul ((contDiffAt_hm_inv X hp j.1 _ _).comp p contDiff_fst.contDiffAt)
  · simp only [h, if_false]; exact contDiffAt_const

lemma contDiffAt_dform (w : X.H × X.H) {p : X.H × X.H} (hp : p.1 ∈ X.cone) :
    ContDiffAt ℝ ∞ (fun p : X.H × X.H => X.formDerivative p.1 p.2 w) p := by
  refine contDiffAt_pi.2 fun i => contDiffAt_pi.2 fun j => ?_
  simp only [Setup.formDerivative]
  by_cases h : i.1 = j.1
  · simp only [h, if_true]
    have hI : ∀ a b, ContDiffAt ℝ ∞ (fun p : X.H × X.H => (hm (p.1 j.1))⁻¹ a b) p := fun a b =>
      (contDiffAt_hm_inv X hp j.1 a b).comp p contDiff_fst.contDiffAt
    have hprod : ∀ a b, ContDiffAt ℝ ∞
        (fun p : X.H × X.H => ((hm (p.1 j.1))⁻¹ * hm (w.1 j.1) * (hm (p.1 j.1))⁻¹) a b) p := by
      intro a b
      simp only [Matrix.mul_apply]
      exact ContDiffAt.sum fun c _ => (ContDiffAt.sum fun e _ => (hI a e).mul contDiffAt_const).mul (hI c b)
    exact (contDiffAt_const.mul (hI _ _)).sub
      (((contDiff_hm_entry₂ X j.1 _ _).comp contDiff_snd).contDiffAt.mul (hprod _ _))
  · simp only [h, if_false]; exact contDiffAt_const

abbrev E2 : Type := (X.ι → X.ι → ℂ) × (X.ι → X.ι → X.ι → ℂ)
abbrev E3 : Type := (X.ι → X.ι → ℂ) × (X.ι → X.ι → X.ι → ℂ) × (X.ι → X.ι → X.ι → ℂ)

def Ψ3 (w : X.ι → X.H × X.H) (p : X.H × X.H) : E3 X :=
  ((fun i j => X.form p.1 p.2 i j), (fun i => X.formDerivative p.1 p.2 ((w i).1, 0)),
    (fun i => X.formDerivative p.1 p.2 (0, (w i).2)))

lemma contDiffOn_psi_three (w : X.ι → X.H × X.H) : ContDiffOn ℝ ∞ (Ψ3 X w) (X.cone ×ˢ Set.univ) := fun p hp =>
  ((contDiffAt_form X hp.1).prodMk ((contDiffAt_pi.2 fun i => contDiffAt_dform X _ hp.1).prodMk
    (contDiffAt_pi.2 fun i => contDiffAt_dform X _ hp.1))).contDiffWithinAt

def T (α : Frac X.ι) (p : E2 X) : ℂ := theta α p.1 p.2

def ThetaPieceScaling (r : ℝ) : E3 X →L[ℝ] E2 X :=
  (r • ContinuousLinearMap.fst ℝ _ _).prod ((max 1 r)⁻¹ • (r • (ContinuousLinearMap.fst ℝ _ _).comp
    (ContinuousLinearMap.snd ℝ _ _) + (ContinuousLinearMap.snd ℝ _ _).comp (ContinuousLinearMap.snd ℝ _ _)))

lemma Lr_apply (r : ℝ) (p : E3 X) : ThetaPieceScaling X r p = (r • p.1, (max 1 r)⁻¹ • (r • p.2.1 + p.2.2)) := rfl

lemma Lr_norm {r : ℝ} (hr : 0 ≤ r) : ‖ThetaPieceScaling X r‖ ≤ 2 * max 1 r := by
  have hs : 1 ≤ max 1 r := le_max_left _ _
  have hrs : r ≤ max 1 r := le_max_right _ _
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun p => ?_
  rw [Lr_apply, Prod.norm_def]
  have h1 : ‖p.1‖ ≤ ‖p‖ := norm_fst_le p
  have h2 : ‖p.2.1‖ ≤ ‖p‖ := (norm_fst_le p.2).trans (norm_snd_le p)
  have h3 : ‖p.2.2‖ ≤ ‖p‖ := (norm_snd_le p.2).trans (norm_snd_le p)
  have hn := norm_nonneg p
  refine max_le ?_ ?_
  · rw [norm_smul, Real.norm_of_nonneg hr]
    nlinarith
  · have ha : ‖r • p.2.1 + p.2.2‖ ≤ r * ‖p‖ + ‖p‖ := (norm_add_le _ _).trans (by
      rw [norm_smul, Real.norm_of_nonneg hr]; gcongr)
    rw [norm_smul, norm_inv, Real.norm_of_nonneg (by positivity)]
    have hi : (max 1 r)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hs
    calc (max 1 r)⁻¹ * ‖r • p.2.1 + p.2.2‖ ≤ 1 * (r * ‖p‖ + ‖p‖) := by
          gcongr
      _ ≤ 2 * max 1 r * ‖p‖ := by nlinarith

end ArtinGaloisProofs.OmegaIntegrability
