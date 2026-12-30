import Gln.ArtinConjecture.GaloisFields.LFunctions.WeightFactorization.RemainderExponentialForm
set_option autoImplicit false
open MeasureTheory Complex Filter
open scoped Classical ComplexConjugate
noncomputable section
namespace ArtinGaloisProofs.WeightFactorizationAssembly
open ArtinGalois ArtinGalois.AW ArtinGalois.AW.Places ArtinGalois.AW.TowerWithFamilies ArtinGalois.A6 ArtinGalois.LabelledConfigurationBounds ArtinGalois.A9 ArtinGalois.HankelTransformContinuation

abbrev RemainderFamilyIndex (B : Base) (h : ℕ) := Equiv.Perm (Fin h) × ((B.P × ElementaryTermShape h × Fin 3) →₀ ℕ)

section fam2
variable {B : Base} (W : TowerWithFamilies B) (c : Consts) (i : W.Fam) {h : ℕ} (ψ : Fin h → Option B.Form) (vdm : Bool)
  (j : ℤ) (e₂ e₄ : ℝ) (z : W.Pt i)

def RemainderMemberFrequency (n : RemainderFamilyIndex B h) : LineParameters h := ArtinGaloisProofs.WeightFamilyTotal.ew W i vdm j e₄ n.1 + n.2.sum fun e k => k • fr e

def truncatedMemberCoefficient (s : ℝ) (n : RemainderFamilyIndex B h) : ℂ := ArtinGaloisProofs.WeightFamilyTotal.cs vdm n.1 * exponentialMultiplicityTerm (cc W c i ψ e₂ s z) n.2

theorem exponentialMultiplicityTerm_split {E : Type} (a b : E → ℂ) (μ : E →₀ ℕ) :
    exponentialMultiplicityTerm (fun e => a e * b e) μ = exponentialMultiplicityTerm a μ * gm b μ := by
  simp only [exponentialMultiplicityTerm, gm_mul]; ring

theorem fam_hasSum {Y : Set (Option B.Form)} (hM : MeanValueSeriesProperties.Mono) (hW : W.Ax c) (hY : IsFormClass₂ B c.R Y) (hψ : ∀ k, ψ k ∈ Y)
    (hT : Real.exp 2 ≤ W.T i) (s : ℝ) (u : ℂ) (t : LineParameters h) :
    HasSum (fun n : RemainderFamilyIndex B h => truncatedMemberCoefficient W c i ψ vdm e₂ z s n * ev W i (RemainderMemberFrequency W i vdm j e₄ n) u t)
        (WeightExpansionGrouping.RemainingWeight₂ W c i vdm ψ j e₂ e₄ s z u t) ∧
      Summable fun n : RemainderFamilyIndex B h => ‖truncatedMemberCoefficient W c i ψ vdm e₂ z s n * ev W i (RemainderMemberFrequency W i vdm j e₄ n) u t‖ := by
  have hT0 : 0 < W.T i := lt_of_lt_of_le (Real.exp_pos 2) hT
  have hι : 0 < W.ι i := by
    have hl : 2 ≤ Real.log (W.T i) := by
      have := Real.log_le_log (Real.exp_pos 2) hT; rwa [Real.log_exp] at this
    simp only [TowerWithFamilies.ι, TowerWithFamilies.𝓛]; exact one_div_pos.mpr (by linarith)
  have hP := hW.pl
  have hsum := summable_norm_cc_mul_ev i hM hW hY hψ hι e₂ s z u t
  have hs := summable_phi_mul_az i hM hW hY hψ hι t
  obtain ⟨hg1, hg2⟩ := hasSum_exponentialMultiplicityTerm (fun e => cc W c i ψ e₂ s z e * ev W i (fr e) u t) hsum
  have hu : HasSum (fun σ : Equiv.Perm (Fin h) => ArtinGaloisProofs.WeightFamilyTotal.cs vdm σ * ev W i (ArtinGaloisProofs.WeightFamilyTotal.ew W i vdm j e₄ σ) u t)
      (∑ σ, ArtinGaloisProofs.WeightFamilyTotal.cs vdm σ * ev W i (ArtinGaloisProofs.WeightFamilyTotal.ew W i vdm j e₄ σ) u t) := hasSum_fintype _
  obtain ⟨h1, h2⟩ := hasSum_mul_prod_and_summable_norm hu hg1 Summable.of_finite hg2.summable
  have e : ∀ n : RemainderFamilyIndex B h, truncatedMemberCoefficient W c i ψ vdm e₂ z s n * ev W i (RemainderMemberFrequency W i vdm j e₄ n) u t =
      ArtinGaloisProofs.WeightFamilyTotal.cs vdm n.1 * ev W i (ArtinGaloisProofs.WeightFamilyTotal.ew W i vdm j e₄ n.1) u t *
        exponentialMultiplicityTerm (fun e => cc W c i ψ e₂ s z e * ev W i (fr e) u t) n.2 := fun n => by
    rw [exponentialMultiplicityTerm_split, gm_ev, truncatedMemberCoefficient, RemainderMemberFrequency, ev_add]; ring
  simp only [e]
  refine ⟨?_, h2⟩
  rw [wt_eq W c i ψ hM hP hT0 vdm j e₂ e₄ s z u t hs hsum]
  exact h1
end fam2

end ArtinGaloisProofs.WeightFactorizationAssembly
