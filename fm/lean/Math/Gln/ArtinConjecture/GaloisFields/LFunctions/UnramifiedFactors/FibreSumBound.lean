import Gln.ArtinConjecture.GaloisFields.LFunctions.UnramifiedFactors.InertTrace
import Gln.ArtinConjecture.GaloisFields.Statements.UnramifiedComputations.LocalWeights
set_option autoImplicit false
set_option linter.unusedVariables false
open Complex Filter Topology NumberField
open scoped Classical ComplexConjugate
noncomputable section
namespace ArtinGaloisProofs.MeanTestUnramified
open ArtinGalois.AutomorphicAnalyticInputs ArtinGalois.AdelicMeasuresSpectralDensities ArtinGalois.AsaiFamilyMasses ArtinGalois.SliceCentralCharacter ArtinGalois.EllipticWhittakerLocal DworkFamily.St ArtinGalois.FieldTowers ArtinGalois.AW ArtinGalois.PW ArtinGalois.AW.Places ArtinGalois.BaseChangeLemmaOfInputs ArtinGalois.AutomorphicHeckeAnalysis.ConverseTheoremMasses

theorem real_tsum {α : Type} (f : α → ℂ) (hf : ∀ p, conj (f p) = f p) (g : α → ℝ) (hg : Summable g)
    (hb : ∀ p, ‖f p‖ ≤ g p) : ∃ x : ℝ, ∑' p, f p = (x : ℂ) ∧ |x| ≤ ∑' p, g p := by
  refine ⟨∑' p, (f p).re, ?_, ?_⟩
  · rw [Complex.ofReal_tsum]
    exact tsum_congr (fun p => (Complex.conj_eq_iff_re.mp (hf p)).symm)
  · have hs : Summable (fun p => ‖(f p).re‖) :=
      Summable.of_nonneg_of_le (fun p => norm_nonneg _) (fun p => (Complex.abs_re_le_norm _).trans (hb p)) hg
    calc |∑' p, (f p).re| = ‖∑' p, (f p).re‖ := (Real.norm_eq_abs _).symm
      _ ≤ ∑' p, ‖(f p).re‖ := norm_tsum_le_tsum_norm hs
      _ ≤ ∑' p, g p := hs.tsum_le_tsum (fun p => (Complex.abs_re_le_norm _).trans (hb p)) hg

variable {B : Base}

theorem summable_fibre_mul_nm_rpow_neg (v : B.V) (hq : 2 ≤ B.q v) (M ε : ℝ) (hε : 0 < ε) :
    Summable (fun p : B.P => if pl p = v then M * (nm p : ℝ) ^ (-ε) else 0) :=
  summable_fibre_const_mul_primeNorm_rpow_neg v (by omega) M ε hε

theorem bd_fib_tsum (v : B.V) (hq : 2 ≤ B.q v) (M ε : ℝ) (hM : 0 ≤ M) (hε : 0 < ε) :
    ∑' p : B.P, (if pl p = v then M * (nm p : ℝ) ^ (-ε) else 0) ≤ M * (2 * (1 - (2 : ℝ) ^ (-ε))⁻¹) := by
  have e : (fun p : B.P => if pl p = v then M * (nm p : ℝ) ^ (-ε) else 0) =
      fun p => M * (if pl p = v then (nm p : ℝ) ^ (-ε) else 0) := by
    funext p; split_ifs <;> simp
  rw [e, tsum_mul_left]
  exact mul_le_mul_of_nonneg_left (tsum_fib_le v hq ε hε) hM

end ArtinGaloisProofs.MeanTestUnramified
