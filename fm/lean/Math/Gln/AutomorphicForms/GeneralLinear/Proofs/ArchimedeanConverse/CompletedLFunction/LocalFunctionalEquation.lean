import Gln.AutomorphicForms.GeneralLinear.Proofs.ArchimedeanConverse.CompletedLFunction.LongWeylElement

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory Polynomial
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.ConverseCompletedLFunction
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.WhittakerRays GeneralLinearForms.EigenvectorFromZeros GeneralLinearForms.ArchimedeanWhittaker GeneralLinearForms.ArchimedeanParameters GeneralLinearForms.ArchimedeanRankinSelberg GeneralLinearForms.ArchimedeanConverse

open GeneralLinearForms.Proofs₂.CuspidalSubspacesThirdPart (sd_vol rightTranslate_mem_induced wf_tr)

theorem loc (hP5 : St_P5) (heb : ArchimedeanWhittakerIntegrals.GammaFactorsEntireGaussianDecay) {m : ℕ} (ν : Measure (GL (Fin m) ℝ)) (hν : NuK ν) (β X : List CharacterEntry) (w : GL (Fin (m + 1)) ℝ → ℂ)
    (hβ : β.length = m + 1) (hX : X.length = m) (hw : IsWhittakerTypeWithGauges 1 w) (hg : GG volume (MonoidHom.id _) β w) (F : GL (Fin m) ℝ → ℂ) (hF : F ∈ NormalisedPrincipalSeries X)
    (hd : Differentiable ℂ fun s => ze volume ν m.le_succ w (Wf volume (-1) X F) s) : ∃ σ : ℝ, ∀ s : ℂ, σ < s.re →
    zd volume ν w (Wf volume (-1) X F) (1 - s) * (characterSignPow ℝ (m + 1) X * GaussianGammaProductRight ℝ (ArchimedeanWhittaker.entrySums β X) (1 - s)) =
      ze volume ν m.le_succ w (Wf volume (-1) X F) (1 - s) * GaussianGammaProductLeft ℝ (ArchimedeanWhittaker.entrySums β X) (1 - s) := by
  obtain ⟨E, σ, hE, H⟩ := hP5 ℝ volume sd_vol (m + 1) m (Nat.lt_succ_self m) ν hν β X w hβ hX hw hg F hF
  have e : (fun s => ze volume ν m.le_succ w (Wf volume (-1) X F) s * GaussianGammaProductLeft ℝ (ArchimedeanWhittaker.entrySums β X) s) = E :=
    idt (hd.mul (heb ℝ _).1) hE.1 σ fun s hs => (H s hs).2.1
  refine ⟨σ + 1, fun s hs => ?_⟩
  have h1 := (H (s - 1) (by simp; linarith)).2.2.2.2
  have e2 : -(s - 1) = 1 - s := by ring
  rw [e2, ← e] at h1
  rw [← mul_assoc]; exact h1

end GeneralLinearForms.Proofs₂.ConverseCompletedLFunction
