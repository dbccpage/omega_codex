import Gln.ArtinConjecture.GaloisFields.TraceFormula.TranslationKernel.SumsAndProducts
import Gln.ArtinConjecture.GaloisFields.TraceFormula.TranslationKernel.LocalLinearity
import Gln.ArtinConjecture.GaloisFields.Statements.SpectralMembers.FiniteProductFactorization
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.ThetaSpectralDecomposition.LocalComponentsAction
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.SystemCentralCharacter.ArchimedeanFactor
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.SliceApproximation.CutoffFunctions
import Gln.ArtinConjecture.GaloisFields.TraceFormula.HybridData.SobolevBound
import Gln.ArtinConjecture.GaloisFields.Adeles.Conjugation.Main
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.Slices.LevelOne
set_option autoImplicit false
open NumberField
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.WhittakerKernelExpansion
open DworkFamily.St ArtinGalois.FieldTowers ArtinGalois.AW ArtinGalois.PW ArtinGalois.AW.Places ArtinGalois.AdelicMeasuresSpectralDensities ArtinGalois.AsaiFamilyMasses ArtinGalois.EllipticWhittakerLocal ArtinGalois.AutomorphicAnalyticInputs ArtinGalois.SliceCentralCharacter

variable {k : Fld} [NumberField k] [IsCMField k] {N : ℕ}

theorem conjugate_mul₂ (g : GlobalChoices k) (a b : RamanujanSelberg.G k N) : g.bar (a * b) = g.bar a * g.bar b := by
  unfold GlobalChoices.bar
  rw [map_mul]

theorem cpt_other (hCS : ArtinGalois.BaseChangeLemmaOfInputs.ConjStd) (g : GlobalChoices k) (w u : RamanujanSelberg.Pl k) (hu : u ≠ w) (hu' : conjOf u ≠ w)
    (s x t : RamanujanSelberg.G k N) (Y : GL (Fin N) (w.adicCompletion k)) :
    cpt u (g.act s (x * RamanujanSelberg.finitePlaceEmbedding w Y * t⁻¹)) = cpt u (g.act s (x * t⁻¹)) := by
  rw [ArtinGaloisProofs.ThetaSpectralExpansion.act_cpt, ArtinGaloisProofs.ThetaSpectralExpansion.act_cpt]
  simp only [conjugate_mul₂, map_mul, ArtinGaloisProofs.ThetaSpectralExpansion.cpt_jFin' w u Y hu, ArtinGaloisProofs.ThetaSpectralExpansion.bar_jFin_cpt hCS g w u Y hu',
    mul_one]

theorem cpt_w (hCS : ArtinGalois.BaseChangeLemmaOfInputs.ConjStd) (g : GlobalChoices k) (w : RamanujanSelberg.Pl k) (hw : conjOf w ≠ w)
    (s x t : RamanujanSelberg.G k N) (Y : GL (Fin N) (w.adicCompletion k)) :
    cpt w (g.act s (x * RamanujanSelberg.finitePlaceEmbedding w Y * t⁻¹)) =
      cpt w t * Y⁻¹ * ((cpt w x)⁻¹ * cpt w s * cpt w (g.bar x) * cpt w (g.bar t⁻¹)) := by
  rw [ArtinGaloisProofs.ThetaSpectralExpansion.act_cpt]
  simp only [conjugate_mul₂, map_mul, map_inv, ArtinGaloisProofs.ThetaSpectralExpansion.cpt_jFin_self, ArtinGaloisProofs.ThetaSpectralExpansion.bar_jFin_cpt hCS g w w Y hw,
    mul_one]
  group

theorem infiniteComponent_act_finiteEmbed (g : GlobalChoices k) (u : InfinitePlace k) (w : RamanujanSelberg.Pl k) (s x t : RamanujanSelberg.G k N)
    (Y : GL (Fin N) (w.adicCompletion k)) :
    cI u (g.act s (x * RamanujanSelberg.finitePlaceEmbedding w Y * t⁻¹)) = cI u (g.act s (x * t⁻¹)) := by
  have h1 : cI u (RamanujanSelberg.finitePlaceEmbedding w Y)⁻¹ = 1 :=
    ArtinGaloisProofs.SliceMinorEstimates.complexComponent_inv_eq_one u _ (ArtinGaloisProofs.SlicePoincareMembership.complexComponent_localEmbedding u w Y)
  have h2 : cI u (RamanujanSelberg.finitePlaceEmbedding w Y) = 1 := ArtinGaloisProofs.SlicePoincareMembership.complexComponent_localEmbedding u w Y
  unfold GlobalChoices.act
  simp only [ArtinGaloisProofs.SliceMinorEstimates.complexComponent_mul₂, ArtinGaloisProofs.SystemCentralCharacter.archComponent_bar_eq_map_conj, mul_inv_rev, h1, h2, mul_one, one_mul]

theorem arch_eq {l : (k →+* ℂ) → Multiset ℤ} {κ : ℕ} {Φa : RamanujanSelberg.G k N → ℂ} (h : Arch l κ Φa) (g : GlobalChoices k)
    (w : RamanujanSelberg.Pl k) (s x t : RamanujanSelberg.G k N) (Y : GL (Fin N) (w.adicCompletion k)) :
    Φa (g.act s (x * RamanujanSelberg.finitePlaceEmbedding w Y * t⁻¹)) = Φa (g.act s (x * t⁻¹)) := by
  obtain ⟨x0, Φ, v, hΦ, -⟩ := h
  rw [hΦ, hΦ]
  simp only [infiniteComponent_act_finiteEmbed g _ w s x t Y]

end ArtinGaloisProofs.WhittakerKernelExpansion
