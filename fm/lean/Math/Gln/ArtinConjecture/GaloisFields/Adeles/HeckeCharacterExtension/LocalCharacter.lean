import Gln.ArtinConjecture.GaloisFields.Adeles.HeckeCharacterExtension.FiniteOrderGlobalization
import Gln.ArtinConjecture.GaloisFields.Statements.BaseChange.Globalization
set_option autoImplicit false
noncomputable section
open ArtinGaloisProofs.WeilCharacterGlobalExtension

theorem ArtinGalois.LocalGlobalisation.heckeExtensionOfLocalLanglands_holds : ArtinGalois.LocalGlobalisation.HeckeExtensionOfLocalLanglands := by
  unfold ArtinGalois.LocalGlobalisation.HeckeExtensionOfLocalLanglands ArtinGalois.LocalGlobalisation.HkExt
  intro hL L2 K _ u μ hμ hm
  obtain ⟨m, hm0, hmf⟩ := hm
  obtain ⟨a, ε, r, hIsL⟩ := hL.2.2.1
  obtain ⟨ω, f, hωa, hωk⟩ := loc hL L2 hIsL (LocalCorrespondence.lf u) μ hμ
  have hfin : ∀ z, ω z ^ m = 1 := fun z => by
    obtain ⟨w, rfl⟩ := (hIsL.1 (LocalCorrespondence.lf u)).1 z
    rw [← hωa, hmf]
  obtain ⟨χ, hk, ⟨N, N0, hN⟩, hj⟩ := glob u ω (ker_open (LocalCorrespondence.lf u) ω f hωk) m hm0 hfin
  obtain ⟨hcusp, hsph⟩ := (ArtinGalois.LocalGlobalCompatibilityInputs.hkForm_holds K).1 χ hk
  have h1 : (χ (Matrix.GeneralLinearGroup.det (1 : RamanujanSelberg.G K 1)) : ℂ) = 1 := by simp
  refine ⟨⟨1, one_pos, _, hcusp⟩, rfl, hsph, ⟨N, N0, fun g => ?_⟩, ?_, fun a' ha' w => ?_⟩
  · show (χ (Matrix.GeneralLinearGroup.det g) : ℂ) ^ N = (χ (Matrix.GeneralLinearGroup.det (1 : RamanujanSelberg.G K 1)) : ℂ) ^ N
    rw [h1, one_pow, ← Circle.coe_pow, hN, Circle.coe_one]
  · show (χ (Matrix.GeneralLinearGroup.det (1 : RamanujanSelberg.G K 1)) : ℂ) ≠ 0
    rw [h1]; exact one_ne_zero
  · rw [hL.2.2.2.1 a' a ha' hIsL.1]
    show (χ (Matrix.GeneralLinearGroup.det (RamanujanSelberg.finitePlaceEmbedding u (RamanujanSelberg.blockScalarDiagonal 1 (a (LocalCorrespondence.lf u) w)))) : ℂ) =
      (μ w : ℂ) * (χ (Matrix.GeneralLinearGroup.det (1 : RamanujanSelberg.G K 1)) : ℂ)
    rw [h1, mul_one, hj, hωa]
