import Gln.ArtinConjecture.GaloisFields.Statements.TensorProductTheorem.Pieces
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.PeterssonPositivity.Positivity
import Gln.ArtinConjecture.GaloisFields.Statements.ConditionalForms.Part18
set_option autoImplicit false
set_option linter.unusedVariables false
open NumberField MeasureTheory
open scoped Classical ComplexConjugate
noncomputable section

namespace ArtinGaloisProofs.MeanTestArchimedean
open ArtinGalois.AutomorphicAnalyticInputs ArtinGalois.AdelicMeasuresSpectralDensities ArtinGalois.AsaiFamilyMasses ArtinGalois.SliceCentralCharacter ArtinGalois.EllipticWhittakerLocal DworkFamily.St ArtinGalois.FieldTowers ArtinGalois.AW ArtinGalois.PW ArtinGalois.AW.Places ArtinGalois.BaseChangeLemmaOfInputs ArtinGalois.AutomorphicHeckeAnalysis.ConverseTheoremMasses ArtinGalois.AutomorphicHeckeAnalysis.SpectralMassPieces
  ArtinGalois.AutomorphicHeckeAnalysis.MassIdentityPieces ArtinGalois.AutomorphicHeckeAnalysis.SpectralProjectionPieces ArtinGalois.AutomorphicHeckeAnalysis.MassGlobalUnfolding ArtinGalois.AutomorphicHeckeAnalysis.Mt ArtinGalois.AutomorphicHeckeAnalysis.L9 ArtinGalois.AutomorphicHeckeAnalysis.Mz ArtinGalois.AutomorphicHeckeAnalysis.TensorDecompositionPieces

theorem tensorY_of (h3 : WhittakerCoefficientInjective₂) (h4 : PeterssonNormDefiniteOnVectors) (hD : GoodVectorFactorisableSum) (hT : TransY) : TensorY := by
  intro hH k _ _ k' L K _ _ hS T gc hB g n O hn κ Tw hN S hW
  have h3' := h3 hH k k' L K hS T gc hB g n O hn Tw hN
  have h4' := h4 hH k k' L K hS T gc hB g n O hn Tw hN
  have hD' := hD hH k k' L K hS T gc hB g n O hn κ Tw hN S hW
  have hT' := hT hH k k' L K hS T gc hB g n O hn κ Tw hN S hW
  let V : Submodule ℂ (ArF k (2 * n + 1)) :=
    { carrier := {Wi | ∀ i (τ : ArtinGalois.PW.Mem Tw i) Wf, InMod2 g (ArtinGalois.AutomorphicHeckeAnalysis.L12.E0 S) τ Wf →
        ∃ φ, IsVectorOfMember τ φ ∧ IsKFiniteUnramifiedOff (ArtinGalois.AutomorphicHeckeAnalysis.L12.E0 S) φ ∧ WhittakerFactorsOverFinitePlaces g φ Wi Wf}
      zero_mem' := by
        intro i τ Wf _
        refine ⟨0, inSp_zero_function hN τ, goodE_zero _, fun x => ?_⟩
        simp [whittakerCoeff_zero₂]
      add_mem' := by
        intro W₁ W₂ h₁ h₂ i τ Wf hm
        obtain ⟨φ₁, s₁, e₁, f₁⟩ := h₁ i τ Wf hm
        obtain ⟨φ₂, s₂, e₂, f₂⟩ := h₂ i τ Wf hm
        refine ⟨φ₁ - (-1 : ℂ) • φ₂, inSp_sub_smul _ s₁ s₂, goodE_sub _ e₁ e₂, fun x => ?_⟩
        rw [whittakerCoeff_sub_smul g _ s₁ s₂, f₁ x, f₂ x]
        simp only [Pi.add_apply]; ring
      smul_mem' := by
        intro c W₁ h₁ i τ Wf hm
        obtain ⟨φ₁, s₁, e₁, f₁⟩ := h₁ i τ Wf hm
        refine ⟨0 - (-c) • φ₁, inSp_sub_smul _ (inSp_zero_function hN τ) s₁, goodE_sub _ (goodE_zero _) e₁, fun x => ?_⟩
        rw [whittakerCoeff_sub_smul g _ (inSp_zero_function hN τ) s₁, f₁ x, whittakerCoeff_zero₂]
        simp only [Pi.smul_apply, smul_eq_mul]; ring }
  refine ⟨V, fun i τ => ⟨fun Wi hWi Wf hm => hWi i τ Wf hm, fun φ hφ hg => ?_, h3' i τ, h4' i τ,
    fun φ φ' a h h' => inSp_sub_smul a h h'⟩⟩
  obtain ⟨m, φs, Ws, Wfs, hsum, hj⟩ := hD' i τ φ hφ hg
  refine ⟨m, φs, fun j => if φs j = 0 then 0 else Ws j, Wfs, hsum, fun j => ?_⟩
  obtain ⟨s, e, im, fa⟩ := hj j
  by_cases hz : φs j = 0
  · show _ ∧ _ ∧ (if φs j = 0 then 0 else Ws j) ∈ V ∧ _ ∧ WhittakerFactorsOverFinitePlaces g (φs j) (if φs j = 0 then 0 else Ws j) (Wfs j)
    rw [if_pos hz]
    refine ⟨s, e, V.zero_mem, im, fun x => ?_⟩
    rw [hz, whittakerCoeff_zero₂]; simp
  · show _ ∧ _ ∧ (if φs j = 0 then 0 else Ws j) ∈ V ∧ _ ∧ WhittakerFactorsOverFinitePlaces g (φs j) (if φs j = 0 then 0 else Ws j) (Wfs j)
    rw [if_neg hz]
    exact ⟨s, e, fun i₂ τ₂ Wf hm => hT' i τ (φs j) (Ws j) (Wfs j) s e hz im fa i₂ τ₂ Wf hm, im, fa⟩


theorem head_of (hA : AbsDetRationalProductFormula) (hO : AbOpen) (hC : CenMove) : ArtinGalois.ConditionalImplications.TensorFormOfWhittakerInjective :=
  fun h3 hD hT hUn _ hV => tensorY_of h3 (peterssonNormDefiniteOfFinVolume_of hA hO hC hV hUn) hD hT

end ArtinGaloisProofs.MeanTestArchimedean
