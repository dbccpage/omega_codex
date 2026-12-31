import Gln.ArtinConjecture.GaloisFields.Statements.Slices.SliceMeasureTransport
set_option autoImplicit false
set_option linter.unusedVariables false
open NumberField MeasureTheory
noncomputable section
namespace ArtinGaloisProofs.SpectralMeasureExistence
open ArtinGalois.AutomorphicAnalyticInputs ArtinGalois.AdelicMeasuresSpectralDensities ArtinGalois.AsaiFamilyMasses ArtinGalois.SliceCentralCharacter DworkFamily.St ArtinGalois.FieldTowers ArtinGalois.AW ArtinGalois.PW ArtinGalois.AW.Places ArtinGalois.BaseChangeLemmaOfInputs ArtinGalois.Aut ArtinGalois.Pair ArtinGalois.Par

abbrev CfO (k : Fld) [NumberField k] [IsCMField k] (r : ℕ) : Type :=
  Σ m : Fin (r + 1), {π : Fin m → ArtinGalois.PW.Form k // ∑ a, (π a).out.1.n = r}

def SliceMeasureTransfer : Prop := Tree → ArtinGalois.BaseChangeIntermediate.NearPar → ∀ (k : Fld) [NumberField k] [IsCMField k] (r : ℕ) (Z : Fix k r) (Sg : Finset (RamanujanSelberg.Pl k))
  (w : RamanujanSelberg.G k r → ℂ) (ν : Measure (ArtinGalois.Pair.Dat k)) (d : ArtinGalois.Pair.Dat k → ℂ), 0 < r → Z.IsWhittakerSpectralMeasure Sg w ν d →
  ∃ Λ : ConfigurationMeasure k, (∀ (m : ℕ) (π : Fin m → ArtinGalois.PW.Form k), ∑ a, (π a).out.1.n = r → ∀ F : (Fin m → ℝ) → ℂ, Measurable F →
      (∃ B, ∀ t, ‖F t‖ ≤ B) → ∫ x, lift Sg π F x * d x ∂ν = ∫ t, F t * Λ.d π t ∂Λ.ν π) ∧
    HasSum (fun c : CfO k r => ((c.1.val.factorial : ℂ))⁻¹ * ∫ t, Λ.d c.2.1 t ∂Λ.ν c.2.1) (∫ x, d x ∂ν) ∧
    ∑' c : CfO k r, Λ.ν c.2.1 Set.univ ≤ (r.factorial : ENNReal) * ν Set.univ

def SliceMeasureSum : Prop := ∀ (k : Fld) [NumberField k] [IsCMField k] (r : ℕ) {ι : Type} (Λt : ι → ConfigurationMeasure k) (E : ι → ℂ) (Et : ℂ),
  (∀ t, HasSum (fun c : CfO k r => ((c.1.val.factorial : ℂ))⁻¹ * ∫ s, (Λt t).d c.2.1 s ∂(Λt t).ν c.2.1) (E t)) →
  HasSum E Et → ∑' t, ∑' c : CfO k r, (Λt t).ν c.2.1 Set.univ < ⊤ →
  ∃ Λ : ConfigurationMeasure k, (∀ (m : ℕ) (π : Fin m → ArtinGalois.PW.Form k), ∑ a, (π a).out.1.n = r → ∀ F : (Fin m → ℝ) → ℂ, Measurable F →
      (∃ B, ∀ s, ‖F s‖ ≤ B) → HasSum (fun t => ∫ s, F s * (Λt t).d π s ∂(Λt t).ν π) (∫ s, F s * Λ.d π s ∂Λ.ν π)) ∧
    HasSum (fun c : CfO k r => ((c.1.val.factorial : ℂ))⁻¹ * ∫ s, Λ.d c.2.1 s ∂Λ.ν c.2.1) Et ∧
    ∑' c : CfO k r, Λ.ν c.2.1 Set.univ ≤ ∑' t, ∑' c : CfO k r, (Λt t).ν c.2.1 Set.univ

theorem omEx_of_sliceMeasureTransfer_of_glueL (hX : ArtinGalois.BaseChangeLemmaOfInputs.FormOps → SliceMeasureTransfer) (hG : SliceMeasureSum) : ArtinGalois.AutomorphicHeckeAnalysis.SliceMeasureTransport.SliceSpectralMeasureExists := by
  unfold ArtinGalois.AutomorphicHeckeAnalysis.SliceMeasureTransport.SliceSpectralMeasureExists
  intro hT hNP _ hFO _ _ k _ _ r Z ι Sg w ν d hr hSM hsum
  choose Λt hΛ1 hΛ2 hΛ3 using fun t => hX hFO hT hNP k r Z (Sg t) (w t) (ν t) (d t) hr (hSM t)
  have hfin : ∀ t, IsFiniteMeasure (ν t) := fun t => (hSM t).1
  have hnorm : ∀ t, ‖∫ x, d t x ∂ν t‖ ≤ (ν t Set.univ).toReal := fun t => by
    have h := norm_integral_le_of_norm_le_const (μ := ν t) (f := d t) (C := 1) (Filter.Eventually.of_forall (hSM t).2.2.1)
    simpa [Measure.real] using h
  have hsE : Summable fun t => ∫ x, d t x ∂ν t :=
    Summable.of_norm_bounded (ENNReal.summable_toReal hsum.ne) hnorm
  have hmass : ∑' t, ∑' c : CfO k r, (Λt t).ν c.2.1 Set.univ < ⊤ := by
    calc ∑' t, ∑' c : CfO k r, (Λt t).ν c.2.1 Set.univ ≤ ∑' t, (r.factorial : ENNReal) * ν t Set.univ :=
          ENNReal.tsum_le_tsum hΛ3
      _ = (r.factorial : ENNReal) * ∑' t, ν t Set.univ := ENNReal.tsum_mul_left
      _ < ⊤ := ENNReal.mul_lt_top (ENNReal.natCast_lt_top _) hsum
  obtain ⟨Λ, h1, -, -⟩ := hG k r Λt (fun t => ∫ x, d t x ∂ν t) _ hΛ2 hsE.hasSum hmass
  refine ⟨Λ, fun m π hπ F hF hB => ?_⟩
  have := h1 m π hπ F hF hB
  simpa only [fun t => hΛ1 t m π hπ F hF hB] using this
end ArtinGaloisProofs.SpectralMeasureExistence
