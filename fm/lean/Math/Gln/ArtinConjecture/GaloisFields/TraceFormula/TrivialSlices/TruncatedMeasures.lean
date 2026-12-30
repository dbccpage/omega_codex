import Gln.ArtinConjecture.GaloisFields.Statements.TestFunctions.UniformPureSystems
set_option autoImplicit false
open NumberField MeasureTheory
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.TrivialSliceTruncatedMeasures
open ArtinGalois.AutomorphicAnalyticInputs ArtinGalois.AdelicMeasuresSpectralDensities ArtinGalois.AsaiFamilyMasses ArtinGalois.SliceCentralCharacter ArtinGalois.EllipticWhittakerLocal DworkFamily.St ArtinGalois.FieldTowers ArtinGalois.AW ArtinGalois.PW ArtinGalois.AW.Places ArtinGalois.BaseChangeLemmaOfInputs ArtinGalois.Aut ArtinGalois.Pair ArtinGalois.Par ArtinGalois.AutomorphicHeckeAnalysis.L8

theorem truncatedMeasure_eq_of_slice_eq {k : Fld} [NumberField k] [IsCMField k] (g : GlobalChoices k) (N r : ℕ) (Φ Φ' : RamanujanSelberg.G k N → ℂ) (M : ℝ)
    (P : Finset (places k).V) (Λ Λ' : ConfigurationMeasure k)
    (hΛ : IsLamP g N r Φ M P Λ) (hΛ' : IsLamP g N r Φ' M P Λ')
    (H : ∀ (Sg Sg' : ValuationSlice k → Finset (RamanujanSelberg.Pl k)) (ν ν' : ValuationSlice k → Measure (ArtinGalois.Pair.Dat k)) (d d' : ValuationSlice k → ArtinGalois.Pair.Dat k → ℂ),
      (∀ t, (g.Z r).Unr (Sg t) ∧ (g.Z r).InPoincareClosure (Sg t) ((g.Z r).P (slice g N r Φ M t)) ∧
        (g.Z r).IsWhittakerSpectralMeasure (Sg t) ((g.Z r).P (slice g N r Φ M t)) (ν t) (d t)) →
      (∀ t, (g.Z r).Unr (Sg' t) ∧ (g.Z r).InPoincareClosure (Sg' t) ((g.Z r).P (slice g N r Φ' M t)) ∧
        (g.Z r).IsWhittakerSpectralMeasure (Sg' t) ((g.Z r).P (slice g N r Φ' M t)) (ν' t) (d' t)) →
      ∀ (m : ℕ) (π : Fin m → Form k) (F : (Fin m → ℝ) → ℂ), Measurable F → (∃ B, ∀ t, ‖F t‖ ≤ B) →
      ∀ t : {t : ValuationSlice k // ∀ v ∈ t.support, v ∈ P},
        ∫ x, lift (Sg t.1) π F x * d t.1 x ∂ν t.1 = ∫ x, lift (Sg' t.1) π F x * d' t.1 x ∂ν' t.1)
    (m : ℕ) (π : Fin m → Form k) (hπ : ∑ a, (π a).out.1.n = r) (F : (Fin m → ℝ) → ℂ) (hF : Measurable F)
    (hB : ∃ B, ∀ t, ‖F t‖ ≤ B) :
    ∫ t, F t * Λ.d π t ∂Λ.ν π = ∫ t, F t * Λ'.d π t ∂Λ'.ν π := by
  obtain ⟨Sg, ν, d, h1, -, h3⟩ := hΛ
  obtain ⟨Sg', ν', d', h1', -, h3'⟩ := hΛ'
  have e := H Sg Sg' ν ν' d d' h1 h1' m π F hF hB
  have s1 := h3 m π hπ F hF hB
  have s2 := h3' m π hπ F hF hB
  simp_rw [e] at s1
  exact s1.unique s2

theorem unr_mono {k : Type} [Field k] [NumberField k] {r : ℕ} (Z : Fix k r) {Sg Sg' : Finset (RamanujanSelberg.Pl k)} (hs : Sg ⊆ Sg')
    (h : Z.Unr Sg) : Z.Unr Sg' := fun v hv => h v (fun hv' => hv (hs hv'))

theorem inH_mono {k : Type} [Field k] [NumberField k] {r : ℕ} (Z : Fix k r) {Sg Sg' : Finset (RamanujanSelberg.Pl k)} (hs : Sg ⊆ Sg')
    {w : RamanujanSelberg.G k r → ℂ} (h : Z.InPoincareClosure Sg w) : Z.InPoincareClosure Sg' w := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := h
  refine ⟨h1, h2, fun v hv => h3 v (fun hv' => hv (hs hv')), h4, fun e he => ?_⟩
  obtain ⟨h, c1, c2, c3, c4⟩ := h5 e he
  exact ⟨h, c1, c2, fun v hv => c3 v (fun hv' => hv (hs hv')), c4⟩

end ArtinGaloisProofs.TrivialSliceTruncatedMeasures
