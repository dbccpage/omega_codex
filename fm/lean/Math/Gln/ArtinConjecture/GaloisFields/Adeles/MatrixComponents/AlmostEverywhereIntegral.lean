import Gln.ArtinConjecture.GaloisFields.Adeles.MatrixComponents.IdempotentProjection
set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
open NumberField MeasureTheory
open scoped Classical ComplexConjugate
noncomputable section
namespace ArtinGaloisProofs.PureTensorDecomposition
open ArtinGalois.AutomorphicAnalyticInputs ArtinGalois.AdelicMeasuresSpectralDensities ArtinGalois.AsaiFamilyMasses ArtinGalois.SliceCentralCharacter ArtinGalois.EllipticWhittakerLocal DworkFamily.St ArtinGalois.FieldTowers ArtinGalois.AW ArtinGalois.PW ArtinGalois.AW.Places ArtinGalois.BaseChangeLemmaOfInputs ArtinGalois.AutomorphicHeckeAnalysis.ConverseTheoremMasses ArtinGalois.AutomorphicHeckeAnalysis.SpectralMassPieces
  ArtinGalois.AutomorphicHeckeAnalysis.MassIdentityPieces ArtinGalois.AutomorphicHeckeAnalysis.SpectralProjectionPieces ArtinGalois.AutomorphicHeckeAnalysis.MassGlobalUnfolding ArtinGalois.AutomorphicHeckeAnalysis.Mt ArtinGalois.AutomorphicHeckeAnalysis.L9 ArtinGalois.AutomorphicHeckeAnalysis.Mz ArtinGalois.AutomorphicHeckeAnalysis.TensorProductFactorisation

section loc
variable {k : Fld} [NumberField k] [IsCMField k] {N : ℕ}

theorem notMem_placesAbove_iff {E : Finset (places k).V} {w : RamanujanSelberg.Pl k} : w ∉ FinitePlacesOver E ↔ ∀ v ∈ E, w ≠ v.1 ∧ w ≠ conjOf v.1 := by
  simp only [FinitePlacesOver, Finset.mem_union, Finset.mem_image, not_or, not_exists, not_and]
  constructor
  · rintro ⟨h1, h2⟩ v hv
    exact ⟨fun e => h1 v hv e.symm, fun e => h2 v hv e.symm⟩
  · intro h
    exact ⟨fun v hv e => (h v hv).1 e.symm, fun v hv e => (h v hv).2 e.symm⟩

theorem mem_placesAbove_of_mem {E : Finset (places k).V} {v : (places k).V} (hv : v ∈ E) : v.1 ∈ FinitePlacesOver E :=
  Finset.mem_union_left _ (Finset.mem_image_of_mem _ hv)
theorem conjOf_mem_placesAbove_of_mem {E : Finset (places k).V} {v : (places k).V} (hv : v ∈ E) : conjOf v.1 ∈ FinitePlacesOver E :=
  Finset.mem_union_right _ (Finset.mem_image_of_mem (fun v : (places k).V => conjOf v.1) hv)

theorem mem_glIntegers_of_entries_integral (v : RamanujanSelberg.Pl k) (M : GL (Fin N) (v.adicCompletion k))
    (h1 : ∀ a b, M.val a b ∈ v.adicCompletionIntegers k) (h2 : ∀ a b, (M⁻¹).val a b ∈ v.adicCompletionIntegers k) :
    M ∈ RamanujanSelberg.KO v N := by
  let A : Matrix (Fin N) (Fin N) (v.adicCompletionIntegers k) := Matrix.of fun a b => ⟨M.val a b, h1 a b⟩
  let B : Matrix (Fin N) (Fin N) (v.adicCompletionIntegers k) := Matrix.of fun a b => ⟨(M⁻¹).val a b, h2 a b⟩
  have hAB : A * B = 1 := by
    apply Matrix.map_injective (f := (v.adicCompletionIntegers k).subtype) Subtype.val_injective
    show (A * B).map (v.adicCompletionIntegers k).subtype = (1 : Matrix (Fin N) (Fin N) _).map _
    rw [Matrix.map_mul, Matrix.map_one _ (map_zero _) (map_one _)]
    exact M.mul_inv
  have hBA : B * A = 1 := by
    apply Matrix.map_injective (f := (v.adicCompletionIntegers k).subtype) Subtype.val_injective
    show (B * A).map (v.adicCompletionIntegers k).subtype = (1 : Matrix (Fin N) (Fin N) _).map _
    rw [Matrix.map_mul, Matrix.map_one _ (map_zero _) (map_one _)]
    exact M.inv_mul
  exact ⟨⟨A, B, hAB, hBA⟩, Units.ext rfl⟩

theorem eventually_cofinite_component_mem_glIntegers (s : RamanujanSelberg.G k N) : ∀ᶠ v in Filter.cofinite, cpt v s ∈ RamanujanSelberg.KO v N := by
  have hent : ∀ (M : Matrix (Fin N) (Fin N) (RamanujanSelberg.Ad k)), ∀ᶠ v in Filter.cofinite,
      ∀ a b, (M a b).2 v ∈ v.adicCompletionIntegers k := by
    intro M
    simp only [Filter.eventually_all]
    intro a b
    exact (M a b).2.2
  filter_upwards [hent s.val, hent (s⁻¹).val] with v h1 h2
  exact mem_glIntegers_of_entries_integral v (cpt v s) (fun a b => h1 a b) (fun a b => by rw [← map_inv]; exact h2 a b)

theorem conjugateWhittakerFunction_congr (w : RamanujanSelberg.Pl k) (Wf Wf' : ∀ w : RamanujanSelberg.Pl k, GL (Fin N) (w.adicCompletion k) → ℂ)
    (h : Wf (conjOf w) = Wf' (conjOf w)) : ConjugateWhittakerFunction w Wf = ConjugateWhittakerFunction w Wf' := by
  funext y; simp only [ConjugateWhittakerFunction, h]
end loc
end ArtinGaloisProofs.PureTensorDecomposition
