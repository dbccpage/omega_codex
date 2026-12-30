import Gln.ArtinConjecture.GaloisFields.Statements.Orbits.UnfoldingTiling
import Gln.ForMathlib.Compatibility.MemLp
import Gln.ArtinConjecture.GaloisFields.TraceFormula.OrbitSum.UnipotentVolume
set_option autoImplicit false
open NumberField Matrix MeasureTheory
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.MiddleUnipotentHaar
open ArtinGalois.AutomorphicAnalyticInputs ArtinGalois.AdelicMeasuresSpectralDensities ArtinGalois.AsaiFamilyMasses ArtinGalois.SliceCentralCharacter ArtinGalois.EllipticWhittakerLocal DworkFamily.St ArtinGalois.FieldTowers ArtinGalois.AutomorphicHeckeAnalysis.OrbitSumPieces ArtinGaloisProofs.OrbitalDecomposition

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

variable {k : Fld} [NumberField k] [IsCMField k]

def piY (N : ℕ) (c : ArtinGalois.AutomorphicHeckeAnalysis.UnipotentMeasureInputs.YCo k N 0) : Tri N → RamanujanSelberg.Ad k := fun p => c.1 ((eYM N).symm p)

lemma yfull_eq (N : ℕ) (c : ArtinGalois.AutomorphicHeckeAnalysis.UnipotentMeasureInputs.YCo k N 0) : ArtinGalois.AutomorphicHeckeAnalysis.UnipotentMeasureInputs.yfull N 0 c = uT (piY N c) := by
  unfold ArtinGalois.AutomorphicHeckeAnalysis.UnipotentMeasureInputs.yfull
  rw [← un_mT_eq_uT]
  congr 1
  ext i j
  have hi := i.isLt
  by_cases h1 : i = j
  · subst h1; simp [mT]
  · by_cases h2 : i < j
    · have h3 : ¬ N - 0 ≤ i.val := by omega
      have h4 : 0 ≤ i.val ∧ j.val < N - 0 := ⟨Nat.zero_le _, by have := j.isLt; omega⟩
      simp only [of_apply, if_neg h1, Nat.not_lt_zero, not_false_eq_true, h3, and_self, h2, true_and, dif_pos, h4]
      rw [mT_apply_of_lt _ h2]; rfl
    · simp [mT, h1, h2]

lemma yfull_comp (N : ℕ) :
    ArtinGalois.AutomorphicHeckeAnalysis.UnipotentMeasureInputs.yfull (k := k) N 0 = (fun u : AdelicUpperUnipotent k N => (u : RamanujanSelberg.G k N)) ∘ UnipotentEntryMeasurableEquiv k N ∘ piY N := by
  funext c
  simp only [Function.comp]
  rw [yfull_eq]
  apply Units.ext
  rw [uT_val_eq_mT, EM_apply, EU_val_eq_mT]

lemma measurable_triangularCoordProj (N : ℕ) : Measurable (piY (k := k) N) :=
  CompatibilityTheory.measurable_pi_lambda _ fun p => (measurable_pi_apply _).comp measurable_fst

lemma map_triangularCoordProj_eq_pi (g : GlobalChoices k) (N : ℕ) :
    (ArtinGalois.AutomorphicHeckeAnalysis.UnfoldingTilingPieces.νX g N 0).map (piY N) = Measure.pi fun _ : Tri N => g.μ := by
  have h1 : Measurable fun a : (QL.InertMiddleCoordinates N 0 → RamanujanSelberg.Ad k) => (a, fun _ : QL.OffBlockIndex N 0 => (0 : RamanujanSelberg.Ad k)) :=
    measurable_id.prodMk measurable_const
  have h2 : Measurable fun (b : Tri N → RamanujanSelberg.Ad k) (q : QL.InertMiddleCoordinates N 0) => b (eYM N q) :=
    CompatibilityTheory.measurable_pi_lambda _ fun q => measurable_pi_apply _
  have : g.μ.IsAddHaarMeasure := g.hμ.1
  unfold ArtinGalois.AutomorphicHeckeAnalysis.UnfoldingTilingPieces.νX
  rw [Measure.pi_of_empty (fun _ : QL.OffBlockIndex N 0 => g.μ) (fun _ => (0 : RamanujanSelberg.Ad k)), Measure.prod_dirac, ← map_reindex g.μ N,
    Measure.map_map h1 h2, Measure.map_map (measurable_triangularCoordProj N) (h1.comp h2)]
  have e : piY N ∘ (fun a : (QL.InertMiddleCoordinates N 0 → RamanujanSelberg.Ad k) => (a, fun _ : QL.OffBlockIndex N 0 => (0 : RamanujanSelberg.Ad k))) ∘
      (fun (b : Tri N → RamanujanSelberg.Ad k) (q : QL.InertMiddleCoordinates N 0) => b (eYM N q)) = id := by
    funext b p; simp [piY]
  rw [e, Measure.map_id]

lemma unipotentHaar_map_coe_eq_map_coords (g : GlobalChoices k) (N : ℕ) :
    (g.Z N).μU.map (fun u : AdelicUpperUnipotent k N => (u : RamanujanSelberg.G k N)) = (ArtinGalois.AutomorphicHeckeAnalysis.UnfoldingTilingPieces.νX g N 0).map (ArtinGalois.AutomorphicHeckeAnalysis.UnipotentMeasureInputs.yfull N 0) := by
  have hc : Measurable fun u : AdelicUpperUnipotent k N => (u : RamanujanSelberg.G k N) := continuous_subtype_val.measurable
  rw [yfull_comp, ← Measure.map_map hc ((UnipotentEntryMeasurableEquiv k N).measurable.comp (measurable_triangularCoordProj N)),
    ← Measure.map_map (UnipotentEntryMeasurableEquiv k N).measurable (measurable_triangularCoordProj N), map_triangularCoordProj_eq_pi, unipotentHaar_eq_entryMeasure]
  rfl

end ArtinGaloisProofs.MiddleUnipotentHaar

theorem ArtinGalois.AutomorphicHeckeAnalysis.UnfoldingTilingPieces.midHaar_holds : ArtinGalois.AutomorphicHeckeAnalysis.UnfoldingTilingPieces.MidHaar := by
  unfold ArtinGalois.AutomorphicHeckeAnalysis.UnfoldingTilingPieces.MidHaar
  intro k _ _ g m _ _
  obtain ⟨e, he⟩ := ArtinGaloisProofs.OrbitalDecomposition.unipotentMeasurableCoordinates_holds k g m
  obtain ⟨ν, hP⟩ := ArtinGaloisProofs.OrbitalDecomposition.unipotentHaarProduct_holds k g m e he
  obtain ⟨D, hD⟩ := ArtinGaloisProofs.OrbitalDecomposition.unipotentFundamentalDomainExists_holds k g m e ν he hP
  exact ⟨e, ν, D, he, hP, hD, ArtinGaloisProofs.OrbitalDecomposition.unipotentQuotientVolumeOne_holds k g m e ν D he hP hD, ArtinGaloisProofs.MiddleUnipotentHaar.unipotentHaar_map_coe_eq_map_coords g m⟩
