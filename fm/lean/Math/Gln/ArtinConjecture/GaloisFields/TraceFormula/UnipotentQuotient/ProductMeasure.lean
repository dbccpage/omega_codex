import Gln.ArtinConjecture.GaloisFields.TraceFormula.UnipotentQuotient.FundamentalDomain
import Gln.ForMathlib.Compatibility.MemLp
set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
open NumberField MeasureTheory Matrix
open scoped Classical Pointwise
noncomputable section
namespace ArtinGaloisProofs.OrbitalDecomposition
open ArtinGalois.AutomorphicAnalyticInputs ArtinGalois.AdelicMeasuresSpectralDensities ArtinGalois.AsaiFamilyMasses ArtinGalois.SliceCentralCharacter ArtinGalois.EllipticWhittakerLocal DworkFamily.St ArtinGalois.FieldTowers ArtinGalois.AutomorphicHeckeAnalysis.OrbitSumPieces ArtinGalois.AutomorphicHeckeAnalysis.OneCut ArtinGalois.AutomorphicHeckeAnalysis.UnipotentQuotientCoordinates
variable {k : Fld} [NumberField k] [IsCMField k]

theorem prod_form (g : GlobalChoices k) (N : ℕ) (e : ConjFixedAdelicUnipotent g N × UnipotentSectionCoordinates g N ≃ᵐ AdelicUpperUnipotent k N) (he : IsCoord g N e) (μp : Measure (ConjFixedAdeles g))
    [μp.IsAddHaarMeasure] (hsplit : g.μ = (μp.prod g.μm).map (SA g)) :
    (g.Z N).μU = (((Measure.pi fun _ : Tri N => μp).map (EPm g N)).prod (μY g N 0)).map e := by
  have : g.μ.IsAddHaarMeasure := g.hμ.1
  have : LocallyCompactSpace (ConjFixedAdeles g) := lcAp g
  have : SigmaCompactSpace (ConjFixedAdeles g) := sigmaCompactSpace_of_locallyCompact_secondCountable
  have hc := unipotentHaar_eq_entryMeasure g N
  have : SigmaFinite μp := inferInstance
  have hsf : SigmaFinite ((μp.prod g.μm).map (SA g)) := by rw [← hsplit]; infer_instance
  let P := (Measure.pi fun _ : Tri N => μp).prod (Measure.pi fun _ : Tri N => g.μm)
  let A := MeasurableEquiv.arrowProdEquivProdArrow (ConjFixedAdeles g) (AntiInvariantAdeles g.c) (Tri N)
  let Ψ' : (Tri N → ConjFixedAdeles g) × (Tri N → AntiInvariantAdeles g.c) → (Tri N → ConjFixedAdeles g) × (Tri N → AntiInvariantAdeles g.c) := fun q => (q.1, Psi g q.1 q.2)
  have hΨm : Measurable Ψ' := measurable_fst.prodMk (Psi_meas g N)
  have hΨ : MeasurePreserving Ψ' P P :=
    MeasurePreserving.skew_product (f := id) (g := fun x b => Psi g x b) (MeasurePreserving.id _) (Psi_meas g N)
      (Filter.Eventually.of_forall fun x => (Psi_mp g N x).map_eq)
  have hA := (measurePreserving_arrowProdEquivProdArrow (ConjFixedAdeles g) (AntiInvariantAdeles g.c) (Tri N) (fun _ => μp) (fun _ => g.μm)).symm
  have hSm : Measurable fun (w : Tri N → ConjFixedAdeles g × AntiInvariantAdeles g.c) (p : Tri N) => SA g (w p) :=
    CompatibilityTheory.measurable_pi_lambda _ fun p => (SA g).continuous.measurable.comp (measurable_pi_apply p)
  have hpi : Measure.pi (fun _ : Tri N => g.μ) =
      P.map ((fun (w : Tri N → ConjFixedAdeles g × AntiInvariantAdeles g.c) (p : Tri N) => SA g (w p)) ∘ A.symm ∘ Ψ') := by
    rw [← Measure.map_map hSm (A.symm.measurable.comp hΨm), ← Measure.map_map A.symm.measurable hΨm, hΨ.map_eq,
      hA.map_eq]
    conv_lhs => rw [hsplit]
    exact (Measure.pi_map_pi (fun _ => (SA g).continuous.measurable.aemeasurable)).symm
  have hcomp : (UnipotentEntryMeasurableEquiv k N) ∘ ((fun (w : Tri N → ConjFixedAdeles g × AntiInvariantAdeles g.c) (p : Tri N) => SA g (w p)) ∘ A.symm ∘ Ψ') =
      e ∘ Prod.map (EPm g N) (Rb g) := by
    funext q
    show (UnipotentEntryMeasurableEquiv k N _ : AdelicUpperUnipotent k N) = e (EPm g N q.1, Rb g q.2)
    apply Subtype.ext; apply Units.ext
    rw [he, Units.val_mul, val_conjFixedEntryEquiv, uH_zero_Rb_eq_uT, uT_val_eq_mT, uT_val_eq_mT, unitriangular_fixed_mul_antiFixed, EM_apply, EU_val_eq_mT]
    rfl
  have hRm : Measurable (Rb g (N := N)) := by
    refine Measurable.prodMk ?_ measurable_const
    exact CompatibilityTheory.measurable_pi_lambda _ fun q => measurable_pi_apply _
  have hRmap : (Measure.pi fun _ : Tri N => g.μm).map (Rb g) = μY g N 0 := by
    have h1 : Measurable fun a : (QL.InertMiddleCoordinates N 0 → AntiInvariantAdeles g.c) => (a, fun _ : QL.OffBlockIndex N 0 => (0 : RamanujanSelberg.Ad k)) :=
      measurable_id.prodMk measurable_const
    have h2 : Measurable fun (b : Tri N → AntiInvariantAdeles g.c) (q : QL.InertMiddleCoordinates N 0) => b (eYM N q) :=
      CompatibilityTheory.measurable_pi_lambda _ fun q => measurable_pi_apply _
    rw [μY_eq, ← map_reindex g.μm N, Measure.map_map h1 h2]
    rfl
  have : SigmaFinite ((Measure.pi fun _ : Tri N => μp).map (EPm g N)) := (EPm g N).sigmaFinite_map
  have : SigmaFinite (Measure.pi fun _ : QL.InertMiddleCoordinates N 0 => g.μm) := inferInstance
  have : SigmaFinite (Measure.pi fun _ : QL.OffBlockIndex N 0 => g.μ) := inferInstance
  have hY : SigmaFinite (μY g N 0) := by
    show SigmaFinite ((Measure.pi fun _ : QL.InertMiddleCoordinates N 0 => g.μm).prod (Measure.pi fun _ : QL.OffBlockIndex N 0 => g.μ))
    infer_instance
  have : SigmaFinite ((Measure.pi fun _ : Tri N => g.μm).map (Rb g)) := by rw [hRmap]; exact hY
  rw [hc, mU, hpi, Measure.map_map (UnipotentEntryMeasurableEquiv k N).measurable (hSm.comp (A.symm.measurable.comp hΨm)), hcomp,
    ← Measure.map_map e.measurable ((EPm g N).measurable.prodMap hRm), ← Measure.map_prod_map _ _ (EPm g N).measurable hRm,
    hRmap]
end ArtinGaloisProofs.OrbitalDecomposition
