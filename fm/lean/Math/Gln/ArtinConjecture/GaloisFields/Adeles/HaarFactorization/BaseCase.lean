import Gln.ArtinConjecture.GaloisFields.Adeles.HaarFactorization.FubiniOnePlace
set_option autoImplicit false
set_option linter.unusedVariables false
open NumberField MeasureTheory
open scoped Classical SimpleTraceFormula
noncomputable section
namespace ArtinGaloisProofs.GlobalFubiniFactorization
open ArtinGalois.PW ArtinGalois.AutomorphicAnalyticInputs
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false
attribute [-instance] ArtinGalois.AdelicMeasuresSpectralDensities.instMeasurableSpaceGT
attribute [local instance] ArtinGalois.AutomorphicHeckeAnalysis.PeriodInvarianceFactorisation.instMMat

instance borelMat (n : ℕ) : BorelSpace (Matrix (Fin n) (Fin n) ℂ) := ⟨rfl⟩

open scoped Matrix.Norms.Operator in
theorem valEmbC (n : ℕ) : Topology.IsOpenEmbedding (Units.val : GL (Fin n) ℂ → Matrix (Fin n) (Fin n) ℂ) :=
  Units.isOpenEmbedding_val

variable {k : DworkFamily.St.Fld} [NumberField k] [IsCMField k] {N : ℕ}

instance rpEmpty : IsEmpty (AutomorphicRepresentationsGL.RP k) :=
  ⟨fun w => (InfinitePlace.not_isReal_iff_isComplex.2 (IsTotallyComplex.isComplex w.1)) w.2⟩

variable (k N) in
def hJ : SimpleTraceFormula.ArchimedeanGL₄ k N ≃ₜ (InfinitePlace k → GL (Fin N) ℂ) where
  toFun h w := h.2 ⟨w, IsTotallyComplex.isComplex w⟩
  invFun q := (fun w => isEmptyElim w, fun w => q w.1)
  left_inv h := Prod.ext (funext fun w => isEmptyElim w) rfl
  right_inv q := rfl
  continuous_toFun := continuous_pi fun w => (continuous_apply _).comp continuous_snd
  continuous_invFun := continuous_const.prodMk (continuous_pi fun w => continuous_apply w.1)

def J (h : SimpleTraceFormula.ArchimedeanGL₄ k N) : InfinitePlace k → Matrix (Fin N) (Fin N) ℂ := fun w => (hJ k N h w).val

theorem J_emb : Topology.IsOpenEmbedding (J (k := k) (N := N)) :=
  (Topology.IsOpenEmbedding.piMap fun _ => valEmbC N).comp (hJ k N).isOpenEmbedding

def indAll (y : RamanujanSelberg.G k N) : ℂ := if ∀ w, cpt w y ∈ RamanujanSelberg.KO w N then 1 else 0

set_option synthInstance.maxHeartbeats 400000 in
set_option maxHeartbeats 800000 in
theorem base (μ : Measure (RamanujanSelberg.G k N)) [μ.IsHaarMeasure] :
    ∃ (κ : ℂ) (μI : Measure (InfinitePlace k → Matrix (Fin N) (Fin N) ℂ)),
      ∀ F : (InfinitePlace k → Matrix (Fin N) (Fin N) ℂ) → ℂ,
        ∫ y, F (fun w => ArtinGalois.SliceCentralCharacter.cI w y) * indAll y ∂μ = κ * ∫ m, F m ∂μI := by
  haveI : SimpleTraceFormula.LG (SimpleTraceFormula.ArchimedeanGL₄ k N) := SimpleTraceFormula.Soft.locallyCompactGroup_archimedeanGL
  haveI : SimpleTraceFormula.LG (SimpleTraceFormula.GF k N) := SimpleTraceFormula.Soft.locallyCompactGroup_finiteAdelicGL
  haveI : SigmaFinite (Measure.haar : Measure (SimpleTraceFormula.ArchimedeanGL₄ k N)) := inferInstance
  haveI : SigmaFinite (Measure.haar : Measure (SimpleTraceFormula.GF k N)) := inferInstance
  let e0 : RamanujanSelberg.G k N ≃ₜ* SimpleTraceFormula.ArchimedeanGL₄ k N × SimpleTraceFormula.GF k N := RamanujanSelberg.AdelicModelIsomorphism.e
  obtain ⟨c, hc⟩ := haar_gen e0 μ (Measure.haar : Measure (SimpleTraceFormula.ArchimedeanGL₄ k N)) (Measure.haar : Measure (SimpleTraceFormula.GF k N))
  let indF : SimpleTraceFormula.GF k N → ℂ := fun x => if ∀ w, SimpleTraceFormula.cp w x ∈ RamanujanSelberg.KO w N then 1 else 0
  refine ⟨c * ∫ x, indF x ∂(Measure.haar : Measure (SimpleTraceFormula.GF k N)),
    (Measure.haar : Measure (SimpleTraceFormula.ArchimedeanGL₄ k N)).map J, fun F => ?_⟩
  rw [hc, J_emb.measurableEmbedding.integral_map]
  have e : ∀ z : SimpleTraceFormula.ArchimedeanGL₄ k N × SimpleTraceFormula.GF k N,
      F (fun w => ArtinGalois.SliceCentralCharacter.cI w (e0.symm z)) * indAll (e0.symm z) = F (J z.1) * indF z.2 := fun z => by
    have h1 : (fun w => ArtinGalois.SliceCentralCharacter.cI w (e0.symm z)) = J z.1 := funext fun w => by
      rw [infiniteComponent_eq_complexComponent]
      simp only [e0, ContinuousMulEquiv.apply_symm_apply]
      rfl
    have h2 : indAll (e0.symm z) = indF z.2 := by
      unfold indAll
      simp only [cpt_e0, e0, ContinuousMulEquiv.apply_symm_apply]
      rfl
    rw [h1, h2]
  have hp : ∫ z, F (J z.1) * indF z.2 ∂((Measure.haar : Measure (SimpleTraceFormula.ArchimedeanGL₄ k N)).prod (Measure.haar : Measure (SimpleTraceFormula.GF k N))) =
      (∫ x, F (J x) ∂(Measure.haar : Measure (SimpleTraceFormula.ArchimedeanGL₄ k N))) * ∫ x, indF x ∂(Measure.haar : Measure (SimpleTraceFormula.GF k N)) :=
    integral_prod_mul (fun x => F (J x)) indF
  rw [integral_congr_ae (Filter.Eventually.of_forall e), hp]
  ring

end ArtinGaloisProofs.GlobalFubiniFactorization
