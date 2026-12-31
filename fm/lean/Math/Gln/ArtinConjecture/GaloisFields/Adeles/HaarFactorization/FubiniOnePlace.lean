import Gln.ArtinConjecture.GaloisFields.Adeles.HaarFactorization.SplittingOff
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

variable {k : DworkFamily.St.Fld} [NumberField k] [IsCMField k] {N : ℕ}

theorem local_inert {v : (places k).V} (hs : conjOf v.1 = v.1) {f : RamanujanSelberg.G k N → ℂ} (hf : ArtinGalois.AutomorphicHeckeAnalysis.PeriodInvarianceFactorisation.LocalAt v f)
    {y y' : RamanujanSelberg.G k N} (h : cpt v.1 y = cpt v.1 y') : f y = f y' :=
  hf y y' h (by rw [hs]; exact h)

theorem a_lam (v : (places k).V) (f : RamanujanSelberg.G k N → ℂ) (hf : ArtinGalois.AutomorphicHeckeAnalysis.PeriodInvarianceFactorisation.LocalAt v f) :
    ∫ b, f ((eT v).symm (1, b)) ∂(Measure.pi fun w : T v => μW N w.1) = ArtinGalois.AutomorphicHeckeAnalysis.ProductMeasureFubini.productMeasureIntegralAbovePlace (μW N) v f := by
  unfold ArtinGalois.AutomorphicHeckeAnalysis.ProductMeasureFubini.productMeasureIntegralAbovePlace
  split_ifs with hs
  · have hs' : conjOf v.1 ≠ v.1 := hs
    have e : ∀ b : (∀ w : T v, AutomorphicComparison.GLv (Fin N) w.1), f ((eT v).symm (1, b)) =
        f (RamanujanSelberg.finitePlaceEmbedding v.1 (b ⟨v.1, mem_placesAbove_self v⟩) * RamanujanSelberg.finitePlaceEmbedding (conjOf v.1) (b ⟨conjOf v.1, conjOf_mem_placesAbove v⟩)) := fun b =>
      hf _ _ (by rw [cpt_eT_in v _ v.1 (mem_placesAbove_self v), map_mul, ArtinGaloisProofs.EigenfunctionModule₂.cpt_jFin_same,
          ArtinGaloisProofs.EigenfunctionModule₂.cpt_jFin_ne _ _ hs'.symm, mul_one])
        (by rw [cpt_eT_in v _ _ (conjOf_mem_placesAbove v), map_mul, ArtinGaloisProofs.EigenfunctionModule₂.cpt_jFin_same,
          ArtinGaloisProofs.EigenfunctionModule₂.cpt_jFin_ne _ _ hs', one_mul])
    rw [integral_congr_ae (Filter.Eventually.of_forall e)]
    exact integral_pi_placesAbove_split v hs' (fun a c => f (RamanujanSelberg.finitePlaceEmbedding v.1 a * RamanujanSelberg.finitePlaceEmbedding (conjOf v.1) c))
  · have hs' : conjOf v.1 = v.1 := not_not.1 hs
    have e : ∀ b : (∀ w : T v, AutomorphicComparison.GLv (Fin N) w.1), f ((eT v).symm (1, b)) = f (RamanujanSelberg.finitePlaceEmbedding v.1 (b ⟨v.1, mem_placesAbove_self v⟩)) :=
      fun b => local_inert hs' hf (by rw [cpt_eT_in v _ v.1 (mem_placesAbove_self v), ArtinGaloisProofs.EigenfunctionModule₂.cpt_jFin_same])
    rw [integral_congr_ae (Filter.Eventually.of_forall e)]
    exact integral_pi_placesAbove_inert v hs' (fun a => f (RamanujanSelberg.finitePlaceEmbedding v.1 a))

set_option synthInstance.maxHeartbeats 400000 in
set_option maxHeartbeats 800000 in
theorem sp (μ : Measure (RamanujanSelberg.G k N)) [μ.IsHaarMeasure] (v : (places k).V) (Ψ f : RamanujanSelberg.G k N → ℂ)
    (hΨ : IsIndependentOfPlaces (T v) Ψ) (hf : ArtinGalois.AutomorphicHeckeAnalysis.PeriodInvarianceFactorisation.LocalAt v f) :
    ∫ y, Ψ y * f y ∂μ = (∫ y, Ψ y * integralAtPlacesIndicator (T v) y ∂μ) * ArtinGalois.AutomorphicHeckeAnalysis.ProductMeasureFubini.productMeasureIntegralAbovePlace (μW N) v f := by
  haveI : SimpleTraceFormula.LG (SimpleTraceFormula.ArchimedeanGL₄ k N) := SimpleTraceFormula.Soft.locallyCompactGroup_archimedeanGL
  haveI : SimpleTraceFormula.LG (SimpleTraceFormula.FiniteAdelicGLAwayFrom₂ N (T v)) := SimpleTraceFormula.Soft.locallyCompactGroup_glAwayFromS (T v)
  haveI : SimpleTraceFormula.LG (SimpleTraceFormula.ArchimedeanGL₄ k N × SimpleTraceFormula.FiniteAdelicGLAwayFrom₂ N (T v)) := { toBorelSpace := inferInstance }
  haveI : SimpleTraceFormula.LG (∀ w : T v, AutomorphicComparison.GLv (Fin N) w.1) := { toBorelSpace := inferInstance }
  haveI : SigmaFinite (Measure.haar : Measure (SimpleTraceFormula.ArchimedeanGL₄ k N × SimpleTraceFormula.FiniteAdelicGLAwayFrom₂ N (T v))) := inferInstance
  obtain ⟨c, hc⟩ := haar_gen (eT v) μ (Measure.haar : Measure (SimpleTraceFormula.ArchimedeanGL₄ k N × SimpleTraceFormula.FiniteAdelicGLAwayFrom₂ N (T v)))
    (Measure.pi fun w : T v => μW N w.1)
  let φ : SimpleTraceFormula.ArchimedeanGL₄ k N × SimpleTraceFormula.FiniteAdelicGLAwayFrom₂ N (T v) → ℂ := fun h => Ψ ((eT v).symm (h, 1))
  have e1 : ∀ z, Ψ ((eT v).symm z) = φ z.1 := fun z =>
    hΨ _ _ (fun w hw => by rw [cpt_eT_out v _ w hw, cpt_eT_out v _ w hw]) (fun w => by rw [infiniteComponent_splittingEquiv_symm, infiniteComponent_splittingEquiv_symm])
  have e2 : ∀ z, f ((eT v).symm z) = f ((eT v).symm (1, z.2)) := fun z =>
    hf _ _ (by rw [cpt_eT_in v _ _ (mem_placesAbove_self v), cpt_eT_in v _ _ (mem_placesAbove_self v)])
      (by rw [cpt_eT_in v _ _ (conjOf_mem_placesAbove v), cpt_eT_in v _ _ (conjOf_mem_placesAbove v)])
  have e3 : ∀ z : (SimpleTraceFormula.ArchimedeanGL₄ k N × SimpleTraceFormula.FiniteAdelicGLAwayFrom₂ N (T v)) × ∀ w : T v, AutomorphicComparison.GLv (Fin N) w.1, integralAtPlacesIndicator (T v) ((eT v).symm z) =
      ∏ w : T v, (if z.2 w ∈ (RamanujanSelberg.KO w.1 N : Set (GL (Fin N) (w.1.adicCompletion k))) then (1 : ℂ) else 0) := fun z => by
    unfold integralAtPlacesIndicator
    by_cases h : ∀ w : T v, z.2 w ∈ (RamanujanSelberg.KO w.1 N : Set (GL (Fin N) (w.1.adicCompletion k)))
    · rw [if_pos (fun w hw => by rw [cpt_eT_in v z w hw]; exact h ⟨w, hw⟩),
        Finset.prod_eq_one (fun w _ => if_pos (h w))]
    · push Not at h
      obtain ⟨w, hw⟩ := h
      rw [if_neg (fun H => hw (by have := H w.1 w.2; rwa [cpt_eT_in v z w.1 w.2] at this)),
        Finset.prod_eq_zero (Finset.mem_univ w) (if_neg hw)]
  have i1 : ∫ z, Ψ ((eT v).symm z) * f ((eT v).symm z)
      ∂((Measure.haar : Measure (SimpleTraceFormula.ArchimedeanGL₄ k N × SimpleTraceFormula.FiniteAdelicGLAwayFrom₂ N (T v))).prod (Measure.pi fun w : T v => μW N w.1)) =
      (∫ h, φ h ∂(Measure.haar : Measure (SimpleTraceFormula.ArchimedeanGL₄ k N × SimpleTraceFormula.FiniteAdelicGLAwayFrom₂ N (T v)))) *
        ∫ b, f ((eT v).symm (1, b)) ∂(Measure.pi fun w : T v => μW N w.1) := by
    rw [← integral_prod_mul]
    exact integral_congr_ae (.of_forall fun z => by dsimp only; rw [e1, e2])
  have i2 : ∫ z, Ψ ((eT v).symm z) * integralAtPlacesIndicator (T v) ((eT v).symm z)
      ∂((Measure.haar : Measure (SimpleTraceFormula.ArchimedeanGL₄ k N × SimpleTraceFormula.FiniteAdelicGLAwayFrom₂ N (T v))).prod (Measure.pi fun w : T v => μW N w.1)) =
      (∫ h, φ h ∂(Measure.haar : Measure (SimpleTraceFormula.ArchimedeanGL₄ k N × SimpleTraceFormula.FiniteAdelicGLAwayFrom₂ N (T v)))) := by
    have i3 : ∫ b, ∏ w : T v, (if b w ∈ (RamanujanSelberg.KO w.1 N : Set (GL (Fin N) (w.1.adicCompletion k))) then (1 : ℂ) else 0)
        ∂(Measure.pi fun w : T v => μW N w.1) = 1 := by
      exact (integral_fintype_prod_eq_prod (f := fun w : T v => fun t : GL (Fin N) (w.1.adicCompletion k) =>
        if t ∈ (RamanujanSelberg.KO w.1 N : Set (GL (Fin N) (w.1.adicCompletion k))) then (1 : ℂ) else 0)
        (μ := fun w : T v => μW N w.1)).trans (Finset.prod_eq_one fun w _ => integral_indicator_integralGL w.1)
    rw [← mul_one (∫ h, φ h ∂(Measure.haar : Measure (SimpleTraceFormula.ArchimedeanGL₄ k N × SimpleTraceFormula.FiniteAdelicGLAwayFrom₂ N (T v)))), ← i3, ← integral_prod_mul]
    exact integral_congr_ae (.of_forall fun z => by dsimp only; rw [e1, e3])
  rw [hc, hc, i1, i2, a_lam v f hf]
  ring

end ArtinGaloisProofs.GlobalFubiniFactorization
