import Gln.ArtinConjecture.GaloisFields.TraceFormula.OrbitalFactorization.InertLocalCoordinates
set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false
open NumberField MeasureTheory Topology IsDedekindDomain
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.InertOrbitCoordinates
open ArtinGalois.AutomorphicAnalyticInputs ArtinGalois.AdelicMeasuresSpectralDensities ArtinGalois.AsaiFamilyMasses ArtinGalois.SliceCentralCharacter ArtinGalois.EllipticWhittakerLocal DworkFamily.St ArtinGalois.AW ArtinGalois.PW ArtinGalois.AW.Places ArtinGalois.AutomorphicHeckeAnalysis.GlobalOrbitalAtOnePlace

variable {k : Fld} [NumberField k] [IsCMField k]
variable (g : GlobalChoices k) (v : (places k).V) (h : ¬ (places k).split v) (N r : ℕ)

theorem open_Phi : IsOpenMap (Phi g v h N r) := by
  haveI : SigmaCompactSpace (Lc g v h N r × X0 g v h N r) := sigmaCompactSpace_of_locallyCompact_secondCountable
  exact AddMonoidHom.isOpenMap_of_sigmaCompact _ (surj_Phi g v h N r) (cont_Phi g v h N r)

def InertSplittingEquiv : (Lc g v h N r × X0 g v h N r) ≃ₜ+ KernelCoordinateDomain g N r :=
  { AddEquiv.ofBijective (Phi g v h N r) ⟨inj_Phi g v h N r, surj_Phi g v h N r⟩ with
    continuous_toFun := cont_Phi g v h N r
    continuous_invFun := ((AddEquiv.ofBijective (Phi g v h N r) ⟨inj_Phi g v h N r, surj_Phi g v h N r⟩).toEquiv.toHomeomorphOfContinuousOpen
      (cont_Phi g v h N r) (open_Phi g v h N r)).symm.continuous }

theorem inertSplittingEquiv_apply (q : Lc g v h N r × X0 g v h N r) : InertSplittingEquiv g v h N r q = Phi g v h N r q := rfl

theorem apply_Phi_eq_apply_snd_of_blind (Gf : KernelCoordinateDomain g N r → ℂ) (hB : IsIndependentOfPlace g v Gf) (q : Lc g v h N r × X0 g v h N r) :
    Gf (Phi g v h N r q) = Gf (q.2 : KernelCoordinateDomain g N r) := by
  have hT : ArtinGalois.AutomorphicHeckeAnalysis.SliceRegularity.PlacesAbove₄ g v = {(g.Qi v h).w} := by
    unfold ArtinGalois.AutomorphicHeckeAnalysis.SliceRegularity.PlacesAbove₄; rw [dif_neg h]
  have ag : ∀ (t : (g.Qi v h).x.K) (y : RamanujanSelberg.Ad k), AgreeAwayFromPlace g v (sgH (g.Qi v h).w t + y) y := by
    intro t y
    refine ⟨?_, fun u hu => ?_⟩
    · show (sgH (g.Qi v h).w t).1 + y.1 = y.1
      rw [singleAdeleHom_fst, zero_add]
    · rw [hT, Finset.mem_singleton] at hu
      show (sgH (g.Qi v h).w t).2 u + y.2 u = y.2 u
      rw [singleAdeleHom_snd_of_ne hu, zero_add]
  apply hB
  · intro p; exact ag _ _
  · intro p; exact ag _ _

def inertCoordinateMeasure : Measure (Lc g v h N r) :=
  (Measure.pi fun _ => (g.Qi v h).Dy.dx).prod (Measure.pi fun _ => (g.Qi v h).Dx.dx)

theorem isAddHaarMeasure_inertCoordinateMeasure : (inertCoordinateMeasure g v h N r).IsAddHaarMeasure := by
  haveI : SigmaCompactSpace (g.Qi v h).x.K := sigmaCompactSpace_of_locallyCompact_secondCountable
  haveI : SigmaCompactSpace (g.Qi v h).y.K := sigmaCompactSpace_of_locallyCompact_secondCountable
  haveI : SigmaCompactSpace (RamanujanSelberg.Ad k) := sigmaCompactSpace_of_locallyCompact_secondCountable
  haveI : SigmaCompactSpace (AntiInvariantAdeles g.c) := sigmaCompactSpace_of_locallyCompact_secondCountable
  haveI := g.hμm.1
  haveI := g.hμ.1
  haveI := (g.Qi v h).Dy.haar
  haveI := (g.Qi v h).Dx.haar
  haveI : (Measure.pi fun _ : QL.InertMiddleCoordinates N r => (g.Qi v h).Dy.dx).IsAddHaarMeasure := inferInstance
  haveI : (Measure.pi fun _ : QL.OffBlockIndex N r => (g.Qi v h).Dx.dx).IsAddHaarMeasure := inferInstance
  unfold inertCoordinateMeasure; infer_instance

theorem isAddHaarMeasure_unipotentDomainMeasure : (μY g N r).IsAddHaarMeasure := by
  haveI : SigmaCompactSpace (RamanujanSelberg.Ad k) := sigmaCompactSpace_of_locallyCompact_secondCountable
  haveI : SigmaCompactSpace (AntiInvariantAdeles g.c) := sigmaCompactSpace_of_locallyCompact_secondCountable
  haveI := g.hμm.1
  haveI := g.hμ.1
  unfold μY; infer_instance

theorem main : ∃ R : (KernelCoordinateDomain g N r → ℂ) → ℂ, ∀ (F : (QL.InertMiddleCoordinates N r → (g.Qi v h).x.K) × (QL.OffBlockIndex N r → (g.Qi v h).x.K) → ℂ)
    (Gf : KernelCoordinateDomain g N r → ℂ), IsIndependentOfPlace g v Gf →
    ∫ b, F (prI g v h b) * Gf b ∂μY g N r =
      (∫ z, F (fun p => (g.Qi v h).δv * (g.Qi v h).e.f (z.1 p), z.2)
        ∂(Measure.pi fun _ => (g.Qi v h).Dy.dx).prod (Measure.pi fun _ => (g.Qi v h).Dx.dx)) * R Gf := by
  haveI : SigmaCompactSpace (g.Qi v h).x.K := sigmaCompactSpace_of_locallyCompact_secondCountable
  haveI : SigmaCompactSpace (g.Qi v h).y.K := sigmaCompactSpace_of_locallyCompact_secondCountable
  haveI : SigmaCompactSpace (RamanujanSelberg.Ad k) := sigmaCompactSpace_of_locallyCompact_secondCountable
  haveI : SigmaCompactSpace (AntiInvariantAdeles g.c) := sigmaCompactSpace_of_locallyCompact_secondCountable
  haveI := g.hμm.1
  haveI := g.hμ.1
  haveI := (g.Qi v h).Dy.haar
  haveI := (g.Qi v h).Dx.haar
  haveI : (Measure.pi fun _ : QL.InertMiddleCoordinates N r => (g.Qi v h).Dy.dx).IsAddHaarMeasure := inferInstance
  haveI : (Measure.pi fun _ : QL.OffBlockIndex N r => (g.Qi v h).Dx.dx).IsAddHaarMeasure := inferInstance
  haveI : SigmaCompactSpace (X0 g v h N r) := sigmaCompactSpace_of_locallyCompact_secondCountable
  haveI : BorelSpace (KernelCoordinateDomain g N r) := inferInstance
  haveI : BorelSpace (Lc g v h N r) := inferInstance
  haveI : BorelSpace (X0 g v h N r) := Subtype.borelSpace _
  haveI : BorelSpace (Lc g v h N r × X0 g v h N r) := Prod.borelSpace
  haveI : (Measure.addHaar : Measure (X0 g v h N r)).IsAddHaarMeasure := inferInstance
  haveI : SigmaCompactSpace (Lc g v h N r) := sigmaCompactSpace_of_locallyCompact_secondCountable
  haveI := isAddHaarMeasure_inertCoordinateMeasure g v h N r
  haveI : SigmaFinite (inertCoordinateMeasure g v h N r) := by unfold inertCoordinateMeasure; infer_instance
  haveI : SigmaFinite (Measure.addHaar : Measure (X0 g v h N r)) := inferInstance
  haveI : MeasurableAdd (Lc g v h N r) := inferInstance
  haveI : MeasurableAdd (X0 g v h N r) := inferInstance
  haveI : ((inertCoordinateMeasure g v h N r).prod (Measure.addHaar : Measure (X0 g v h N r))).IsAddHaarMeasure :=
    Measure.prod.instIsAddHaarMeasure (inertCoordinateMeasure g v h N r) (Measure.addHaar : Measure (X0 g v h N r))
  haveI := isAddHaarMeasure_inertCoordinateMeasure g v h N r
  haveI := isAddHaarMeasure_unipotentDomainMeasure g N r
  haveI hm : (((inertCoordinateMeasure g v h N r).prod (Measure.addHaar : Measure (X0 g v h N r))).map
      (InertSplittingEquiv g v h N r).toHomeomorph.toMeasurableEquiv).IsAddHaarMeasure :=
    (InertSplittingEquiv g v h N r).isAddHaarMeasure_map _
  have hC := Measure.isAddLeftInvariant_eq_smul (μY g N r) (((inertCoordinateMeasure g v h N r).prod (Measure.addHaar : Measure (X0 g v h N r))).map
      (InertSplittingEquiv g v h N r).toHomeomorph.toMeasurableEquiv)
  refine ⟨fun Gf => (((μY g N r).addHaarScalarFactor (((inertCoordinateMeasure g v h N r).prod (Measure.addHaar : Measure (X0 g v h N r))).map
      (InertSplittingEquiv g v h N r).toHomeomorph.toMeasurableEquiv) : NNReal) : ℂ) *
      ∫ x0, Gf (x0 : KernelCoordinateDomain g N r) ∂(Measure.addHaar : Measure (X0 g v h N r)), fun F Gf hB => ?_⟩
  conv_lhs => rw [hC]
  rw [integral_smul_nnreal_measure, integral_map_equiv]
  have hq : ∀ q : Lc g v h N r × X0 g v h N r,
      F (prI g v h ((InertSplittingEquiv g v h N r).toHomeomorph.toMeasurableEquiv q)) * Gf ((InertSplittingEquiv g v h N r).toHomeomorph.toMeasurableEquiv q) =
      F (fun p => (g.Qi v h).δv * (g.Qi v h).e.f (q.1.1 p), q.1.2) * Gf (q.2 : KernelCoordinateDomain g N r) := by
    intro q
    show F (prI g v h (Phi g v h N r q)) * Gf (Phi g v h N r q) = _
    rw [inertProjection_eq_localProjection, pw_apply_Phi, apply_Phi_eq_apply_snd_of_blind g v h N r Gf hB q]
  simp_rw [hq]
  rw [integral_prod_mul (fun z : Lc g v h N r => F (fun p => (g.Qi v h).δv * (g.Qi v h).e.f (z.1 p), z.2))
    (fun x0 : X0 g v h N r => Gf (x0 : KernelCoordinateDomain g N r))]
  rw [Algebra.smul_def]
  have e : (algebraMap NNReal ℂ) ((μY g N r).addHaarScalarFactor (((inertCoordinateMeasure g v h N r).prod (Measure.addHaar : Measure (X0 g v h N r))).map
      (InertSplittingEquiv g v h N r).toHomeomorph.toMeasurableEquiv)) = (((μY g N r).addHaarScalarFactor (((inertCoordinateMeasure g v h N r).prod (Measure.addHaar : Measure (X0 g v h N r))).map
      (InertSplittingEquiv g v h N r).toHomeomorph.toMeasurableEquiv) : NNReal) : ℂ) := rfl
  rw [e]
  unfold inertCoordinateMeasure
  ring

end ArtinGaloisProofs.InertOrbitCoordinates
