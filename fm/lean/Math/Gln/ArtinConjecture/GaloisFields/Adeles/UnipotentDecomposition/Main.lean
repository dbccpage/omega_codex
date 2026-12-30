import Gln.ArtinConjecture.GaloisFields.Adeles.UnipotentDecomposition.FundamentalDomain
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false
open NumberField Matrix MeasureTheory
open scoped Classical Pointwise
noncomputable section
namespace ArtinGaloisProofs.UnipotentMeasureDecomposition
open ArtinGalois.AutomorphicAnalyticInputs ArtinGalois.AdelicMeasuresSpectralDensities ArtinGalois.AsaiFamilyMasses ArtinGalois.SliceCentralCharacter ArtinGalois.EllipticWhittakerLocal DworkFamily.St ArtinGalois.FieldTowers ArtinGalois.AutomorphicHeckeAnalysis.Vn ArtinGalois.AutomorphicHeckeAnalysis.OrbitSumPieces ArtinGalois.KA ArtinGalois.AutomorphicHeckeAnalysis.UnipotentMeasureInputs
open ArtinGaloisProofs.DiagonalConjugationMeasure

variable {k : Fld} [NumberField k] [IsCMField k] {N r : ℕ}
variable (g : GlobalChoices k)

theorem E_fd (hr : 2 * r < N) {D : Set (RamanujanSelberg.Ad k)} (hD : IsAddFundamentalDomain (kA k) D g.μ) :
    IsFundamentalDomain ((RationalGeneralLinear k N).subgroupOf (AdelicUpperUnipotent k N)) (SemidirectMeasurableEquiv hr '' ProductFundamentalDomain₂ g N r D) (nu g hr) where
  nullMeasurableSet := by
    haveI := (g.Z r).hU
    haveI := g.hμ.1
    haveI : SigmaFinite (g.Z r).μU := inferInstance
    haveI : SFinite (g.Z r).μU := instSFiniteOfSigmaFinite
    haveI : SigmaFinite g.μ := inferInstance
    rw [(SemidirectMeasurableEquiv hr).image_eq_preimage_symm]
    refine NullMeasurableSet.preimage ?_ (MeasurePreserving.symm _ (measurePreserving_semidirectMeasurableEquiv g hr)).quasiMeasurePreserving
    have hB : NullMeasurableSet (CoordinateBox N r D) (Measure.pi fun _ => g.μ) := by
      have h1 := hD.nullMeasurableSet.toMeasurable_ae_eq
      have e : CoordinateBox N r D = Set.univ.pi fun _ => D := by ext c; simp [CoordinateBox]
      rw [e]
      exact (MeasurableSet.univ_pi fun _ => measurableSet_toMeasurable g.μ D).nullMeasurableSet.congr
        (Measure.ae_eq_set_pi fun i _ => h1)
    exact ((g.Z r).fdU.nullMeasurableSet.prod (g.Z r).fdU.nullMeasurableSet).prod hB
  ae_covers := E_cov g hr hD
  aedisjoint := by
    intro γ γ' hne
    haveI := nu_left g hr
    show nu g hr (γ • (SemidirectMeasurableEquiv hr '' ProductFundamentalDomain₂ g N r D) ∩ γ' • (SemidirectMeasurableEquiv hr '' ProductFundamentalDomain₂ g N r D)) = 0
    rw [show γ • (SemidirectMeasurableEquiv hr '' ProductFundamentalDomain₂ g N r D) ∩ γ' • (SemidirectMeasurableEquiv hr '' ProductFundamentalDomain₂ g N r D) =
        γ • (SemidirectMeasurableEquiv hr '' ProductFundamentalDomain₂ g N r D ∩ (γ⁻¹ * γ') • (SemidirectMeasurableEquiv hr '' ProductFundamentalDomain₂ g N r D)) by
      rw [Set.smul_set_inter, smul_smul, mul_inv_cancel_left]]
    rw [← Set.preimage_smul_inv]
    have := measure_preimage_mul (nu g hr) ((γ⁻¹ : (RationalGeneralLinear k N).subgroupOf (AdelicUpperUnipotent k N)) : AdelicUpperUnipotent k N)
      (SemidirectMeasurableEquiv hr '' ProductFundamentalDomain₂ g N r D ∩ (γ⁻¹ * γ') • (SemidirectMeasurableEquiv hr '' ProductFundamentalDomain₂ g N r D))
    refine this.trans (E_null g hr hD _ fun h => hne ?_)
    rwa [inv_mul_eq_one] at h

theorem measurePreserving_unipotent_decomposition (hr : 2 * r < N) {D : Set (RamanujanSelberg.Ad k)} (hD : IsAddFundamentalDomain (kA k) D g.μ) :
    ∃ E : Set (AdelicUpperUnipotent k N), IsFundamentalDomain ((RationalGeneralLinear k N).subgroupOf (AdelicUpperUnipotent k N)) E (g.Z N).μU ∧
    MeasurePreserving (fun p : (AdelicUpperUnipotent k r × AdelicUpperUnipotent k r) × YCo k N r => yfull N r p.2 * dg N r (p.1.1 : RamanujanSelberg.G k r) (p.1.2 : RamanujanSelberg.G k r))
      ((((g.Z r).μU.restrict (g.Z r).DU).prod ((g.Z r).μU.restrict (g.Z r).DU)).prod (fundamentalBoxMeasure g N r D))
      (Measure.map (fun u : AdelicUpperUnipotent k N => (u : RamanujanSelberg.G k N)) ((g.Z N).μU.restrict E)) := by
  haveI := (g.Z r).hU
  haveI := (g.Z N).hU
  haveI := g.hμ.1
  haveI : SigmaFinite (g.Z r).μU := inferInstance
  haveI : SFinite (g.Z r).μU := instSFiniteOfSigmaFinite
  haveI : SFinite ((g.Z r).μU.prod (g.Z r).μU) := Measure.prod.instSFinite
  haveI : SFinite ((g.Z r).μU.restrict (g.Z r).DU) := instSFiniteRestrict _
  haveI : SFinite (((g.Z r).μU.restrict (g.Z r).DU).prod ((g.Z r).μU.restrict (g.Z r).DU)) :=
    Measure.prod.instSFinite
  haveI : SigmaFinite g.μ := inferInstance
  haveI : Countable ((RationalGeneralLinear k N).subgroupOf (AdelicUpperUnipotent k N)) := ArtinGaloisProofs.a12_unimod.countable_rational_unitriangular
  haveI : SMulInvariantMeasure ((RationalGeneralLinear k N).subgroupOf (AdelicUpperUnipotent k N)) (AdelicUpperUnipotent k N) (g.Z N).μU :=
    ⟨fun c s _ => measure_preimage_mul (g.Z N).μU (c : AdelicUpperUnipotent k N) s⟩
  haveI : Countable (kA k) := by rw [eq_principalAdeles_toAddSubgroup]; exact iCk
  haveI : VAddInvariantMeasure (kA k) (RamanujanSelberg.Ad k) g.μ := ⟨fun c s _ => measure_preimage_add g.μ (c : RamanujanSelberg.Ad k) s⟩
  set E := SemidirectMeasurableEquiv hr '' ProductFundamentalDomain₂ g N r D with hEdef
  have hfd := E_fd g hr hD
  have hμD : g.μ D = 1 := by
    obtain ⟨D0, hD0, h1⟩ := g.hμ.2
    rw [hD.measure_eq hD0, h1]
  have hpre : SemidirectMeasurableEquiv hr ⁻¹' E = ProductFundamentalDomain₂ g N r D := (SemidirectMeasurableEquiv hr).preimage_image _
  have hνE : nu g hr E = 1 := by
    rw [nu, MeasurableEquiv.map_apply, hpre, lam, ProductFundamentalDomain₂, Measure.prod_prod, Measure.prod_prod, (g.Z r).one,
      show CoordinateBox N r D = Set.univ.pi fun _ => D by ext c; simp [CoordinateBox], Measure.pi_pi]
    simp [hμD]
  have hνeq := nu_eq g hr
  set t := nu g hr (g.Z N).DU with htdef
  have ht : t * (g.Z N).μU E = 1 := by
    rw [← hνE, hνeq, Measure.smul_apply, smul_eq_mul]
  have ht0 : t ≠ 0 := by
    intro h; rw [h, zero_mul] at ht; exact zero_ne_one ht
  have hfdU : IsFundamentalDomain ((RationalGeneralLinear k N).subgroupOf (AdelicUpperUnipotent k N)) E (g.Z N).μU :=
    hfd.mono (by rw [hνeq]; exact Measure.absolutelyContinuous_smul ht0)
  have hE1 : (g.Z N).μU E = 1 := by rw [hfdU.measure_eq (g.Z N).fdU, (g.Z N).one]
  have ht1 : t = 1 := by rw [hE1, mul_one] at ht; exact ht
  have hν : nu g hr = (g.Z N).μU := by rw [hνeq, ht1, one_smul]
  refine ⟨E, hfdU, ?_⟩
  have hsrc : ((((g.Z r).μU.restrict (g.Z r).DU).prod ((g.Z r).μU.restrict (g.Z r).DU)).prod
      (Measure.pi fun _ : UnipotentPosition N r => g.μ.restrict D)) = (lam g N r).restrict (ProductFundamentalDomain₂ g N r D) := by
    rw [lam, ProductFundamentalDomain₂, ← Measure.prod_restrict, ← Measure.prod_restrict,
      show CoordinateBox N r D = Set.univ.pi fun _ => D by ext c; simp [CoordinateBox], Measure.restrict_pi_pi]
  have h1 : MeasurePreserving (Prod.map id (CoordinateReindexEquiv₂ (k := k) N r))
      ((((g.Z r).μU.restrict (g.Z r).DU).prod ((g.Z r).μU.restrict (g.Z r).DU)).prod (fundamentalBoxMeasure g N r D))
      ((lam g N r).restrict (ProductFundamentalDomain₂ g N r D)) := by
    haveI : SFinite (fundamentalBoxMeasure g N r D) := by unfold fundamentalBoxMeasure; infer_instance
    rw [← hsrc]
    exact (MeasurePreserving.id _).prod (measurePreserving_Te (g.μ.restrict D))
  have h2 : MeasurePreserving (SemidirectMeasurableEquiv hr) ((lam g N r).restrict (ProductFundamentalDomain₂ g N r D)) ((g.Z N).μU.restrict E) := by
    have := (measurePreserving_semidirectMeasurableEquiv g hr).restrict_preimage_emb (SemidirectMeasurableEquiv hr).measurableEmbedding E
    rwa [hpre, hν] at this
  have h3 : MeasurePreserving (fun u : AdelicUpperUnipotent k N => (u : RamanujanSelberg.G k N)) ((g.Z N).μU.restrict E)
      (Measure.map (fun u : AdelicUpperUnipotent k N => (u : RamanujanSelberg.G k N)) ((g.Z N).μU.restrict E)) :=
    ⟨continuous_subtype_val.measurable, rfl⟩
  have e : (fun p : (AdelicUpperUnipotent k r × AdelicUpperUnipotent k r) × YCo k N r => yfull N r p.2 * dg N r (p.1.1 : RamanujanSelberg.G k r) (p.1.2 : RamanujanSelberg.G k r)) =
      (fun u : AdelicUpperUnipotent k N => (u : RamanujanSelberg.G k N)) ∘ SemidirectMeasurableEquiv hr ∘ Prod.map id (CoordinateReindexEquiv₂ (k := k) N r) := by
    funext p
    simp only [Function.comp_apply, Prod.map, id]
    show _ = yU N r (CoordinateReindexEquiv₂ N r p.2) * dg N r (p.1.1 : RamanujanSelberg.G k r) p.1.2
    rw [Te_eq_toPositionCoords, yfull_eq]
  rw [e]
  exact h3.comp (h2.comp h1)

end ArtinGaloisProofs.UnipotentMeasureDecomposition

theorem ArtinGalois.AutomorphicHeckeAnalysis.UnipotentMeasureInputs.uDec_holds : ArtinGalois.AutomorphicHeckeAnalysis.UnipotentMeasureInputs.UnipotentMeasureDecomposition₂ := by
  unfold ArtinGalois.AutomorphicHeckeAnalysis.UnipotentMeasureInputs.UnipotentMeasureDecomposition₂
  intro k _ _ g N r _ hr D hD
  exact ArtinGaloisProofs.UnipotentMeasureDecomposition.measurePreserving_unipotent_decomposition g hr hD
