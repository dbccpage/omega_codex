import Gln.ArtinConjecture.GaloisFields.Statements.CohomologyModel.EigenclassPairing
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.HarmonicCochains.ClassMap
import Gln.ArtinConjecture.GaloisFields.HeckeAlgebras.Spherical.HarmonicCochainEigenvectors
set_option autoImplicit false
open CategoryTheory
open scoped NumberField Matrix Topology Classical Kronecker Matrix.Norms.Operator
open NumberField MeasureTheory Filter
open LocalHarmonicAnalysis SimpleTraceFormula UnitaryBaseChange
noncomputable section
open scoped ArtinGalois.ArchimedeanStandardDatum
attribute [local instance] ArtinGalois.ArchimedeanStandardDatum.loI
set_option maxHeartbeats 800000 in
theorem ArtinGalois.HarmonicCochainModel.classMapClausesForAll_holds : ArtinGalois.HarmonicCochainModel.ClassMapClausesForAll := by
  unfold ArtinGalois.HarmonicCochainModel.ClassMapClausesForAll
  intro hIn B D Uw S A M i cl hr hcl hhr
  have hY : ArtinGalois.HarmonicCochainModel.HarmonicCochainIsEigenvectorAnyLevel := ArtinGalois.HarmonicCochainModel.harmonicCochain_eigenvectors_holds
  obtain ⟨⟨⟨-, -, -, -, -, hCohN, -⟩, -, hCusp, -⟩, -⟩ := hIn
  obtain ⟨hEP, hFl, hCalc, hFlow, hSmoo, hCut, hDec, hDual, hHR, hHo⟩ := id AutomorphicCohomology.deRhamInputs_holds
  obtain ⟨oL, cL, kL, -⟩ := hCohN AutomorphicCohomology.cohIso_holds AutomorphicCohomology.zSplit_holds AutomorphicCohomology.twChar_holds D.K M.n M.l M.u M.L M.S0 M.hLev
  obtain ⟨C, F, hCu⟩ := hCusp AutomorphicCohomology.graysonHeightProperties_holds TwistedTraceFormula.C.deg1 TwistedTraceFormula.C.deg2 D.K M.n M.u.d M.u.lie
  obtain ⟨h, hH, -, -, -, -, hIso, hHk, -⟩ := hHR hEP hCalc hSmoo _ _ _ _ _ _ (ArtinGalois.ArchimedeanStandardDatum.SymmetricSpaceGL₂ D.K M.n) M.u.w M.u.groupStructure₃
    M.u.d.g M.u.M M.u.i M.u.symmetricSpaceStructure M.u.harm
  have hEq : hr = h := LinearMap.ext fun y => funext fun x => funext fun p =>
    congrFun (LocallySymmetricDeRham.ArchimedeanCentralAction.reprUniq (hhr.rep y p) (hH.rep y p)) x
  subst hEq
  have hX : ∀ y ∈ ArtinGalois.HarmonicCochainModel.X3 M i, LocallySymmetricDeRham.IsIsotypicVector (AutomorphicCohomology.pulledBackGeneralLinearLevel M.L) M.u.M y ∧ AutomorphicCohomology.HasFormDegree i (hr y) := fun y hy => by
    simp only [ArtinGalois.HarmonicCochainModel.X3, Submodule.mem_inf, Submodule.mem_iInf, LinearMap.mem_ker, Submodule.mem_comap,
      Submodule.mem_pi] at hy
    refine ⟨fun k => ?_, fun x p hp => ?_⟩
    · have e := hy.2 k
      simp only [LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.id_apply, sub_eq_zero] at e
      exact e
    · have e2 : M.u.i y p = 0 := hy.1.2 p hp
      have r : LocallySymmetricDeRham.Repr M.u.d.g (M.u.i y p) fun _ => 0 := ⟨0, by rw [e2, map_zero], fun _ => rfl⟩
      exact congrFun (LocallySymmetricDeRham.ArchimedeanCentralAction.reprUniq (hH.rep y p) r) x
  have hF : ∀ y ∈ ArtinGalois.HarmonicCochainModel.X3 M i, AutomorphicCohomology.Form M.u.w M.u.Γ (AutomorphicCohomology.pulledBackGeneralLinearLevel M.L) (hr y) := fun y hy => (hIso _ y).1 (hX y hy).1
  have hd : ∀ y, AutomorphicCohomology.dExt M.u.w (hr y) = 0 := fun y => (hH.cl y).1
  have h0 : cl (hr 0) = 0 := (hcl.ker (hr 0) (hF 0 (zero_mem _)) (hX 0 (zero_mem _)).2 (hd 0)).2
    ⟨hr 0, hF 0 (zero_mem _), by rw [hd 0, map_zero]⟩
  refine ⟨fun y hy y' hy' s => ?_, fun y hy y' hy' e => ?_, fun y hy => ?_⟩
  · rw [map_add, map_smul]
    exact hcl.lin _ _ s (hF y hy) (hX y hy).2 (hd y) (hF y' hy') (hX y' hy').2 (hd y')
  · have hm : (-1 : ℂ) • y' + y ∈ ArtinGalois.HarmonicCochainModel.X3 M i := add_mem (Submodule.smul_mem _ _ hy') hy
    have e1 : cl (hr ((-1 : ℂ) • y' + y)) = 0 := by
      rw [map_add, map_smul, hcl.lin _ _ (-1) (hF y' hy') (hX y' hy').2 (hd y') (hF y hy) (hX y hy).2 (hd y)]
      have e' : cl (hr y) = cl (hr y') := e
      rw [e', map_neg, map_one, neg_one_smul, neg_add_cancel]
    have hex := (hcl.ker _ (hF _ hm) (hX _ hm).2 (hd _)).1 e1
    have := (AutomorphicCohomology.harmonicCuspFormsInject_holds AutomorphicCohomology.deRhamInputs_holds _ _ _ _ _ _ (ArtinGalois.ArchimedeanStandardDatum.SymmetricSpaceGL₂ D.K M.n) M.u.w M.u.groupStructure₃ M.u.d.g M.u.M M.u.i M.u.symmetricSpaceStructure
      M.u.harm hr hH (AutomorphicCohomology.pulledBackGeneralLinearLevel M.L) (AutomorphicCohomology.KfN D.K M.n) M.n C hCu.dec oL kL _ (hX _ hm).1).1 hex
    rw [neg_one_smul, neg_add_eq_zero] at this
    exact this.symm
  · show cl (hr y) ∈ ArtinGalois.HarmonicCochainModel.generalisedEigenspaceOfSystem M.x
    simp only [ArtinGalois.HarmonicCochainModel.generalisedEigenspaceOfSystem, Submodule.mem_iInf]
    intro p
    apply Submodule.mem_iSup_of_mem 1
    rw [Submodule.mem_torsionBy_iff, pow_one, ← hcl.hk _ _ (hF y hy) (hX y hy).2 (hd y), ← hHk,
      hY D Uw S A M i y hy]
    have hx : ArtinGalois.HarmonicCochainModel.thA D M.S0 (M.n + 1) A (M.x p) = 0 := by
      simp [ArtinGalois.HarmonicCochainModel.CohomologyModelData.x, ArtinGalois.HarmonicCochainModel.thA]
    rw [hx, zero_smul]
    exact h0
