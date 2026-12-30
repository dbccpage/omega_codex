import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.HarmonicCochains.DeRhamClass
import Gln.ArtinConjecture.GaloisFields.Statements.CohomologyModel.SphericalEigenvectorAnyLevel
import Gln.Functoriality.SmallRank.AutomorphicForms.CohomologyGL2.ThreeTermRecurrence
import Gln.Reciprocity.RegularWeight.AutomorphicForms.DeRhamCohomology.Defs
import Gln.Reciprocity.RegularWeight.AutomorphicForms.GeneralLinearCohomology.GraysonHeights
import Gln.Functoriality.SmallRank.Lattices.AdelicLatticeDegree.DegreeFunction
import Gln.Reciprocity.RegularWeight.AutomorphicForms.Eigensystems.FixedVectors
set_option autoImplicit false
open CategoryTheory
open scoped NumberField Matrix Topology Classical Kronecker Matrix.Norms.Operator
open NumberField MeasureTheory Filter
open LocalHarmonicAnalysis SimpleTraceFormula UnitaryBaseChange
noncomputable section
open scoped ArtinGalois.ArchimedeanStandardDatum
namespace ArtinGaloisProofs.c2a
attribute [local instance] ArtinGalois.ArchimedeanStandardDatum.loI
set_option maxHeartbeats 800000 in
theorem main : ArtinGalois.HarmonicCochainModel.HarmonicCochainIsEigenvectorAnyLevel → ArtinGalois.HarmonicCochainModel.C2a := by
  intro hY hIn B D Uw S A M i
  obtain ⟨⟨⟨-, -, -, -, -, hCohN, -⟩, -, hCusp, -⟩, -⟩ := hIn
  obtain ⟨hEP, hFl, hCalc, hFlow, hSmoo, hCut, hDec, hDual, hHR, hHo⟩ := id AutomorphicCohomology.deRhamInputs_holds
  obtain ⟨oL, cL, kL, -⟩ := hCohN AutomorphicCohomology.cohIso_holds AutomorphicCohomology.zSplit_holds AutomorphicCohomology.twChar_holds D.K M.n M.l M.u M.L M.S0 M.hLev
  obtain ⟨C, F, hCu⟩ := hCusp AutomorphicCohomology.graysonHeightProperties_holds TwistedTraceFormula.C.deg1 TwistedTraceFormula.C.deg2 D.K M.n M.u.d M.u.lie
  obtain ⟨h, hH, -, -, -, -, hIso, hHk, -⟩ := hHR hEP hCalc hSmoo _ _ _ _ _ _ (ArtinGalois.ArchimedeanStandardDatum.SymmetricSpaceGL₂ D.K M.n) M.u.w M.u.groupStructure₃
    M.u.d.g M.u.M M.u.i M.u.symmetricSpaceStructure M.u.harm
  obtain ⟨cl, hcl, hnat⟩ := deRham_class_map_hecke_natural M.u.w M.u.groupStructure₃ M.u.lie.star M.a' (AutomorphicCohomology.DiscreteLatticeParabolic.lattice_discrete₂ M.u.d.g) oL cL i
  have hX : ∀ y ∈ ArtinGalois.HarmonicCochainModel.X3 M i, LocallySymmetricDeRham.IsIsotypicVector (AutomorphicCohomology.pulledBackGeneralLinearLevel M.L) M.u.M y ∧ AutomorphicCohomology.HasFormDegree i (h y) := fun y hy => by
    simp only [ArtinGalois.HarmonicCochainModel.X3, Submodule.mem_inf, Submodule.mem_iInf, LinearMap.mem_ker, Submodule.mem_comap,
      Submodule.mem_pi] at hy
    refine ⟨fun k => ?_, fun x p hp => ?_⟩
    · have e := hy.2 k
      simp only [LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.id_apply, sub_eq_zero] at e
      exact e
    · have e2 : M.u.i y p = 0 := hy.1.2 p hp
      have r : LocallySymmetricDeRham.Repr M.u.d.g (M.u.i y p) fun _ => 0 := ⟨0, by rw [e2, map_zero], fun _ => rfl⟩
      exact congrFun (LocallySymmetricDeRham.ArchimedeanCentralAction.reprUniq (hH.rep y p) r) x
  have hF : ∀ y ∈ ArtinGalois.HarmonicCochainModel.X3 M i, AutomorphicCohomology.Form M.u.w M.u.Γ (AutomorphicCohomology.pulledBackGeneralLinearLevel M.L) (h y) := fun y hy => (hIso _ y).1 (hX y hy).1
  have hd : ∀ y, AutomorphicCohomology.dExt M.u.w (h y) = 0 := fun y => (hH.cl y).1
  have h0 : cl (h 0) = 0 := (hcl.ker (h 0) (hF 0 (zero_mem _)) (hX 0 (zero_mem _)).2 (hd 0)).2
    ⟨h 0, hF 0 (zero_mem _), by rw [hd 0, map_zero]⟩
  refine ⟨cl, h, hcl, hH, fun y hy y' hy' s => ?_, fun y hy y' hy' e => ?_, fun y hy => ?_,
    fun w hw tw ψ' hψ y hy => ?_⟩
  · rw [map_add, map_smul]
    exact hcl.lin _ _ s (hF y hy) (hX y hy).2 (hd y) (hF y' hy') (hX y' hy').2 (hd y')
  · have hm : (-1 : ℂ) • y' + y ∈ ArtinGalois.HarmonicCochainModel.X3 M i := add_mem (Submodule.smul_mem _ _ hy') hy
    have e1 : cl (h ((-1 : ℂ) • y' + y)) = 0 := by
      rw [map_add, map_smul, hcl.lin _ _ (-1) (hF y' hy') (hX y' hy').2 (hd y') (hF y hy) (hX y hy).2 (hd y)]
      have e' : cl (h y) = cl (h y') := e
      rw [e', map_neg, map_one, neg_one_smul, neg_add_cancel]
    have hex := (hcl.ker _ (hF _ hm) (hX _ hm).2 (hd _)).1 e1
    have := (AutomorphicCohomology.harmonicCuspFormsInject_holds AutomorphicCohomology.deRhamInputs_holds _ _ _ _ _ _ (ArtinGalois.ArchimedeanStandardDatum.SymmetricSpaceGL₂ D.K M.n) M.u.w M.u.groupStructure₃ M.u.d.g M.u.M M.u.i M.u.symmetricSpaceStructure
      M.u.harm h hH (AutomorphicCohomology.pulledBackGeneralLinearLevel M.L) (AutomorphicCohomology.KfN D.K M.n) M.n C hCu.dec oL kL _ (hX _ hm).1).1 hex
    rw [neg_one_smul, neg_add_eq_zero] at this
    exact this.symm
  · show cl (h y) ∈ ArtinGalois.HarmonicCochainModel.generalisedEigenspaceOfSystem M.x
    simp only [ArtinGalois.HarmonicCochainModel.generalisedEigenspaceOfSystem, Submodule.mem_iInf]
    intro p
    apply Submodule.mem_iSup_of_mem 1
    rw [Submodule.mem_torsionBy_iff, pow_one, ← hcl.hk _ _ (hF y hy) (hX y hy).2 (hd y), ← hHk,
      hY D Uw S A M i y hy]
    have hx : ArtinGalois.HarmonicCochainModel.thA D M.S0 (M.n + 1) A (M.x p) = 0 := by
      simp [ArtinGalois.HarmonicCochainModel.CohomologyModelData.x, ArtinGalois.HarmonicCochainModel.thA]
    rw [hx, zero_smul]
    exact h0
  · rw [hHk]
    exact hnat (ArtinGalois.HarmonicCochainModel.hkG M w tw) ψ' hψ (h y) (hF y hy) (hX y hy).2 (hd y)
end ArtinGaloisProofs.c2a
theorem ArtinGalois.HarmonicCochainModel.classMapOfSphericalEigenAnyLevel_holds : ArtinGalois.HarmonicCochainModel.ClassMapOfSphericalEigenAnyLevel := by
  unfold ArtinGalois.HarmonicCochainModel.ClassMapOfSphericalEigenAnyLevel
  exact ArtinGaloisProofs.c2a.main
