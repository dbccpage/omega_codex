import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.LatticeDatum.FiniteComponents
import Gln.ArtinConjecture.GaloisFields.Statements.TotallyComplexFields.CuspidalCohomology
set_option autoImplicit false
open scoped NumberField Matrix Topology Classical Kronecker Matrix.Norms.Operator
open NumberField MeasureTheory
open SimpleTraceFormula LocalHarmonicAnalysis UnitaryBaseChange
open ArtinGalois.ArchimedeanStandardDatum
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace ArtinGaloisProofs.TotallyComplexLatticeDatum
attribute [local instance] loI
theorem nonempty_CP_of_isTotallyComplex (E : CharactersWithLocalConditions.Fld) [NumberField E] [IsTotallyComplex E] : Nonempty (AutomorphicRepresentationsGL.CP E) := by
  obtain ⟨w⟩ : Nonempty (InfinitePlace E) := inferInstance
  exact ⟨⟨w, IsTotallyComplex.isComplex w⟩⟩
theorem pi_I_zero (E : CharactersWithLocalConditions.Fld) [NumberField E] [IsTotallyComplex E] (n : ℕ) {δ : (A0 E n).I → Type}
    [∀ i, Fintype (δ i)] [∀ i, DecidableEq (δ i)] (c : ∀ i, (complexGLSymmetricSpace (n + 1)).CoefficientSystem (δ i)) (hc : ∀ i, (c i).I = 0)
    [LG (GiN E n)] : (Sym.CoefficientSystem.pi (fun _ => complexGLSymmetricSpace (n + 1)) (-1) (Or.inr rfl) (generalLinearSymmetricSpace_sign (n + 1) _) c).I = 0 := by
  obtain ⟨i₀⟩ := nonempty_CP_of_isTotallyComplex E
  ext p q
  rw [Sym.CoefficientSystem.pi_I, SP.piKronecker_apply₂]
  let i₁ : (A0 E n).I := i₀
  exact Finset.prod_eq_zero (Finset.mem_univ i₁) (by show (c i₁).I (p i₁) (q i₁) = 0; rw [hc]; rfl)
end ArtinGaloisProofs.TotallyComplexLatticeDatum
namespace ArtinGalois.ArchimedeanStandardDatum
attribute [local instance] loI
theorem gNEx_holds : GeneralLinearDatumExists₂ := by
  intro E _ _ n
  obtain ⟨d⟩ := ArtinGaloisProofs.TotallyComplexLatticeDatum.nonempty_latticeDatum₂ E n
  have := d.lgH
  have := d.lgF
  have := d.hf
  have := d.hG
  have lg : HasCompactOpenSubgroupBasis (AutomorphicCohomology.GfN E n) := ArtinGaloisProofs.TotallyComplexLatticeDatum.lGrp_HF
  refine ⟨d.lgH, d.lgF, fun l hu => ?_⟩
  let c : ∀ i : (A0 E n).I, (complexGLSymmetricSpace (n + 1)).CoefficientSystem (fN l i) := fun i =>
    AutomorphicCohomology.ComplexCoefficientSystem.cfC (l.hw i) (l.hw' i) (fun k hk => (hu i k hk).1) (fun k hk => (hu i k hk).2) (-l.ex)
  have st : d.g.SmoothedCuspFormsBounded₃ (SymmetricSpaceGL₂ E n) := ArtinGaloisProofs.TotallyComplexLatticeDatum.smooth_of_contDiff d _ (AutomorphicCohomology.SymmetricSpaceCoefficients.r_P _ _)
  obtain ⟨M, i, hH⟩ := AutomorphicCohomology.SymmetricSpaceCoefficients.exists_harm lg
    (Sym.CoefficientSystem.pi (fun _ => complexGLSymmetricSpace (n + 1)) (-1) (Or.inr rfl) (generalLinearSymmetricSpace_sign (n + 1) _) c) d.g st
  have hM := AutomorphicCohomology.SymmetricSpaceCoefficients.isHarm_of 1 hH (ArtinGaloisProofs.TotallyComplexLatticeDatum.pi_I_zero E n c fun i => rfl)
  have br := ArtinGaloisProofs.TotallyComplexLatticeDatum.latticeDatum_smooth_of_isHarmonic d hM
  exact ⟨{ d := d, c := c, cW := fun i g => rfl, uni := hu,
           lie := @LocallySymmetricDeRham.DiscreteBruhatBound.lieM (n + 1) (A0 E n).I (A0 E n).fin (loI E n) _ _,
           groupStructure₃ := lg, symmetricSpaceStructure := st, M := M, i := i, harm := hH, spectralCorrespondence₂ := br }⟩
end ArtinGalois.ArchimedeanStandardDatum
