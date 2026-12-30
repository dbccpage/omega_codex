import Gln.AnabelianGeometry.Foundations.Statements.ProductFormula.Invariants
import Gln.AnabelianGeometry.Foundations.Algebra.GroupRingUnits.Main
import Gln.AnabelianGeometry.Foundations.LFunctions.BrauerInduction.Main
import Gln.AnabelianGeometry.Foundations.RepresentationTheory.DeterminantCongruence.Main
import Gln.AnabelianGeometry.Foundations.LFunctions.GroupRingDeterminant.Main
import Gln.AnabelianGeometry.Foundations.Curves.Residues.ArtinSchreierCharacter
import Gln.AnabelianGeometry.Foundations.LFunctions.RankOneTwists.Main
import Gln.AnabelianGeometry.Foundations.LFunctions.ProductFormula.Reduction
import Gln.AnabelianGeometry.Foundations.LFunctions.CharacterSums.Main
import Gln.AnabelianGeometry.Foundations.TraceFormula.CocycleTrace.Part02
import Gln.AnabelianGeometry.Foundations.FieldTheory.Derivations.ArtinSchreier
import Gln.AnabelianGeometry.Foundations.RepresentationTheory.CharacterInduction.Main
import Gln.AnabelianGeometry.Foundations.ClassFieldTheory.FunctionFieldReciprocity.Conditional
import Gln.AnabelianGeometry.Foundations.LFunctions.ProductFormula.Part02
import Gln.AnabelianGeometry.Foundations.FieldTheory.Derivations.Different
import Gln.AnabelianGeometry.Foundations.LFunctions.Duality.Part04
import Gln.AnabelianGeometry.Foundations.Valuations.RamificationBound.Main
import Gln.AnabelianGeometry.Foundations.LFunctions.Dwork.GroupRingTrace
import Gln.AnabelianGeometry.Foundations.AutomorphicForms.CuspFormsGLn.Part14
import Gln.AnabelianGeometry.Foundations.LFunctions.PoissonSummation.DivisorConductor
import Gln.AnabelianGeometry.Foundations.LFunctions.PoissonSummation.Main
import Gln.AnabelianGeometry.Foundations.LFunctions.GaussSums.Main
import Gln.AnabelianGeometry.Foundations.Assembly.FunctionalEquation.Part04
import Gln.AnabelianGeometry.Foundations.LFunctions.GaussSums.InverseProduct
import Gln.AnabelianGeometry.Foundations.LFunctions.ArtinInduction.AdditiveCharacterUniformizers
import Gln.AnabelianGeometry.Foundations.Curves.WeilDifferentials.Main
import Gln.AnabelianGeometry.Foundations.Curves.FunctionFieldPlaces.Main
import Gln.AnabelianGeometry.Foundations.LFunctions.Duality.Part02
import Gln.AnabelianGeometry.Foundations.LFunctions.Duality.Main
import Gln.AnabelianGeometry.Foundations.ClassFieldTheory.WittVectors.Main
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.InvariantCharacters.Main
import Gln.AnabelianGeometry.Foundations.ProfiniteGroups.FreeProL.GeometricGroup
import Gln.AnabelianGeometry.Foundations.LFunctions.Duality.Part01
import Gln.AnabelianGeometry.Foundations.LFunctions.FrobeniusCounts.Part01
import Gln.AnabelianGeometry.Foundations.LFunctions.FrobeniusCounts.Part02
import Gln.AnabelianGeometry.Foundations.LFunctions.FrobeniusCounts.Part03
import Gln.AnabelianGeometry.Foundations.LFunctions.FrobeniusCounts.LinearTerms
import Gln.AnabelianGeometry.Foundations.TraceFormula.FrobeniusTrace.FrobeniusOnTower
import Gln.AnabelianGeometry.Foundations.TraceFormula.CocycleTrace.Conditional
import Gln.AnabelianGeometry.Foundations.TraceFormula.FrobeniusTrace.ConditionalFormula
import Gln.AnabelianGeometry.Foundations.GaloisRepresentations.CompactMatrixGroups.Main
import Gln.AnabelianGeometry.Foundations.RepresentationTheory.NilpotentMonomial.Main
import Gln.AnabelianGeometry.Foundations.FieldTheory.Derivations.Integrality
import Gln.AnabelianGeometry.Foundations.GaloisCohomology.FrobeniusOnCocycles.Roots
import Gln.AnabelianGeometry.Foundations.FieldTheory.Derivations.OneDimensional
import Gln.AnabelianGeometry.Foundations.Valuations.FundamentalIdentity.Main02
import Gln.AnabelianGeometry.Foundations.LFunctions.InducedEulerProduct.Main
import Gln.AnabelianGeometry.Foundations.ClassFieldTheory.ConductorInCovers.Main
noncomputable section
open Classical Polynomial Kronecker
namespace PadicSections.G.FunctionFieldLanglands.ProductFormulaTraceTheory
open HE HR
open PadicSections.G.FunctionFieldLFunctionRoots in
theorem join5n (hnt : E1 → FieldOfCoverExists → Rec → DifferentInCovers → TameCoverNormBound) :
    UniformProductFormulaForAll ∧ Rec ∧ TM ∧ LFunctionRationality ∧ LFunctionDuality ∧ DualityForAllSystems ∧ ArtinSchreierExistence ∧ HMu ∧ HFm ∧ B1 ∧ FieldOfCoverExists := by
  have e1 := fundamentalIdentity_holds; have e2 := inducedEulerProduct_holds; have di := fieldOfCoverExists_holds; have dd := derivations_oneDimensional_holds; have lt := compactMatrixGroup_lemma_holds; have f0 := f0_holds₂
  have mo := nilpotentMonomial_holds; have a0 := artinSchreier_local_form; have wt := wittVector_primePowerCharacterReciprocity_holds; have d3 := duality_three_holds
  have bb := characterInduction_holds
  have hk : FunctionFieldLFunctionRoots₂.HeckeReciprocalRoots := FunctionFieldLFunctionRoots₂.heckeReciprocalRootsReduction_holds FunctionFieldLFunctionRoots₂.heckeFunctionalEquation_holds FunctionFieldLFunctionRoots₂.gaussSumProductFormula_holds
  have bh : FunctionFieldLFunctionRoots.HeckeLFunctionRoots := heckeLFunctionRoots_of_BGG gaussSumInverseCharacterProduct_holds
  have en : FunctionFieldLFunctionRoots.ArtEnv := artEnv_of (weilDifferentialExists_holds base_holds)
  obtain ⟨rw, rt, rs⟩ := brauerInductionImplication_holds bb mo e1 e2
  have df := derivation_different_holds; have has := artinSchreierExistence_holds; have p0 := p0_holds₂
  have rc := reciprocity_of_fieldOfCoverExists di
  obtain ⟨nt, bd⟩ := conductorInCoversImplication_of_nt hnt e1 di rc df
  have cg := invariantCharacters_of_frobeniusOnTower frobeniusOnTower_holds
  have fg := freeProL_geometricGroup_of_frobeniusOnTower frobeniusOnTower_holds
  have tm := cocycleTrace_of_invariantCharacters e1 lt cg
  have tf := traceFormula_of_fundamentalIdentity_of_cuspInertia e1 cg
  have du := du_of_e1_of_d1 e1 (dualityOfFrobeniusCounts_holds e1 f0 frobeniusCount_one_holds (frobeniusCount_two_of_fundamentalIdentity e1) (frobeniusCount_three_implication_holds bh en hk rc e1 di f0) (frobeniusCount_four_implication_holds bb mo))
  have p3 := p3Of_holds e1 e2 p2_holds₂
  have co := determinantCongruence_implication_holds fg (groupRingDeterminant_implication_holds tm fg e1 e2 DworkTheory.groupRingSeriesDetEqOne_holds) uo_holds e1 e2 groupRingUnits_holds
  exact ⟨uniformProductFormulaImplication_holds e1 lt tf du d3 f0 p0 (p1Of_holds e1 f0 p0) p3 (p4Of_holds e1 e2 wt has p0 p3 (rankOneImplicationOfDerivations_holds dd rc hk e1 e2 di nt df bd a0 characterSum_lemma_holds) rw rt rs co) p6_holds, rc, tm, tf, du,
    duality_of_traceFormula B2.cuspForm_auxiliary_holds tf du, has, hMu_holds, characterFormula_of_reciprocity rc, bb, di⟩
theorem join5d : UniformProductFormulaForAll ∧ Rec ∧ TM ∧ LFunctionRationality ∧ LFunctionDuality ∧ DualityForAllSystems ∧ ArtinSchreierExistence ∧ HMu ∧ HFm ∧ B1 ∧ FieldOfCoverExists := join5n conductorInCovers_of_reciprocity
end PadicSections.G.FunctionFieldLanglands.ProductFormulaTraceTheory
