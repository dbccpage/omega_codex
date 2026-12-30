import Gln.ArtinConjecture.AllFieldsProofs.AutomorphicForms.BettiBound.Lemmas
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.LatticeDatum.TotallyComplexExistence
import Gln.ArtinConjecture.GaloisFields.RealGroups.LocalParameters.ArchimedeanPlace
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.ParabolicCohomology.Main
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.TotallyComplexCohomology.HighestWeight
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.TotallyComplexCohomology.InductiveStep
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.TotallyComplexCohomology.WeightReduction
set_option autoImplicit false
open scoped NumberField Matrix Topology Classical Kronecker Matrix.Norms.Operator
open NumberField
open AdelicSymplecticBasics (Pl Fv)
open ArithmeticGroupCohomology (Level GLa GLq rationalToAdelicGL₅ localToAdelicGL)
open AutomorphicCohomology (GfN eN pulledBackGeneralLinearLevel coefficientCohomology latticeCoefficientCohomology)
set_option linter.unusedSectionVars false
noncomputable section
open LocalHarmonicAnalysis SimpleTraceFormula UnitaryBaseChange
open scoped ArtinGalois.ArchimedeanStandardDatum
attribute [local instance] ArtinGalois.ArchimedeanStandardDatum.loI
attribute [-instance] AutomorphicCohomology.IntegralHermitianFactorization.dCP LocallySymmetricDeRham.AdelicUnitaryGroupFour.dCP

namespace ArtinAllFieldsLemmas.BettiWeightModel

theorem principalCongruenceLevel_good {E : CharactersWithLocalConditions.Fld} [NumberField E] [IsTotallyComplex E] (n p : ℕ) (m : Pl E → ℕ) (S : Finset (Pl E))
    (hm : ∀ w, ¬ ThetaMeasures.Above p w → m w = 0) (hS : ∀ w, ThetaMeasures.Above p w → w ∈ S) :
    ArtinGalois.RCt.IsLevelOutsideGL (ThetaMeasures.principalCongruenceLevel₄ E (n + 1) m) S :=
  have h0 : ∀ w ∉ S, m w = 0 := fun w hw => hm w fun hA => hw (hS w hA)
  ⟨(ArtinGaloisProofs.t5_step.principalLevel_isLevel_all_ranks m S h0 (n + 1)).prod, (ArtinGaloisProofs.t5_step.principalLevel_isLevel_all_ranks m S h0 (n + 1)).ker⟩

end ArtinAllFieldsLemmas.BettiWeightModel

theorem ThetaMeasures.bettiModelExists_holds : ThetaMeasures.BettiModelExists := by
  unfold ThetaMeasures.BettiModelExists
  intro E _ _ n wt V _ _ ρ p m S T _ _ a θ Pi v x h
  obtain ⟨l, W, hU, hla, -, hWe, e, he⟩ := ArtinGaloisProofs.t5_a2i.wt_red ArtinGalois.RCt.hWD_holds h.isWt
  obtain ⟨groupStructure₂, lgf, hex⟩ := ArtinGalois.ArchimedeanStandardDatum.gNEx_holds E n
  obtain ⟨u⟩ := hex l hU
  obtain ⟨-, -, -, hL⟩ := ArtinGalois.ArchimedeanStandardDatum.cohN_holds AutomorphicCohomology.cohIso_holds AutomorphicCohomology.zSplit_holds AutomorphicCohomology.twChar_holds E n l u
    (ThetaMeasures.principalCongruenceLevel₄ E (n + 1) m) S (ArtinAllFieldsLemmas.BettiWeightModel.principalCongruenceLevel_good n p m S h.mp h.pS)
  obtain ⟨a', ha', -⟩ := hL T a
  obtain ⟨Zs, -, hcor, -, -⟩ := ArtinGalois.ArchimedeanStandardDatum.archN_holds AutomorphicCohomology.purN_proof AutomorphicCohomology.temperedPrincipalSeriesCochains_holds E n l u Pi (hla.symm ▸ h.piWt)
  exact ⟨groupStructure₂, lgf, ⟨⟨l, hla, u, W, hWe, e, he, Zs, hcor, a', ha'⟩⟩⟩
