import Gln.ArtinConjecture.AllFieldsProofs.AutomorphicForms.BalancedEigensystems.Statements
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.TotallyComplexCohomology.HighestWeight
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.LatticeDatum.TotallyComplexExistence
set_option autoImplicit false
open scoped NumberField Matrix Topology Classical Kronecker Matrix.Norms.Operator
open NumberField
open AdelicSymplecticBasics (Pl Fv)
open AutomorphicRepresentationsGL (Cusp)
open LocalHarmonicAnalysis SimpleTraceFormula UnitaryBaseChange
open ArithmeticGroupCohomology (Level LocalisationVanishes GLa GLq rationalToAdelicGL₅ IsLev)
open AutomorphicCohomology (GfN eN KfN pulledBackGeneralLinearLevel cohomologyBottomDegree lz standardParabolic matRep coefficientCohomology latticeCoefficientCohomology tN principalLevel₂)
open AutomorphicCohomology.TwistCharacterVanishing (OperatorCoefficientsRelated dies_of_linearEquiv₂ dies_snd_of_prod)
open ArtinGalois.ArchimedeanStandardDatum (GeneralLinearDatum₂ GiN SymmetricSpaceGL₂ loI)
open scoped ArtinGalois.ArchimedeanStandardDatum
open ArtinGaloisProofs.t5_a2i (wt_red coh_top)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace ArtinAllFieldsProofs.P3_11
attribute [local instance] ArtinGalois.ArchimedeanStandardDatum.loI
attribute [-instance] AutomorphicCohomology.IntegralHermitianFactorization.dCP LocallySymmetricDeRham.AdelicUnitaryGroupFour.dCP

set_option maxHeartbeats 800000 in
theorem topWOf_holds : ArtinAllFieldsProofs.P3_11.TopWOf := by
  unfold ArtinAllFieldsProofs.P3_11.TopWOf
  intro hDeg hCusp hCohN hWig hPsi hWtN hVec hKP hKMV hCore hCharacterProjectionTrace hIsob
    E _ _ N hN hPar wt V _ _ ρ L S T _ _ a θ s k w hw hLS hs hx hB hI
  obtain ⟨n, rfl⟩ : ∃ n, N = n + 1 := ⟨N - 1, by omega⟩
  have hCoh := AutomorphicCohomology.cohIso_holds
  obtain ⟨l, W, hU, hla, hWa, hWe, e, he⟩ := wt_red ArtinGalois.RCt.hWD_holds hw
  obtain ⟨groupStructure₂, lgf, hex⟩ := ArtinGalois.ArchimedeanStandardDatum.gNEx_holds E n
  obtain ⟨u⟩ := hex l hU
  obtain ⟨-, -, -, hL⟩ := hCohN hCoh AutomorphicCohomology.zSplit_holds AutomorphicCohomology.twChar_holds E n l u L S hLS
  obtain ⟨a', hc, hcoh⟩ := hL T a
  have hΔ : ∀ x, x ∈ u.Γ ↔ x ∈ u.Γ ∧ ∀ i, x.1 i ∈ standardParabolic ℂ (n + 1) ∅ := fun x => by simp [standardParabolic]
  obtain ⟨-, -, e1'⟩ := hcoh ∅ u.Γ W hWe hΔ
  have n1 : ¬ LocalisationVanishes (RingHom.ker θ) (latticeCoefficientCohomology u.w u.Γ a' (k + 1)) := fun h => by
    obtain ⟨f⟩ := e1' k
    obtain ⟨g⟩ := coh_top hCoh a W k
    obtain ⟨g'⟩ := AutomorphicCohomology.TranslationOperatorMap.coh_tr hCoh a ρ (matRep W) (rationalToAdelicGL₅ E (n + 1)) e he k
    exact hx (dies_of_linearEquiv₂ _ g'.symm (dies_of_linearEquiv₂ _ g (dies_snd_of_prod (dies_of_linearEquiv₂ _ f h))))
  have hD := hDeg hCusp hCohN hWig hPsi hWtN hVec hKP hKMV hCore hCharacterProjectionTrace hIsob E n l u L S T a a' θ s
  have ed : (AutomorphicCohomology.IntegralHermitianFactorization.dCP : DecidableEq (AutomorphicRepresentationsGL.CP E)) = fun a b => Subtype.instDecidableEq a b :=
    Subsingleton.elim _ _
  rw [ed] at hD
  obtain ⟨-, r, hPi⟩ := hD W (k + 1) w hLS hc hs hB hWa hWe hPar n1
  obtain ⟨Pi, hW, hE⟩ := hPi (by omega)
  exact ⟨by omega, Pi, hla ▸ hW, hE⟩

end ArtinAllFieldsProofs.P3_11
