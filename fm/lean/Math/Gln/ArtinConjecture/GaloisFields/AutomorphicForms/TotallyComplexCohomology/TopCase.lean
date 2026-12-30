import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.TotallyComplexCohomology.DegreeBound
set_option autoImplicit false
open scoped NumberField Matrix Topology Classical Kronecker Matrix.Norms.Operator
open NumberField MeasureTheory Filter
open AdelicSymplecticBasics (Pl Fv)
open AutomorphicComparison (Rp GLv)
open AutomorphicRepresentationsGL (Cusp)
open LocalHarmonicAnalysis SimpleTraceFormula UnitaryBaseChange
open ArithmeticGroupCohomology (Level LocalisationVanishes GLa GLq rationalToAdelicGL₅ localToAdelicGL prodGL IsLev localComponentGL)
open LocallySymmetricDeRham (ParabolicData Cusps latticeImage OpenLev IsIsotypicVector pullLev Repr)
open AutomorphicCohomology (GfN eN KfN pulledBackGeneralLinearLevel cohomologyBottomDegree lz standardParabolic matRep coefficientCohomology latticeCoefficientCohomology tN principalLevel₂ TS heckeEigensystemOfHom IsSph parabolicRationalPoints Flags)
open AutomorphicCohomology.TwistCharacterVanishing (nuH OperatorCoefficientsRelated dies_of_linearEquiv₂ dies_ker_prod dies_fst_of_prod dies_snd_of_prod)
open AutomorphicCohomology.CharacterTwistCohomology (twist twist_single twist_coeff twist_ideal)
open AutomorphicCohomology.GroupAlgebraIdealTwist (twist_map twist_dbl map_finsum_inj ideal_mono op_comp pull_ideal)
open ArtinGalois.ArchimedeanStandardDatum (GeneralLinearDatum₂ GiN SymmetricSpaceGL₂ ιN δN A0 LatticeDatumChoices₃ loI IsStandardCuspSystem₂)
open scoped ArtinGalois.ArchimedeanStandardDatum
open ArtinGaloisProofs.t5_a2i (nu_loc nu_lev nu_prod groupIso_apply_inverse inverse_apply_groupIso eN_injective₂ eN_surjective₂ map_op tw_iso)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
open ArtinGaloisProofs.t5_a2i (wt_red coh_top)
open ArtinGaloisProofs.t5_top
namespace ArtinGalois.ArchimedeanStandardDatum
attribute [local instance] loI
attribute [-instance] AutomorphicCohomology.IntegralHermitianFactorization.dCP LocallySymmetricDeRham.AdelicUnitaryGroupFour.dCP
set_option maxHeartbeats 800000 in
theorem topOfOf_holds : TopOfOf := by
  intro hG hWig hPsi E _ _ N hN hPar wt V _ _ ρ L S T _ _ a θ s k hw hLS hs hx hI
  obtain ⟨n, rfl⟩ : ∃ n, N = n + 1 := ⟨N - 1, by omega⟩
  have hG' := hG
  obtain ⟨hHWD, hGN, hCusp, hCohN, hWtN, hArch, hVec, hZS⟩ := hG
  have hCoh := AutomorphicCohomology.cohIso_holds
  obtain ⟨l, W, hU, hla, hWa, hWe, e, he⟩ := wt_red hHWD hw
  obtain ⟨groupStructure₂, lgf, hex⟩ := hGN E n
  obtain ⟨u⟩ := hex l hU
  obtain ⟨-, -, -, hL⟩ := hCohN hCoh AutomorphicCohomology.zSplit_holds AutomorphicCohomology.twChar_holds E n l u L S hLS
  obtain ⟨a', hc, hcoh⟩ := hL T a
  have hΔ : ∀ x, x ∈ u.Γ ↔ x ∈ u.Γ ∧ ∀ i, x.1 i ∈ standardParabolic ℂ (n + 1) ∅ := fun x => by simp [standardParabolic]
  obtain ⟨-, e0', e1'⟩ := hcoh ∅ u.Γ W hWe hΔ
  have tr : ∀ j, LocalisationVanishes (RingHom.ker θ) (coefficientCohomology a (matRep (W.comp (standardParabolic E _ ∅).subtype)) ((rationalToAdelicGL₅ E _).comp (standardParabolic E _ ∅).subtype) j) →
      LocalisationVanishes (RingHom.ker θ) (coefficientCohomology a ρ (rationalToAdelicGL₅ E (n + 1)) j) := fun j h => by
    obtain ⟨f⟩ := coh_top hCoh a W j
    obtain ⟨f'⟩ := AutomorphicCohomology.TranslationOperatorMap.coh_tr hCoh a ρ (matRep W) (rationalToAdelicGL₅ E (n + 1)) e he j
    exact dies_of_linearEquiv₂ _ f'.symm (dies_of_linearEquiv₂ _ f h)
  have n1 : ¬ LocalisationVanishes (RingHom.ker θ) (latticeCoefficientCohomology u.w u.Γ a' (k + 1)) := fun h => by
    obtain ⟨f⟩ := e1' k
    exact hx (tr k (dies_snd_of_prod (dies_of_linearEquiv₂ _ f h)))
  have n0 : ¬ LocalisationVanishes (RingHom.ker θ) (latticeCoefficientCohomology u.w u.Γ a' k) := fun h => by
    cases k with
    | zero => obtain ⟨f⟩ := e0'; exact hx (tr 0 (dies_of_linearEquiv₂ _ f h))
    | succ k => obtain ⟨f⟩ := e1' k; exact hx (tr _ (dies_fst_of_prod (dies_of_linearEquiv₂ _ f h)))
  obtain ⟨⟨r1, -⟩, Pi, hW, hE⟩ := deg_core hCusp hCohN hWig hPsi hWtN hVec u hLS a a' hc θ s hs hI W hWa hWe hPar k n0
  obtain ⟨⟨-, r2⟩, -⟩ := deg_core hCusp hCohN hWig hPsi hWtN hVec u hLS a a' hc θ s hs hI W hWa hWe hPar (k + 1) n1
  exact ⟨⟨r1, by omega⟩, Pi, hla ▸ hW, hE⟩
end ArtinGalois.ArchimedeanStandardDatum
