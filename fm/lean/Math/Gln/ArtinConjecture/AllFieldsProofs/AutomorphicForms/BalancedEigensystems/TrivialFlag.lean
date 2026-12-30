import Gln.ArtinConjecture.AllFieldsProofs.AutomorphicForms.BalancedEigensystems.Statements
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.LatticeDatum.TotallyComplexExistence
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.TotallyComplexCohomology.HighestWeight
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.TotallyComplexCohomology.InductiveStep
set_option autoImplicit false
open scoped NumberField Matrix Topology Classical Kronecker Matrix.Norms.Operator
open NumberField
open AdelicSymplecticBasics (Pl Fv)
open LocalHarmonicAnalysis SimpleTraceFormula UnitaryBaseChange
open ArithmeticGroupCohomology (Level LocalisationVanishes GLa GLq rationalToAdelicGL₅ localToAdelicGL prodGL IsLev)
open AutomorphicCohomology (GfN eN KfN pulledBackGeneralLinearLevel cohomologyBottomDegree lz standardParabolic parJ matRep coefficientCohomology latticeCoefficientCohomology tN principalLevel₂ TS heckeEigensystemOfHom IsSph parabolicRationalPoints)
open AutomorphicCohomology.TwistCharacterVanishing (OperatorCoefficientsRelated dies_of_linearEquiv₂ dies_ker_prod dies_fst_of_prod dies_snd_of_prod)
open ArtinGalois.ArchimedeanStandardDatum (GeneralLinearDatum₂ GiN SymmetricSpaceGL₂ ForallGeneralLinearData loI)
open scoped ArtinGalois.ArchimedeanStandardDatum
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace ArtinAllFieldsLemmas.TrivialFlagType
attribute [local instance] ArtinGalois.ArchimedeanStandardDatum.loI
attribute [-instance] AutomorphicCohomology.IntegralHermitianFactorization.dCP LocallySymmetricDeRham.AdelicUnitaryGroupFour.dCP

theorem flagParabolic_eq_top (R : Type) [CommRing R] (N : ℕ) (σ : Finset ℕ) (h : ¬∃ j ∈ σ, 0 < j ∧ j < N) : standardParabolic R N σ = ⊤ := by
  refine top_le_iff.1 fun g _ => ?_
  simp only [standardParabolic, Subgroup.mem_iInf]
  intro j hj
  have hc : ∀ x y : Fin N, decide (j ≤ x.val) = decide (j ≤ y.val) := fun x y => by
    have hj' : j = 0 ∨ N ≤ j := by
      by_contra hh
      exact h ⟨j, hj, by omega, by omega⟩
    have := x.isLt
    have := y.isLt
    simp only [decide_eq_decide]
    omega
  constructor
  · intro x y hxy
    exact absurd (hc y x) hxy.ne
  · intro x y hxy
    exact absurd (hc y x) hxy.ne

set_option maxHeartbeats 800000 in
theorem core (hD : ArtinAllFieldsProofs.P3_11.DegCoreB) (hCusp : ArtinGalois.ArchimedeanStandardDatum.CuspidalityStatementTotallyComplex) (hCohN : ArtinGalois.ArchimedeanStandardDatum.CohomologyStatementTotallyComplex) (hWig : ArtinGalois.ArchimedeanStandardDatum.WignerLemmaHarmonicForms)
    (hPsi : ArtinAllFieldsProofs.P3_11.NonCuspidalUnbalanced) (hWtN : ArtinGalois.ArchimedeanStandardDatum.WtN) (hVec : ArtinGalois.ArchimedeanStandardDatum.VectorStatementTotallyComplex) (hKP : ArtinAllFieldsProofs.P3_11.GradedCuspRegionAnnihilation)
    (hKM : ArtinAllFieldsProofs.P3_11.GradedMayerVietorisAnnihilation) (hCore : ArtinAllFieldsProofs.P3_11.GradedCoreEigensystem) (hCharacterProjectionTrace : ArtinAllFieldsProofs.P3_11.HarmonicProjectionCohomologous) (hBI : ArtinAllFieldsProofs.P3_11.BalancedIsobaricSumExponent) :
    ArtinAllFieldsProofs.P3_11.TrivialFlagFromProperFlags := by
  intro E _ _ N hN hPar σ hσ S m a l₀ W₀ θ k w hm hsph hW₀ hbal hnd
  obtain ⟨n, rfl⟩ : ∃ n, N = n + 1 := ⟨N - 1, by omega⟩
  obtain ⟨-, l, P, P', hla, hPP, hPP', hPe, hU⟩ := (ArtinGalois.RCt.hWD_holds E (n + 1)).2 l₀
  obtain ⟨⟨W, hW, hWe⟩, -⟩ := (ArtinGalois.RCt.hWD_holds E (n + 1)).2 l
  obtain ⟨groupStructure₂, lgf, hex⟩ := ArtinGalois.ArchimedeanStandardDatum.gNEx_holds E n
  obtain ⟨u⟩ := hex l hU
  have hLS : ArtinGalois.RCt.IsLevelOutsideGL (principalLevel₂ (E := E) (n + 1) m) S :=
    ⟨(ArtinGaloisProofs.t5_step.principalLevel_isLevel_all_ranks m S hm (n + 1)).prod, (ArtinGaloisProofs.t5_step.principalLevel_isLevel_all_ranks m S hm (n + 1)).ker⟩
  obtain ⟨-, -, -, hL⟩ :=
    hCohN AutomorphicCohomology.cohIso_holds AutomorphicCohomology.zSplit_holds AutomorphicCohomology.twChar_holds E n l u (principalLevel₂ (E := E) (n + 1) m) S hLS
  obtain ⟨a', hc, hcoh⟩ := hL _ a
  have htop := flagParabolic_eq_top ℂ (n + 1) σ hσ
  have hΔ : ∀ x, x ∈ u.Γ ↔ x ∈ u.Γ ∧ ∀ i, x.1 i ∈ standardParabolic ℂ (n + 1) σ := fun x => by simp [htop]
  obtain ⟨-, -, e1'⟩ := hcoh σ u.Γ W hWe hΔ
  obtain ⟨f⟩ := AutomorphicCohomology.TranslationOperatorMap.coh_tr AutomorphicCohomology.cohIso_holds a (matRep (W₀.comp (standardParabolic E (n + 1) σ).subtype))
    (matRep (W.comp (standardParabolic E (n + 1) σ).subtype)) ((rationalToAdelicGL₅ E (n + 1)).comp (standardParabolic E (n + 1) σ).subtype)
    (Matrix.toLin'OfInv hPP' hPP) (fun γ v => by
      show P *ᵥ (W₀ γ.1 *ᵥ v) = W γ.1 *ᵥ (P *ᵥ v)
      rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, hW₀, hPe, hWe]) k
  have n1 : ¬LocalisationVanishes (RingHom.ker θ) (latticeCoefficientCohomology u.w u.Γ a' (k + 1)) := fun h => by
    obtain ⟨g⟩ := e1' k
    exact hnd (dies_of_linearEquiv₂ _ f.symm (dies_snd_of_prod (dies_of_linearEquiv₂ _ g h)))
  let s : Pl E → ℕ → TS S (n + 1) := fun v j =>
    if h : v ∉ S ∧ 1 ≤ j ∧ j ≤ n + 1 then MvPolynomial.X (⟨v, h.1⟩, ⟨j - 1, by omega⟩) else 0
  have hs : ∀ v ∉ S, ∀ j ∈ Finset.Icc 1 (n + 1), ArtinGalois.RCt.IsSphericalHeckeOperatorGL a v j (s v j) := fun v hv j hj => by
    obtain ⟨j1, j2⟩ := Finset.mem_Icc.1 hj
    have h := hsph (⟨v, hv⟩, ⟨j - 1, by omega⟩)
    have e : j - 1 + 1 = j := by omega
    simp only [e] at h
    simp only [s, dif_pos (show v ∉ S ∧ 1 ≤ j ∧ j ≤ n + 1 from ⟨hv, j1, j2⟩)]
    exact h
  have hθs : (fun v j => θ (s v j)) = heckeEigensystemOfHom θ := by
    funext v j
    simp only [s, heckeEigensystemOfHom]
    split_ifs
    · rfl
    · exact map_zero θ
  have hI : (fun a b : AutomorphicRepresentationsGL.CP E => AutomorphicCohomology.IntegralHermitianFactorization.dCP a b) = fun a b => Subtype.instDecidableEq a b := Subsingleton.elim _ _
  have hD' := hD hCusp hCohN hWig hPsi hWtN hVec hKP hKM hCore hCharacterProjectionTrace hBI E n l u (principalLevel₂ (E := E) (n + 1) m) S
  rw [hI] at hD'
  obtain ⟨hpure, hk, -⟩ := hD'
    _ a a' θ s W (k + 1) w hLS hc hs (by rw [hθs]; exact hbal) hW hWe hPar n1
  refine ⟨hla ▸ hpure, ?_⟩
  have h0 : ArtinAllFieldsProofs.P3_11.stp (n + 1) σ = 0 := by
    rw [ArtinAllFieldsProofs.P3_11.stp, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    exact fun j hj hh => hσ ⟨j, hj, hh⟩
  omega

end ArtinAllFieldsLemmas.TrivialFlagType

namespace ArtinAllFieldsProofs.P3_11
attribute [local instance] ArtinGalois.ArchimedeanStandardDatum.loI

theorem trivialFlagBalanceOfCore_holds : ArtinAllFieldsProofs.P3_11.TrivialFlagBalanceOfCore :=
  fun hD hCusp hCohN hWig hPsi hWtN hVec hKP hKM hCore hCharacterProjectionTrace hBI =>
    ArtinAllFieldsLemmas.TrivialFlagType.core hD hCusp hCohN hWig hPsi hWtN hVec hKP hKM hCore hCharacterProjectionTrace hBI

end ArtinAllFieldsProofs.P3_11
