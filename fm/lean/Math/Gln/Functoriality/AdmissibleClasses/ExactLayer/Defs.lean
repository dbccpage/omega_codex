import Gln.Functoriality.AdmissibleClasses.SolubleCase.Basic
import Gln.Functoriality.AdmissibleClasses.ExactLayer.Statement
import Gln.Functoriality.AdmissibleClasses.ExactLifts.AdmissibleFields
import Gln.Functoriality.AdmissibleClasses.IteratedClass.CyclicLifts
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace AdmissibleClasses.P
class ExactLiftClassFrame [AdmissibleFieldClass] : Prop where
  fr : W.Fr AdmissibleFieldClass.A
end AdmissibleClasses.P
section
open NumberField IsDedekindDomain Filter
open scoped Classical
open AdmissibleField AdmissibleField.In
open AutomorphicRepresentationsGL hiding WBC
open CharactersWithLocalConditions AutomorphyLiftingStatement WeilDeligneTheory SymmetricPowerDeduction.Loc AutomorphicTensorProduct BaseChangeAndInduction
open TotallyRealAndCMFunctoriality (Fam cuspidalLocalParameters isobaricLocalParameters IsSymPowerFinitePlace IsSymPowerRealPlace)
open TotallyRealFunctoriality (realParameterOfSum coI ofUnitaryCusp)
open CyclicBaseChange (Inv Cong ExponentBoundAE Bd exF exI HasQuarterExponents projectionDatum)
open CyclicBaseChange.SymSquareTwistedExteriorOrders (GoodPlacesWithTensor)
open BaseChangeAndInduction.UnitarityOfLifts (yy U)
namespace AdmissibleClasses.P.ExactLifts₂.In
variable [AdmissibleFieldClass]
def AdA (P : ∀ (K : Fld) [NumberField K], Prop) : Prop := ∀ (K : Fld) [NumberField K], SO.Adm K → P K
def ForAdmissibleExtensions (P : ∀ (K K' : Fld) [NumberField K] [NumberField K'], K ≤ K' → Prop) : Prop :=
  ∀ (K K' : Fld) [NumberField K] [NumberField K'] (h : K ≤ K'), SO.Adm K → SO.Adm K' → P K K' h
def LocalFamiliesSpanInClass : Prop := AdA fun K _ => ∀ P hP, LocalLanglandsCorrespondence.Span (LocalLanglandsCorrespondence.Fam K P hP)
def DifferenceRealizationAdmissible : Prop := AdA fun F _ => ∀ (A : AutomorphicTensorProduct.Isob F) (R R' : Multiset (LocalLanglandsCorrespondence.UnitaryHeckeCharacterOver F)),
  LocalLanglandsCorrespondence.Real A (fun P => LocalLanglandsCorrespondence.RR R P - LocalLanglandsCorrespondence.RR R' P) → ∀ P, P.IsMaximal → SolubleTowers.N.wS A P + LocalLanglandsCorrespondence.RR R' P = LocalLanglandsCorrespondence.RR R P
def T3A : Prop := AdA fun K _ => ∀ X Z B : AutomorphicTensorProduct.Isob K, AutomorphicTensorProduct.Unit X → AutomorphicTensorProduct.Unit Z → IsWeakTensorProduct₂ X Z B → SolubleTowers.N.wS B = SolubleTowers.N.wS X * SolubleTowers.N.wS Z
def WeakTensorProductsExist₂ : Prop := AdA fun K _ => ∀ X Z : AutomorphicTensorProduct.Isob K, AutomorphicTensorProduct.Unit X → AutomorphicTensorProduct.Unit Z → ∃ B, rank B = rank X * rank Z ∧ IsWeakTensorProduct₂ X Z B
def Lifts : Prop := ForAdmissibleExtensions fun K K' _ _ h =>
  (∀ A : AutomorphicTensorProduct.Isob K, ∃ A' : AutomorphicTensorProduct.Isob K', WBC h A A' ∧ rank A' = rank A ∧ (AutomorphicTensorProduct.Unit A → AutomorphicTensorProduct.Unit A') ∧
    ∀ w, SphI A (und h w) → SphI A' w ∧ satI A' w = (satI A (und h w)).map (· ^ fd h w)) ∧
  ∀ A' : AutomorphicTensorProduct.Isob K', ∃ A : AutomorphicTensorProduct.Isob K, IsWeakAutomorphicInduction h A' A ∧ (AutomorphicTensorProduct.Unit A' → AutomorphicTensorProduct.Unit A)
def ExRes : Prop := ForAdmissibleExtensions fun K K' _ _ h => ∀ (A : AutomorphicTensorProduct.Isob K) (A' : AutomorphicTensorProduct.Isob K'), WBC h A A' →
  SolubleTowers.N.wS A' = SolubleTowers.N.CharacterSystemRestriction K' (SolubleTowers.N.wS A) ∧ ResFin h (isobaricFamily A) (isobaricFamily A')
def ExInd : Prop := ForAdmissibleExtensions fun K K' _ _ h => ∀ (A : AutomorphicTensorProduct.Isob K) (A' : AutomorphicTensorProduct.Isob K'), IsWeakAutomorphicInduction h A' A →
  SolubleTowers.N.wS A = SolubleTowers.N.IndS K K' (SolubleTowers.N.wS A') ∧ IndFin h (isobaricFamily A') (isobaricFamily A)
def Exact : Prop :=
  (ForAdmissibleExtensions fun K K' _ _ h => ∀ (A : AutomorphicTensorProduct.Isob K) (A' : AutomorphicTensorProduct.Isob K'), AutomorphicTensorProduct.Unit A → AutomorphicTensorProduct.Unit A' →
    (IsWeakAutomorphicInduction h A' A → IndFin h (isobaricFamily A') (isobaricFamily A) ∧ IndInf h (isobaricFamily A') (isobaricFamily A)) ∧
    (WBC h A A' → ResFin h (isobaricFamily A) (isobaricFamily A') ∧ ResInf h (isobaricFamily A) (isobaricFamily A'))) ∧
  AdA fun K _ => ∀ X Z B : AutomorphicTensorProduct.Isob K, AutomorphicTensorProduct.Unit X → AutomorphicTensorProduct.Unit Z → IsWeakTensorProduct₂ X Z B →
    (∀ v, sup ((isobaricFamily B).fin v) = sup (tenP ((isobaricFamily X).fin v) ((isobaricFamily Z).fin v))) ∧
    (CMBaseChange.IsTemperedAlmostEverywhere₃ X ∨ CMBaseChange.IsTemperedAlmostEverywhere₃ Z → AutomorphicTensorProduct.Unit B ∧ IsTensorFamily₂ (isobaricFamily X) (isobaricFamily Z) (isobaricFamily B))
def ExactInductionClause : Prop := ForAdmissibleExtensions fun K K' _ _ h => ∀ σ : UC K', ∃ S : TotallyRealAndCMFunctoriality.FormalIsobaricSum K, TotallyRealAndCMFunctoriality.Unitary S ∧ IndFin h (cuspidalLocalParameters σ) (isobaricLocalParameters S) ∧ IndInf h (cuspidalLocalParameters σ) (isobaricLocalParameters S)
def ExactBaseChangeClause : Prop := ForAdmissibleExtensions fun K K' _ _ h => ∀ π : UC K, ∃ S : TotallyRealAndCMFunctoriality.FormalIsobaricSum K', TotallyRealAndCMFunctoriality.Unitary S ∧ ResFin h (cuspidalLocalParameters π) (isobaricLocalParameters S) ∧ ResInf h (cuspidalLocalParameters π) (isobaricLocalParameters S)
def TensorSupportClause : Prop := AdA fun K _ => ∀ π₁ π₂ : UC K, ∃ S : TotallyRealAndCMFunctoriality.FormalIsobaricSum K, TotallyRealAndCMFunctoriality.rank S = π₁.1.1 * π₂.1.1 ∧
  (∀ v, sup ((isobaricLocalParameters S).fin v) = sup (tenP ((cuspidalLocalParameters π₁).fin v) ((cuspidalLocalParameters π₂).fin v))) ∧
  (TotallyRealAndCMFunctoriality.IsTemperedAlmostEverywhere π₁ ∨ TotallyRealAndCMFunctoriality.IsTemperedAlmostEverywhere π₂ → TotallyRealAndCMFunctoriality.Unitary S ∧ IsTensorFamily₂ (cuspidalLocalParameters π₁) (cuspidalLocalParameters π₂) (isobaricLocalParameters S))
def TemperedOfCongruentExponents : Prop := AdA fun K _ => ∀ π : UC K, (∃ v, CyclicBaseChange.Cong 1 (CyclicBaseChange.exF v (ofUnitaryCusp π))) ∨ (∃ τ, CyclicBaseChange.Cong 1 (CyclicBaseChange.exI τ (ofUnitaryCusp π))) → TotallyRealAndCMFunctoriality.Tempered π
def SymmetricPowerClause₂ : Prop := AdA fun K _ => ∀ π : UC K, π.1.1 = 2 → ∀ j : ℕ, ∃ S : TotallyRealAndCMFunctoriality.FormalIsobaricSum K, TotallyRealAndCMFunctoriality.Unitary S ∧
  (∀ v, IsSymPowerFinitePlace (ptV K v) j ((cuspidalLocalParameters π).fin v) ((isobaricLocalParameters S).fin v)) ∧ (∀ w, IsSymPowerRealPlace j ((cuspidalLocalParameters π).re w) ((isobaricLocalParameters S).re w)) ∧
  ∀ w, IsSymC j ((cuspidalLocalParameters π).co w) ((isobaricLocalParameters S).co w)
def ArtinMatchingEverywhere : Prop := AdA fun K _ => ∀ (N : ℕ) (ρ : Gal K →* Mat N ℂ) (A : AutomorphicTensorProduct.Isob K), SolubleTowers.HasFiniteLevel₅ ρ → SolubleTowers.MatchesAlmostEverywhere₂ A (WeilDeligneTheory.ch ρ) → ArtFin ρ (isobaricFamily A)
def ArtinCuspidalClause : Prop := ForAdmissibleExtensions fun K M _ _ _ => ∀ (N : ℕ) (ρ : Gal K →* Mat N ℂ), Irred ρ → (∀ g : Gal K, (g : G) ∈ Gal M → ρ g = 1) →
  ∃ π : UC K, π.1.1 = N ∧ ArtFin ρ (cuspidalLocalParameters π) ∧ IsArtinInfiniteComponent ρ (cuspidalLocalParameters π)
def ExSym : Prop := AdA fun K _ => ∀ (π : UC K) (j : ℕ) (S : AutomorphicTensorProduct.Isob K), π.1.1 = 2 → AutomorphicTensorProduct.Unit S →
  (∀ᶠ v in cofinite, ∀ a b, satI {ofUnitaryCusp π} v = {a, b} → satI S v = TensorProductLocalParameters.hsym a b j) →
  (∀ v, IsSymPowerFinitePlace (ptV K v) j ((cuspidalLocalParameters π).fin v) ((isobaricFamily S).fin v)) ∧ (∀ w, IsSymPowerRealPlace j ((cuspidalLocalParameters π).re w) ((isobaricFamily S).re w)) ∧
  ∀ w, IsSymC j ((cuspidalLocalParameters π).co w) ((isobaricFamily S).co w)
def DominanceOverAdmissible : Prop := AdA fun K _ => TensorDominance K
def GaloisExtensionForPlace : Prop := AdA fun K _ => ∀ (A : AutomorphicTensorProduct.Isob K) (v : AutomorphicTensorProduct.Pl K), ∃ (k L : Fld) (_ : NumberField k) (_ : IsCMField k) (_ : NumberField L)
  (h : K ≤ L) (h' : k ≤ L) (x : AutomorphicTensorProduct.Pl L), Base k ∧ (GalOver k L ∧ SO.Adm L) ∧ und h x = v ∧ SplitIn h' (und h' x) ∧ SplitIn h' (cv (und h' x)) ∧
  ∀ P hP, und h' (PolarisedDeformation.pt L P hP).v = und h' x ∨ und h' (PolarisedDeformation.pt L P hP).v = cv (und h' x) →
    ∀ u ∈ Ine P ⊓ Gal L, ∀ g, SolubleTowers.N.wS A P (g * u) = SolubleTowers.N.wS A P g
def DominanceOverGaloisExtension : Prop := ∀ (k L : Fld) [NumberField k] [IsCMField k] [NumberField L] (h : k ≤ L) (x : AutomorphicTensorProduct.Pl L) (X Z B : AutomorphicTensorProduct.Isob L), Base k →
  GalOver k L ∧ SO.Adm L → SplitIn h (und h x) → SplitIn h (cv (und h x)) → AutomorphicTensorProduct.Unit X → AutomorphicTensorProduct.Unit Z → IsWeakTensorProduct₂ X Z B →
  (∀ y, und h y = und h x ∨ und h y = cv (und h x) → ∀ a ∈ (isobaricFamily (X + Z)).fin y, IsUnramifiedIrreducible a.1.1) →
  ParameterMajorizedBy (tenP ((isobaricFamily X).fin x) ((isobaricFamily Z).fin x)) ((isobaricFamily B).fin x)
def TenOf : Prop := AdA fun K _ => TensorDominance K → TensorSphericalEverywhere K
def HasGoodPlaces₃ : Prop := AdA fun K _ => ∃ g : AutomorphicTensorProduct.Isob K → AutomorphicTensorProduct.Pl K → Prop, GoodPlacesWithTensor g
def FiniteExponentInvariantAdmissible : Prop := AdA fun K _ => ∀ v : AutomorphicTensorProduct.Pl K, Inv (exF v)
def NoTypeOneAtFinitePlace : Prop := AdA fun K _ => ∀ (ρ : CF K) (v : AutomorphicTensorProduct.Pl K), ρ.f.Unitary → ¬ HasQuarterExponents v ρ
def TemperedOfOneFinitePlace : Prop := AdA fun K _ => ∀ π : UC K, (∃ v, IsTemperedParameter₂ ((cuspidalLocalParameters π).fin v)) → TotallyRealAndCMFunctoriality.Tempered π
def TemperedOfHalfIntegralExponents₂ : Prop := AdA fun K _ => ∀ π : UC K, (∃ φ, ∀ e ∈ exI φ (ofUnitaryCusp π), ∃ m : ℤ, 2 * e = m) → TotallyRealAndCMFunctoriality.Tempered π
def ArchimedeanExponentBound : Prop := AdA fun K _ => ∀ (π : CF K) (δ : ℝ), π.f.Unitary → ExponentBoundAE {π} δ → ∀ w, ∀ a ∈ π.f.parC w, |a.2.re| ≤ δ
def ArchimedeanDominanceAdmissible : Prop := AdA fun K _ => IsTotallyComplex K → ∀ (π ρ : CF K) (B : AutomorphicTensorProduct.Isob K) (w : CP K) (c : ℤ × ℂ), π.f.Unitary → ρ.f.Unitary →
  IsWeakTensorProduct₂ {π} {ρ} B → ExponentBoundAE {π} (1 / 4) → ExponentBoundAE {ρ} (1 / 4) → c.2.re = -1 / 2 → projectionDatum (π.f.parC w) (ρ.f.parC w) c ≤ (coI B w).count c
def NotAllExponentsQuarter : Prop := AdA fun K _ => IsTotallyComplex K → ∀ (ρ : CF K) (φ : K →+* ℂ), ρ.f.Unitary →
  ¬ ∀ e ∈ exI φ ρ, ∃ m : ℤ, e = 1 / 4 + m / 2
def TensorExactOfMonodromyZero : Prop := AdA fun K _ => ∀ π₁ π₂ : UC K, ∃ S : TotallyRealAndCMFunctoriality.FormalIsobaricSum K, TotallyRealAndCMFunctoriality.rank S = π₁.1.1 * π₂.1.1 ∧
  (∀ v, sup ((isobaricLocalParameters S).fin v) = sup (tenP ((cuspidalLocalParameters π₁).fin v) ((cuspidalLocalParameters π₂).fin v))) ∧
  (∀ v, sup ((cuspidalLocalParameters π₁).fin v) = (cuspidalLocalParameters π₁).fin v → sup ((cuspidalLocalParameters π₂).fin v) = (cuspidalLocalParameters π₂).fin v →
    (isobaricLocalParameters S).fin v = tenP ((cuspidalLocalParameters π₁).fin v) ((cuspidalLocalParameters π₂).fin v)) ∧
  (TotallyRealAndCMFunctoriality.IsTemperedAlmostEverywhere π₁ ∨ TotallyRealAndCMFunctoriality.IsTemperedAlmostEverywhere π₂ → TotallyRealAndCMFunctoriality.Unitary S ∧ IsTensorFamily₂ (cuspidalLocalParameters π₁) (cuspidalLocalParameters π₂) (isobaricLocalParameters S))
def MainClausesAdmissible : Prop := AdA fun K _ => AutomorphicRepComparison.RankLeSixOrSevenClause K
def SphericalTemperedOfAlmostEverywhere : Prop := AdA fun K _ => ∀ X : AutomorphicTensorProduct.Isob K, AutomorphicTensorProduct.Unit X → CMBaseChange.IsTemperedAlmostEverywhere₃ X → ∀ v, SphI X v → CMBaseChange.Tp X v
def StrongArtinAdmissibleExtension : Prop := ForAdmissibleExtensions fun K M _ _ _ => ∀ (n : ℕ) (ρ : Gal K →* Mat n ℂ), Irred ρ → (∀ g : Gal K, (g : G) ∈ Gal M → ρ g = 1) →
  ∃ π : CF K, SolubleTowers.MatchesAlmostEverywhere₂ {π} (WeilDeligneTheory.ch ρ)
end AdmissibleClasses.P.ExactLifts₂.In
end
section
open NumberField
open AutomorphicRepresentationsGL hiding WBC
open WeilDeligneTheory CharactersWithLocalConditions AutomorphyLiftingStatement AutomorphicTensorProduct BaseChangeAndInduction
open SolubleTowers.N (AIx BCx)
namespace AdmissibleClasses.P.ExactLifts₂

export In (AdA ForAdmissibleExtensions LocalFamiliesSpanInClass DifferenceRealizationAdmissible T3A WeakTensorProductsExist₂ Lifts ExRes ExInd Exact ExactInductionClause ExactBaseChangeClause TensorSupportClause TemperedOfCongruentExponents SymmetricPowerClause₂ ArtinMatchingEverywhere ArtinCuspidalClause ExSym DominanceOverAdmissible GaloisExtensionForPlace DominanceOverGaloisExtension TenOf HasGoodPlaces₃ FiniteExponentInvariantAdmissible NoTypeOneAtFinitePlace TemperedOfOneFinitePlace TemperedOfHalfIntegralExponents₂ ArchimedeanExponentBound ArchimedeanDominanceAdmissible NotAllExponentsQuarter TensorExactOfMonodromyZero MainClausesAdmissible SphericalTemperedOfAlmostEverywhere StrongArtinAdmissibleExtension)
variable [AdmissibleFieldClass] [ExactLiftClassFrame]
theorem fcm (k : Fld) [NumberField k] [IsCMField k] : SO.Adm k := ExactLiftClassFrame.fr.cm k inferInstance
theorem exact_induction_and_baseChange_of_admissible {K K' : Fld} [NumberField K] [NumberField K'] (h : K ≤ K') (a : SO.Adm K) (a' : SO.Adm K') : AIx K K' ∧ BCx K K' :=
  ExactLiftClassFrame.fr.mix K K' h a a'
theorem ft4 (K : Fld) [NumberField K] (a : SO.Adm K) (π : UC K) : CMBaseChange.IsTemperedAlmostEverywhere₃ {TotallyRealFunctoriality.ofUnitaryCusp π} → TotallyRealAndCMFunctoriality.Tempered π := ExactLiftClassFrame.fr.t4 K a π
theorem ftp {K : Fld} [NumberField K] (a : SO.Adm K) : ∃ (F : Fld) (_ : NumberField F) (h : F ≤ K), SolubleTowers.HasTensorProducts h := ExactLiftClassFrame.fr.tp K a
theorem span_family_of_admissible {K : Fld} [NumberField K] (a : SO.Adm K) : ∀ P hP, LocalLanglandsCorrespondence.Span (LocalLanglandsCorrespondence.Fam K P hP) := ExactLiftClassFrame.fr.span K a
theorem exists_totallyReal_galois_admissible_sup {K : Fld} [NumberField K] (a : SO.Adm K) : ∃ (F L : Fld) (_ : NumberField F) (_ : NumberField L), IsTotallyReal F ∧
    F ≤ K ∧ K ≤ L ∧ GalOver F L ∧ ∀ (k : Fld) [NumberField k], IsCMField k → F ≤ k → SO.Adm (L ⊔ k) := ExactLiftClassFrame.fr.anc K a
theorem exists_galois_solubleSteps_admissible {K M : Fld} [NumberField K] [NumberField M] (h : K ≤ M) (a : SO.Adm K) (b : SO.Adm M) :
    ∃ (N : Fld) (_ : NumberField N), GalOver K N ∧ M ≤ N ∧ ∀ E : Fld, K ≤ E → SolStep E N → SO.Adm E := ExactLiftClassFrame.fr.rad K M h a b
omit [AdmissibleFieldClass] [ExactLiftClassFrame] in
theorem gal_sup {F L k : Fld} (g : GalOver F L) (h : F ≤ k) : GalOver k (L ⊔ k) :=
  ⟨le_sup_right, fun s hs t ht => mem_Gal_sup.2 ⟨g.2 s (Gal_anti h hs) t (mem_Gal_sup.1 ht).1,
    mul_mem (mul_mem hs (mem_Gal_sup.1 ht).2) (inv_mem hs)⟩⟩
theorem fields {K : Fld} [NumberField K] (aK : SO.Adm K) : ∃ (k L : Fld) (_ : NumberField k) (_ : IsCMField k)
    (_ : NumberField L), Base k ∧ GalOver k L ∧ K ≤ L ∧ SO.Adm L ∧ SO.Adm k ∧ IsTotallyComplex L := by
  obtain ⟨F, L₀, nF, nL₀, tF, hFK, hKL, g, c⟩ := exists_totallyReal_galois_admissible_sup aK
  obtain ⟨Q, -, -⟩ := TotallyRealFunctoriality.v4 F ∅ (.inl tF)
  obtain ⟨nL, -, -⟩ := _root_.SolubleTowers.twF.2.2.2.2.2.2 L₀ Q.k
  exact ⟨Q.k, L₀ ⊔ Q.k, inferInstance, inferInstance, nL, Q.base, gal_sup g Q.le, hKL.trans le_sup_left,
    c Q.k inferInstance Q.le, fcm Q.k, _root_.AdmissibleField.FinitePlaceExponents.isTotallyComplex_of_le₇ le_sup_right⟩
end AdmissibleClasses.P.ExactLifts₂
end
