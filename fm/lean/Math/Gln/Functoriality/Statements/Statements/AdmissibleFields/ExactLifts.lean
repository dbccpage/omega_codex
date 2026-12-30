import Gln.Functoriality.Statements.Statements.AdmissibleFields.Prerequisites
import Gln.Functoriality.Statements.Statements.AdmissibleFields.Statement
open NumberField IsDedekindDomain Filter
open scoped Classical
set_option linter.unusedVariables false
noncomputable section
namespace AdmissibleField.In
open AutomorphicRepresentationsGL hiding WBC
open CharactersWithLocalConditions AutomorphyLiftingStatement WeilDeligneTheory SymmetricPowerDeduction.Loc AutomorphicTensorProduct BaseChangeAndInduction
open TotallyRealAndCMFunctoriality (Fam cuspidalLocalParameters isobaricLocalParameters IsSymPowerFinitePlace IsSymPowerRealPlace)
open TotallyRealFunctoriality (realParameterOfSum coI ofUnitaryCusp)
def AdA (P : ∀ (K : Fld) [NumberField K], Prop) : Prop := ∀ (K : Fld) [NumberField K], SolubleTowers.Adm K → P K
def ForallAdmissibleExtensions (P : ∀ (K K' : Fld) [NumberField K] [NumberField K'], K ≤ K' → Prop) : Prop :=
  ∀ (K K' : Fld) [NumberField K] [NumberField K'] (h : K ≤ K'), SolubleTowers.Adm K → SolubleTowers.Adm K' → P K K' h
def MixAdm : Prop := ForallAdmissibleExtensions fun K K' _ _ _ => SolubleTowers.N.IsSolubleTotallyRealCompositumPair K K'
def RadAdm : Prop := ForallAdmissibleExtensions fun K M _ _ _ => ∀ (n : ℕ) (ρ : Gal K →* Mat n ℂ), (∀ g : Gal K, (g : G) ∈ Gal M → ρ g = 1) → SolubleTowers.N.FactorsSolubleOverTotallyReal K ρ
def FamiliesSpanAdmissible : Prop := AdA fun K _ => ∀ P hP, LocalLanglandsCorrespondence.Span (LocalLanglandsCorrespondence.Fam K P hP)
def VirtualRealisationExact : Prop := AdA fun F _ => ∀ (A : AutomorphicTensorProduct.Isob F) (R R' : Multiset (LocalLanglandsCorrespondence.UnitaryHeckeCharacterOver F)),
  LocalLanglandsCorrespondence.Real A (fun P => LocalLanglandsCorrespondence.RR R P - LocalLanglandsCorrespondence.RR R' P) → ∀ P, P.IsMaximal → SolubleTowers.N.wS A P + LocalLanglandsCorrespondence.RR R' P = LocalLanglandsCorrespondence.RR R P
def T3A : Prop := AdA fun K _ => ∀ X Z B : AutomorphicTensorProduct.Isob K, AutomorphicTensorProduct.Unit X → AutomorphicTensorProduct.Unit Z → IsWeakTensorProduct₂ X Z B → SolubleTowers.N.wS B = SolubleTowers.N.wS X * SolubleTowers.N.wS Z
def WeakTensorProductsExist : Prop := AdA fun K _ => ∀ X Z : AutomorphicTensorProduct.Isob K, AutomorphicTensorProduct.Unit X → AutomorphicTensorProduct.Unit Z → ∃ B, rank B = rank X * rank Z ∧ IsWeakTensorProduct₂ X Z B
def Lifts : Prop := ForallAdmissibleExtensions fun K K' _ _ h =>
  (∀ A : AutomorphicTensorProduct.Isob K, ∃ A' : AutomorphicTensorProduct.Isob K', WBC h A A' ∧ rank A' = rank A ∧ (AutomorphicTensorProduct.Unit A → AutomorphicTensorProduct.Unit A') ∧
    ∀ w, SphI A (und h w) → SphI A' w ∧ satI A' w = (satI A (und h w)).map (· ^ fd h w)) ∧
  ∀ A' : AutomorphicTensorProduct.Isob K', ∃ A : AutomorphicTensorProduct.Isob K, IsWeakAutomorphicInduction h A' A ∧ (AutomorphicTensorProduct.Unit A' → AutomorphicTensorProduct.Unit A)
def ExRes : Prop := ForallAdmissibleExtensions fun K K' _ _ h => ∀ (A : AutomorphicTensorProduct.Isob K) (A' : AutomorphicTensorProduct.Isob K'), WBC h A A' →
  SolubleTowers.N.wS A' = SolubleTowers.N.CharacterSystemRestriction K' (SolubleTowers.N.wS A) ∧ ResFin h (isobaricFamily A) (isobaricFamily A')
def ExInd : Prop := ForallAdmissibleExtensions fun K K' _ _ h => ∀ (A : AutomorphicTensorProduct.Isob K) (A' : AutomorphicTensorProduct.Isob K'), IsWeakAutomorphicInduction h A' A →
  SolubleTowers.N.wS A = SolubleTowers.N.IndS K K' (SolubleTowers.N.wS A') ∧ IndFin h (isobaricFamily A') (isobaricFamily A)
def Exact : Prop :=
  (ForallAdmissibleExtensions fun K K' _ _ h => ∀ (A : AutomorphicTensorProduct.Isob K) (A' : AutomorphicTensorProduct.Isob K'), AutomorphicTensorProduct.Unit A → AutomorphicTensorProduct.Unit A' →
    (IsWeakAutomorphicInduction h A' A → IndFin h (isobaricFamily A') (isobaricFamily A) ∧ IndInf h (isobaricFamily A') (isobaricFamily A)) ∧
    (WBC h A A' → ResFin h (isobaricFamily A) (isobaricFamily A') ∧ ResInf h (isobaricFamily A) (isobaricFamily A'))) ∧
  AdA fun K _ => ∀ X Z B : AutomorphicTensorProduct.Isob K, AutomorphicTensorProduct.Unit X → AutomorphicTensorProduct.Unit Z → IsWeakTensorProduct₂ X Z B →
    (∀ v, sup ((isobaricFamily B).fin v) = sup (tenP ((isobaricFamily X).fin v) ((isobaricFamily Z).fin v))) ∧
    (CMBaseChange.IsTemperedAlmostEverywhere₃ X ∨ CMBaseChange.IsTemperedAlmostEverywhere₃ Z → AutomorphicTensorProduct.Unit B ∧ IsTensorFamily₂ (isobaricFamily X) (isobaricFamily Z) (isobaricFamily B))
def AutomorphicInductionClause : Prop := ForallAdmissibleExtensions fun K K' _ _ h => ∀ σ : UC K', ∃ S : TotallyRealAndCMFunctoriality.FormalIsobaricSum K, TotallyRealAndCMFunctoriality.Unitary S ∧ IndFin h (cuspidalLocalParameters σ) (isobaricLocalParameters S) ∧ IndInf h (cuspidalLocalParameters σ) (isobaricLocalParameters S)
def BaseChangeClause : Prop := ForallAdmissibleExtensions fun K K' _ _ h => ∀ π : UC K, ∃ S : TotallyRealAndCMFunctoriality.FormalIsobaricSum K', TotallyRealAndCMFunctoriality.Unitary S ∧ ResFin h (cuspidalLocalParameters π) (isobaricLocalParameters S) ∧ ResInf h (cuspidalLocalParameters π) (isobaricLocalParameters S)
def TensorProductClause : Prop := AdA fun K _ => ∀ π₁ π₂ : UC K, ∃ S : TotallyRealAndCMFunctoriality.FormalIsobaricSum K, TotallyRealAndCMFunctoriality.rank S = π₁.1.1 * π₂.1.1 ∧
  (∀ v, sup ((isobaricLocalParameters S).fin v) = sup (tenP ((cuspidalLocalParameters π₁).fin v) ((cuspidalLocalParameters π₂).fin v))) ∧
  (TotallyRealAndCMFunctoriality.IsTemperedAlmostEverywhere π₁ ∨ TotallyRealAndCMFunctoriality.IsTemperedAlmostEverywhere π₂ → TotallyRealAndCMFunctoriality.Unitary S ∧ IsTensorFamily₂ (cuspidalLocalParameters π₁) (cuspidalLocalParameters π₂) (isobaricLocalParameters S))
def TemperednessClause : Prop := AdA fun K _ => ∀ π : UC K, (∃ v, CyclicBaseChange.Cong 1 (CyclicBaseChange.exF v (ofUnitaryCusp π))) ∨ (∃ τ, CyclicBaseChange.Cong 1 (CyclicBaseChange.exI τ (ofUnitaryCusp π))) → TotallyRealAndCMFunctoriality.Tempered π
def SymmetricPowerClause : Prop := AdA fun K _ => ∀ π : UC K, π.1.1 = 2 → ∀ j : ℕ, ∃ S : TotallyRealAndCMFunctoriality.FormalIsobaricSum K, TotallyRealAndCMFunctoriality.Unitary S ∧
  (∀ v, IsSymPowerFinitePlace (ptV K v) j ((cuspidalLocalParameters π).fin v) ((isobaricLocalParameters S).fin v)) ∧ (∀ w, IsSymPowerRealPlace j ((cuspidalLocalParameters π).re w) ((isobaricLocalParameters S).re w)) ∧
  ∀ w, IsSymC j ((cuspidalLocalParameters π).co w) ((isobaricLocalParameters S).co w)
def ArtFin {K : Fld} [NumberField K] {N : ℕ} (ρ : Gal K →* Mat N ℂ) (φ : Fam K) : Prop :=
  ∀ v, ∃ V : WeilDeligneRep₂ K (ptV K v).P ℂ N, V.N = 0 ∧ (∀ w (g : Gal K), (g : G) = w.1 → V.ρ w = ρ g) ∧ φ.fin v = V.par
def ArtinMatchingEverywhere : Prop := AdA fun K _ => ∀ (N : ℕ) (ρ : Gal K →* Mat N ℂ) (A : AutomorphicTensorProduct.Isob K), SolubleTowers.HasFiniteLevel₅ ρ → SolubleTowers.MatchesAlmostEverywhere₂ A (WeilDeligneTheory.ch ρ) → ArtFin ρ (isobaricFamily A)
def StrongArtinClause : Prop := ForallAdmissibleExtensions fun K M _ _ _ => ∀ (N : ℕ) (ρ : Gal K →* Mat N ℂ), Irred ρ → (∀ g : Gal K, (g : G) ∈ Gal M → ρ g = 1) →
  ∃ π : UC K, π.1.1 = N ∧ ArtFin ρ (cuspidalLocalParameters π) ∧ IsArtinInfiniteComponent ρ (cuspidalLocalParameters π)
def ExSym : Prop := AdA fun K _ => ∀ (π : UC K) (j : ℕ) (S : AutomorphicTensorProduct.Isob K), π.1.1 = 2 → AutomorphicTensorProduct.Unit S →
  (∀ᶠ v in cofinite, ∀ a b, satI {ofUnitaryCusp π} v = {a, b} → satI S v = TensorProductLocalParameters.hsym a b j) →
  (∀ v, IsSymPowerFinitePlace (ptV K v) j ((cuspidalLocalParameters π).fin v) ((isobaricFamily S).fin v)) ∧ (∀ w, IsSymPowerRealPlace j ((cuspidalLocalParameters π).re w) ((isobaricFamily S).re w)) ∧
  ∀ w, IsSymC j ((cuspidalLocalParameters π).co w) ((isobaricFamily S).co w)
def EndTr : Prop := AllAdm fun K _ _ => Transfers K ∧ SolubleTowers.Tensor (maximalRealSubfield K) K ∧ RamanujanSelberg.SymmetricPowerLifts K ∧ RamanujanSelbergLeSixOrEssSelfDualSeven K
def ArtinForAdmissibleKernel : Prop := AllAdm fun K _ _ => SolubleTowers.ArtinIf K (AdmKernel K)
def RamanujanAlgebraicAdmissible : Prop := AllAdm fun K _ _ => RamanujanSelberg.TemperednessOfUnitarySupport K ∧ RamAlgSq K
end AdmissibleField.In
