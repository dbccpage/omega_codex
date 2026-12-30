import Gln.Functoriality.Statements.Statements.AutomorphicRepresentations.Parameters
import Gln.Functoriality.SmallRank.AutomorphicForms.SolubleTransfers.GroupRingCancellation
open NumberField IsDedekindDomain Matrix Complex Filter
open scoped Classical
set_option linter.unusedVariables false
noncomputable section
namespace AutomorphicRepComparison
open AutomorphicRepresentationsGL hiding IsCusp SCusp blk Langlands
open AutomorphicRepresentation hiding rt HasVanishingConstantTerms
open RamanujanSelberg (GK GLFin Pl IsAdelicModelComparison satR)
open CharactersWithLocalConditions (Fld Gal)
open LocalCorrespondence (lf)
open WeilDeligneDictionary (FinPar ptOf ForAllNumberFieldModels IsGaloisRepTransport)
open AdmissibleField.In (atEm IndFin IndInf ResFin ResInf IsArtinInfiniteComponent)
open TotallyRealAndCMFunctoriality (cuspidalLocalParameters isobaricLocalParameters)
open SymmetricPowerDeduction.Loc (sup tenP)
section defs
variable {k k' : Fld} [NumberField k] [NumberField k']
def C1' (h : k ≤ k') : Prop := ∀ σ : UC k', ∃ S : TotallyRealAndCMFunctoriality.FormalIsobaricSum k, TotallyRealAndCMFunctoriality.Unitary S ∧ IndFin h (cuspidalLocalParameters σ) (isobaricLocalParameters S) ∧ IndInf h (cuspidalLocalParameters σ) (isobaricLocalParameters S)
def C6' (h : k ≤ k') : Prop := ∀ π : UC k, ∃ S : TotallyRealAndCMFunctoriality.FormalIsobaricSum k', TotallyRealAndCMFunctoriality.Unitary S ∧ ResFin h (cuspidalLocalParameters π) (isobaricLocalParameters S) ∧ ResInf h (cuspidalLocalParameters π) (isobaricLocalParameters S)
variable (k)
def C2' : Prop := ∀ π₁ π₂ : UC k, ∃ S : TotallyRealAndCMFunctoriality.FormalIsobaricSum k, TotallyRealAndCMFunctoriality.rank S = π₁.1.1 * π₂.1.1 ∧
  (∀ v, sup ((isobaricLocalParameters S).fin v) = sup (tenP ((cuspidalLocalParameters π₁).fin v) ((cuspidalLocalParameters π₂).fin v))) ∧
  (∀ v, sup ((cuspidalLocalParameters π₁).fin v) = (cuspidalLocalParameters π₁).fin v → sup ((cuspidalLocalParameters π₂).fin v) = (cuspidalLocalParameters π₂).fin v →
    (isobaricLocalParameters S).fin v = tenP ((cuspidalLocalParameters π₁).fin v) ((cuspidalLocalParameters π₂).fin v)) ∧
  (TotallyRealAndCMFunctoriality.IsTemperedAlmostEverywhere π₁ ∨ TotallyRealAndCMFunctoriality.IsTemperedAlmostEverywhere π₂ → TotallyRealAndCMFunctoriality.Unitary S ∧ AdmissibleField.In.IsTensorFamily₂ (cuspidalLocalParameters π₁) (cuspidalLocalParameters π₂) (isobaricLocalParameters S))
def C4' : Prop := ∀ π : UC k, π.1.1 = 2 → ∀ j : ℕ, ∃ S : TotallyRealAndCMFunctoriality.FormalIsobaricSum k, TotallyRealAndCMFunctoriality.Unitary S ∧ IsSymmetricPowerFamily j (cuspidalLocalParameters π) (isobaricLocalParameters S)
def C3' : Prop := ∀ π : UC k, (∃ v, CyclicBaseChange.Cong 1 (CyclicBaseChange.exF v (TotallyRealFunctoriality.ofUnitaryCusp π))) ∨ (∃ τ, CyclicBaseChange.Cong 1 (CyclicBaseChange.exI τ (TotallyRealFunctoriality.ofUnitaryCusp π))) → TotallyRealAndCMFunctoriality.Tempered π
def RankLeSixOrSevenClause : Prop := ∀ π : UC k, π.1.1 ≤ 6 ∨ (π.1.1 = 7 ∧ ∃ χ : UC k, χ.1.1 = 1 ∧
  ∀ᶠ v in cofinite, ∃ c, AutomorphicTensorProduct.satI {TotallyRealFunctoriality.ofUnitaryCusp χ} v = {c} ∧ (AutomorphicTensorProduct.satI {TotallyRealFunctoriality.ofUnitaryCusp π} v).map (fun z => c * z⁻¹) = AutomorphicTensorProduct.satI {TotallyRealFunctoriality.ofUnitaryCusp π} v) →
  TotallyRealAndCMFunctoriality.Tempered π
variable {k}
def C5' (h : k ≤ k') : Prop := ∀ (N : ℕ) (ρ : Gal k →* WeilDeligneTheory.Mat N ℂ), WeilDeligneTheory.Irred ρ → (∀ g : Gal k, (g : CharactersWithLocalConditions.G) ∈ Gal k' → ρ g = 1) →
  ∃ π : UC k, π.1.1 = N ∧ IsArtinFamily ρ (cuspidalLocalParameters π) ∧ IsArtinInfiniteComponent ρ (cuspidalLocalParameters π)
def J1 (h : k ≤ k') : Prop := ∀ n (π : Cusp k' (Fin n)) x, 0 < n → HasDeterminantExponent π x →
  ∃ ψ N, IsSumOfCuspidalParameters ψ N {x} ∧ IndFin h (famC π) ψ ∧ IndInf h (famC π) ψ
def J6 (h : k ≤ k') : Prop := ∀ n (π : Cusp k (Fin n)) x, 0 < n → HasDeterminantExponent π x →
  ∃ ψ N, IsSumOfCuspidalParameters ψ N {x} ∧ ResFin h (famC π) ψ ∧ ResInf h (famC π) ψ
variable (k)
def J4 : Prop := ∀ (π : Cusp k (Fin 2)) x (j : ℕ), HasDeterminantExponent π x → ∃ ψ N, IsSumOfCuspidalParameters ψ N {j * x} ∧ IsSymmetricPowerFamily j (famC π) ψ
def J2 : Prop := ∀ n n' (π : Cusp k (Fin n)) (π' : Cusp k (Fin n')) x x', 0 < n → 0 < n' → HasDeterminantExponent π x → HasDeterminantExponent π' x' →
  ∃ ψ, IsSumOfCuspidalParameters ψ (n * n') Set.univ ∧ (∀ v, sup (ψ.fin v) = sup (tenP ((famC π).fin v) ((famC π').fin v))) ∧
    (∀ v, sup ((famC π).fin v) = (famC π).fin v → sup ((famC π').fin v) = (famC π').fin v →
      ψ.fin v = tenP ((famC π).fin v) ((famC π').fin v)) ∧
    ((∀ᶠ v in cofinite, ∀ a ∈ (famC π).fin v, a.2 = x) ∨ (∀ᶠ v in cofinite, ∀ a ∈ (famC π').fin v, a.2 = x') →
      IsSumOfCuspidalParameters ψ (n * n') {x + x'} ∧ AdmissibleField.In.IsTensorFamily₂ (famC π) (famC π') ψ)
variable {k} {K : Type} [Field K] [NumberField K] {n : ℕ}
structure IsRepresentationOfModelCuspForm (rec : LocalCorrespondence.Rec) (σ : k ≃+* K) (ρ : Rep K n) (π' : Cusp k (Fin n)) : Prop where
  cusp : ρ.Cuspidal
  of : ∃ e π, IsAdelicModelComparison e ∧ IsFiniteVectorModuleOf e ρ π ∧ IsConj σ π' π
  ex : ∃ φ : Fam K n, FamPar σ φ (famC π')
  rc : ∀ φ, ρ.Rec rec φ ↔ FamPar σ φ (famC π')
  expo : ∀ x, ρ.HasCentralExponent₃ x ↔ HasDeterminantExponent π' x
  uni : ρ.Unitary ↔ π'.Unitary
  sat : ∀ v a, ρ.HasSatakeParameters v a ↔ (π'.loc (plE σ v)).Sph ∧ satR π' (plE σ v) = a
end defs
def AllL (P : LocalCorrespondence.Rec → ∀ (k : Fld) [NumberField k] (K : Type) [Field K] [NumberField K], (k ≃+* K) → Prop) : Prop :=
  ∀ a ε rec, LocalCorrespondence.IsLocalLanglandsData a ε rec → ForAllNumberFieldModels (P rec)
def AllR (P : LocalCorrespondence.Rec → Prop) : Prop := ∀ a ε rec, LocalCorrespondence.IsLocalLanglandsData a ε rec → P rec
structure AutomorphicHypotheses : Prop where
  sch : SupercuspidalCorrespondenceExists
  parU : RamanujanSelberg.UnramifiedParameterSatakeMatch
  jacB : RamanujanSelberg.JacquetTemperedCasselmanBound
  df : WeilDeligneDictionary.WeilDeligneDictionary₂
  gm : CompletionExtensionClauses
  di : ArchimedeanDictionary
  e0 : E0
  e1 : E1
  e2 : E2
  e3 : E3
  u1 : U1
  up : UpR
  dn : DnR
  of : FiniteVectorModuleTransfer
structure AdmissibleModelClauses : Prop where
  c1 : ∀ (k k' : Fld) [NumberField k] [NumberField k'] (h : k ≤ k'), SolubleTowers.Adm k → SolubleTowers.Adm k' → C1' h
  c6 : ∀ (k k' : Fld) [NumberField k] [NumberField k'] (h : k ≤ k'), SolubleTowers.Adm k → SolubleTowers.Adm k' → C6' h
  c5 : ∀ (k k' : Fld) [NumberField k] [NumberField k'] (h : k ≤ k'), SolubleTowers.Adm k → SolubleTowers.Adm k' → C5' h
  c2 : ∀ (k : Fld) [NumberField k], SolubleTowers.Adm k → C2' k
  c3 : ∀ (k : Fld) [NumberField k], SolubleTowers.Adm k → C3' k
  c4 : ∀ (k : Fld) [NumberField k], SolubleTowers.Adm k → C4' k
  c67 : ∀ (k : Fld) [NumberField k], SolubleTowers.Adm k → RankLeSixOrSevenClause k
  oneF : ∀ (k : Fld) [NumberField k], SolubleTowers.Adm k → ∀ π : UC k, (∃ v, SymmetricPowerDeduction.Loc.IsTemperedParameter₂ ((cuspidalLocalParameters π).fin v)) → TotallyRealAndCMFunctoriality.Tempered π
  oneI : ∀ (k : Fld) [NumberField k], SolubleTowers.Adm k → ∀ π : UC k, (∃ φ, ∀ e ∈ CyclicBaseChange.exI φ (TotallyRealFunctoriality.ofUnitaryCusp π), ∃ m : ℤ, 2 * e = m) → TotallyRealAndCMFunctoriality.Tempered π
def TwJ : Prop := SupercuspidalCorrespondenceExists → WeilDeligneDictionary.ParameterDimensionFormulas → ∀ (k : Fld) [NumberField k], (C4' k → J4 k) ∧ (C2' k → J2 k) ∧
  ∀ (k' : Fld) [NumberField k'] (h : k ≤ k'), (C1' h → J1 h) ∧ (C6' h → J6 h)
def Models : Prop := (∀ (K : Type) [Field K] [NumberField K], ∃ (k : Fld) (_ : NumberField k), Nonempty (k ≃+* K)) ∧
  (∀ (F K : Type) [Field F] [NumberField F] [Field K] [NumberField K] [Algebra F K], ∃ (f k : Fld) (_ : NumberField f)
    (_ : NumberField k) (h : f ≤ k) (s : f ≃+* F) (σ : k ≃+* K), ∀ a : f, σ (incl h a) = algebraMap F K (s a)) ∧
  (ForAllNumberFieldModels fun k _ K _ _ σ => SolubleTowers.Admissible K → SolubleTowers.Adm k) ∧
  (∀ (K : Type) [Field K] [NumberField K], IsTotallyReal K ∨ IsCMField K → SolubleTowers.Admissible K) ∧
  ∀ (F : Type) [Field F] [NumberField F] [IsTotallyReal F] N (ρ : Gal(AlgebraicClosure F/F) →* GL (Fin N) ℂ),
    Continuous ρ → ScalarConj F N ρ → AdmKernel F N ρ
def CuspidalModelLifting : Prop := AllL fun rec k _ K _ _ σ => ∀ n, (∀ ρ : Rep K n, ρ.Cuspidal → ∃ π', IsRepresentationOfModelCuspForm rec σ ρ π') ∧
  (0 < n → ∀ π' : Cusp k (Fin n), ∃ ρ : Rep K n, IsRepresentationOfModelCuspForm rec σ ρ π')
def FormalSumModelLifting : Prop := AllL fun rec k _ K _ _ σ =>
  (∀ ψ' N u, IsSumOfCuspidalParameters ψ' N u → (∃ ψ : Fam K N, FamPar σ ψ ψ') ∧ ∀ ψ : Fam K N, FamPar σ ψ ψ' → Formal rec ψ u) ∧
  (∀ (ψ' : TotallyRealAndCMFunctoriality.Fam k) N u, IsSumOfCuspidalParameters ψ' N u → ∀ v, SymmetricPowerDeduction.Loc.parameterDim (ψ'.fin v) = N) ∧
  ∀ N (ψ : Fam K N) r (m : Fin r → ℕ) (ρ : ∀ i, Rep K (m i)) (π' : ∀ i, Cusp k (Fin (m i))), (∀ i, IsRepresentationOfModelCuspForm rec σ (ρ i) (π' i)) → ψ.Sum rec ρ →
    N = ∑ i, m i ∧ FamPar σ ψ (sumParameterFamily fun i => famC (π' i))
def TLc : Prop := AutomorphicHypotheses → CuspidalModelLifting
def TLs : Prop := AutomorphicHypotheses → CuspidalModelLifting → FormalSumModelLifting
def ForAllAdmissibleFields (P : LocalCorrespondence.Rec → ∀ (F : Type) [Field F] [NumberField F], Prop) : Prop :=
  AllR fun rec => ∀ (F : Type) [Field F] [NumberField F], SolubleTowers.Admissible F → P rec F
def TTr : Prop := AutomorphicHypotheses → AdmissibleModelClauses → TwJ → Models → CuspidalModelLifting → FormalSumModelLifting → ForAllAdmissibleFields fun rec F _ _ =>
  ∀ (K : Type) [Field K] [NumberField K] [Algebra F K], SolubleTowers.Admissible K →
    Induction F rec (Formal rec) K ∧ BaseChange F rec (Formal rec) K
def RamanujanAlmostSquareIntegrableOfBounded : Prop := AutomorphicHypotheses → AllL fun rec k _ K _ _ σ => ∀ n (ρ : Rep K n) π', IsRepresentationOfModelCuspForm rec σ ρ π' → π'.Unitary → IsTemperedFamily (famC π') →
  ρ.Tempered ∧ ∀ φ : Fam K n, FamPar σ φ (famC π') → φ.Tempered
def RamanujanTemperednessOnModel : Prop := AutomorphicHypotheses → AdmissibleModelClauses → CuspidalModelLifting → AllL fun rec k _ K _ _ σ => SolubleTowers.Adm k → ∀ n (ρ : Rep K n) π' (φ : Fam K n), IsRepresentationOfModelCuspForm rec σ ρ π' → π'.Unitary →
  FamPar σ φ (famC π') → ρ.RepTemperedAlmostEverywhere ∨ n ≤ 6 ∨ (n = 7 ∧ ρ.EssSelfDual) ∨ (∃ v, (φ.fin v).IsTemperedParameter) ∨ (∃ τ, HasExponentRealPart (φ.inf τ) 0) ∨ (∃ v C, ∀ w i j, ‖(φ.fin v).ρ w i j‖ ≤ C) ∨
    (∃ v t, (φ.fin v).IsEssentiallyDiscreteParameter t) ∨ (∃ τ b l s, ArchimedeanLanglandsParameter.IsOrderedWeightBasis (n := n) (φ.inf τ) b l s ∧ ∀ i j, ∃ d : ℤ, (s i + l i / 2 - (s j + l j / 2)).re = d) →
  IsTemperedFamily (famC π')
def MonodromyZeroOnModel : Prop := ForAllNumberFieldModels fun k _ K _ _ σ => ∀ v n (V : LocalCorrespondence.WD (lf v) n) φ, FinPar σ v V φ → V.N = 0 → sup φ = φ
def TTs : Prop := MonodromyZeroOnModel → AutomorphicHypotheses → AdmissibleModelClauses → TwJ → Models → CuspidalModelLifting → FormalSumModelLifting → RamanujanAlmostSquareIntegrableOfBounded → RamanujanTemperednessOnModel → ForAllAdmissibleFields fun rec F _ _ =>
  Tensor F rec (Formal rec) ∧ SymPower F rec (Formal rec) ∧ Ramanujan F rec
def TAr : Prop := AutomorphicHypotheses → AdmissibleModelClauses → Models → CuspidalModelLifting → (ForAllAdmissibleFields fun rec F _ _ => StrongArtin F rec (AdmKernel F)) ∧ AllR WellDefined
def TransportAlongModuleIsomorphism : Prop := ∀ (K : Type) [Field K] [NumberField K] (n : ℕ) (V₀ V₁ W V : Submodule ℂ (Fa K n)), IsIrreducibleAdelicSubquotient V₀ V₁ → IsAdelicSubquotientIso V₀ V₁ W V →
  (∀ v (Y : Type) [AddCommGroup Y] [Module ℂ Y] (σ : Representation ℂ (AutomorphicComparison.GLv (Fin n) v) Y), IsSubquotientLocalComponent V₀ V₁ v σ → IsSubquotientLocalComponent W V v σ) ∧
  ∀ w re co, StdAt V₀ V₁ w re co → StdAt W V w re co
def L4Any : Prop := ∀ (K : Type) [Field K] [NumberField K] (r : ℕ) (m : Fin r → ℕ) (π : ∀ i, Cusp K (Fin (m i))) (x : ℝ) V₀ V₁,
  (∀ i, 0 < m i ∧ HasDeterminantExponent (π i) x) → IsIrreducibleAdelicSubquotient V₀ V₁ → (∀ f ∈ V₁, InIndI π f) → ∀ w, InfinitePlaceQuotientCondition π V₀ V₁ w
def IsobaricOfLanglandsQuotient : Prop := AutomorphicHypotheses → Models → CuspidalModelLifting → FormalSumModelLifting → TransportAlongModuleIsomorphism → A2I → AllR fun rec =>
  (LanglandsQuotientFinitePlaces → Isobaric rec fun rec _ _ _ _ => Rep.RecFin rec) ∧
  (LanglandsQuotientConstantRealPart → Isobaric rec fun rec _ _ _ _ => Rep.RecFiniteAndTempered rec) ∧ (LanglandsQuotientAllPlaces → Isobaric rec fun rec _ _ _ _ => Rep.Rec rec) ∧
  (L2I → Rigid rec fun rec _ _ _ _ => Rep.RecFin rec) ∧ (L2I → L4Any → Rigid rec fun rec _ _ _ _ => Rep.Rec rec)
def TUp : Prop := Models → (∀ rec A, Clauses rec A → TotallyRealClauses rec A) ∧ ∀ rec (M : Match), Isobaric rec M →
  Clauses rec (Formal rec) → Clauses rec (Automorphic rec M)
def LocalUniquenessImplication : Prop := E0 → E2 → LocUnique
def ExamplesImplication : Prop := E0 → E1 → E2 → U1 → UpR → DnR → FiniteVectorModuleTransfer → Examples
def MultiplicityOneImplication : Prop := E0 → E1 → E2 → U1 → UpR → DnR → FiniteVectorModuleTransfer → FormLink ∧ MultOne
end AutomorphicRepComparison
