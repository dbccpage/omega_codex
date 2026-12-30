import Gln.Functoriality.Statements.Statements.AutomorphicRepresentations.FormalSumStatements
import Gln.Functoriality.Statements.Statements.AutomorphicRepresentations.CuspidalTransfers
open NumberField IsDedekindDomain Matrix Complex Filter
open scoped Classical
set_option linter.unusedVariables false
noncomputable section
namespace AutomorphicRepComparison
open AutomorphicRepresentationsGL hiding IsCusp SCusp blk Langlands
open AutomorphicRepresentation hiding rt HasVanishingConstantTerms
open RamanujanSelberg (Pl)
open CharactersWithLocalConditions (Fld)
open WeilDeligneDictionary (ForAllNumberFieldModels)
open AdmissibleField.In (IndFin ResFin)
open SymmetricPowerDeduction.Loc (tenP Unr sat)
def IsSatakeFrobeniusEigenvalueFamily {k : Fld} [NumberField k] {K : Type} [Field K] [NumberField K] (σ : k ≃+* K) (φ : TotallyRealAndCMFunctoriality.Fam k) (b : Pl K → Multiset ℂ) : Prop :=
  ∀ᶠ v in cofinite, Unr (φ.fin (plE σ v)) ∧ sat (φ.fin (plE σ v)) = b v
def SatakeInductionBaseChange : Prop := WeilDeligneDictionary.ForAllExtensionModels fun f k _ _ F K _ _ _ _ _ h s σ =>
  (∀ (φ : TotallyRealAndCMFunctoriality.Fam k) (ψ : TotallyRealAndCMFunctoriality.Fam f) b, IndFin h φ ψ → IsSatakeFrobeniusEigenvalueFamily σ φ b → IsSatakeFrobeniusEigenvalueFamily s ψ (TransferCuspidality.automorphicInductionSatake F b)) ∧
  ∀ (φ : TotallyRealAndCMFunctoriality.Fam f) (ψ : TotallyRealAndCMFunctoriality.Fam k) a, ResFin h φ ψ → IsSatakeFrobeniusEigenvalueFamily s φ a → IsSatakeFrobeniusEigenvalueFamily σ ψ (TransferCuspidality.bc K a)
def SatakeTensorSymmetricPower : Prop := SupercuspidalCorrespondenceExists → ForAllNumberFieldModels fun k _ K _ _ σ =>
  (∀ (φ φ' ψ : TotallyRealAndCMFunctoriality.Fam k) a a', (∀ v, ψ.fin v = tenP (φ.fin v) (φ'.fin v)) → IsSatakeFrobeniusEigenvalueFamily σ φ a → IsSatakeFrobeniusEigenvalueFamily σ φ' a' → IsSatakeFrobeniusEigenvalueFamily σ ψ (TransferCuspidality.tensorSatake a a')) ∧
  ∀ j (φ ψ : TotallyRealAndCMFunctoriality.Fam k) α β, IsSymmetricPowerFamily j φ ψ → IsSatakeFrobeniusEigenvalueFamily σ φ (TransferCuspidality.two α β) → IsSatakeFrobeniusEigenvalueFamily σ ψ (TransferCuspidality.sym α β j)
def UnitarySumCuspidalIffFamily : Prop := AllL fun rec k _ K _ _ σ =>
  (∀ n (ρ : Rep K n) π' b, IsRepresentationOfModelCuspForm rec σ ρ π' → π'.Unitary → (ρ.HasSatakeFamily b ↔ IsSatakeFrobeniusEigenvalueFamily σ (famC π') b)) ∧
  ∀ (ψ : TotallyRealAndCMFunctoriality.Fam k) N b, IsSumOfCuspidalParameters ψ N {0} → IsSatakeFrobeniusEigenvalueFamily σ ψ b → TransferCuspidality.Aut b ∧
    (TransferCuspidality.IsCuspidalFamily b → ∃ π' : Cusp k (Fin N), 0 < N ∧ π'.Unitary ∧ famC π' = ψ)
def TCm : Prop := AutomorphicHypotheses → CuspidalModelLifting → FormLink → TransferCuspidality.JacquetShalikaCuspidalityCriterion → UnitarySumCuspidalIffFamily ∧ FamLink ∧ PoleCriterion
def TransferCuspidalIff : Prop := ForAllAdmissibleFields fun rec F _ _ =>
  (∀ (π : Rep F 2) α β k, π.IsUnitaryCuspidalWithSatake (TransferCuspidality.two α β) → (SymCusp rec π k ↔ TransferCuspidality.IsCuspidalFamily (TransferCuspidality.sym α β k))) ∧
  (∀ n n' (π : Rep F n) (π' : Rep F n') a a', π.IsUnitaryCuspidalWithSatake a → π'.IsUnitaryCuspidalWithSatake a' → n' ≤ 6 ∨ π'.RepTemperedAlmostEverywhere →
    (TensorTransferCuspidal rec π π' ↔ TransferCuspidality.IsCuspidalFamily (TransferCuspidality.tensorSatake a a'))) ∧
  ∀ (K : Type) [Field K] [NumberField K] [Algebra F K], SolubleTowers.Admissible K →
    (∀ n (π : Rep F n) a, π.IsUnitaryCuspidalWithSatake a → TransferCuspidality.Aut (TransferCuspidality.bc K a) ∧ (BaseChangeTransferCuspidal rec K π ↔ TransferCuspidality.IsCuspidalFamily (TransferCuspidality.bc K a))) ∧
    ∀ n (π : Rep K n) b, π.IsUnitaryCuspidalWithSatake b → TransferCuspidality.Aut (TransferCuspidality.automorphicInductionSatake F b) ∧ (InductionTransferCuspidal F rec π ↔ TransferCuspidality.IsCuspidalFamily (TransferCuspidality.automorphicInductionSatake F b))
def TCi : Prop := AutomorphicHypotheses → AdmissibleModelClauses → TwJ → Models → CuspidalModelLifting → FormalSumModelLifting → RamanujanTemperednessOnModel → SatakeInductionBaseChange → SatakeTensorSymmetricPower → UnitarySumCuspidalIffFamily → FamLink → RelUnique → TransferCuspidalIff
def TCu : Prop := FormLink → FamLink → PoleCriterion → TransferCuspidalIff → TransferCuspidality.SymCrit → TransferCuspidality.TemperedTensorCuspCriterion → TransferCuspidality.RamakrishnanWangTensorCuspCriterion → TransferCuspidality.TransferCuspidalityCriteria → TransferCuspidality.BaseChangeInductionCriteria → CuspidalityCriterion
def LocalInductionUnique : Prop := ∀ (x : LocalCorrespondence.LF) (ι : Type) [Fintype ι] (y : ι → LocalCorrespondence.LF) (e : ∀ i, LocalCorrespondence.Ext x (y i)) m n (V V' : ∀ i, LocalCorrespondence.WD (y i) m)
  (U U' : LocalCorrespondence.WD x n), (∀ i, (V i).Iso (V' i)) → LocalCorrespondence.WD.IsInd e V U → LocalCorrespondence.WD.IsInd e V' U' → U.Iso U'
def ImEx : Prop := ∀ (x y : LocalCorrespondence.LF) (e : LocalCorrespondence.Ext x y) w', ∃ w, e.Im w' w
def TRu : Prop := WeilDeligneDictionary.CompletionExtensionExistence → LocalInductionUnique → ImEx → RelUnique
end AutomorphicRepComparison
