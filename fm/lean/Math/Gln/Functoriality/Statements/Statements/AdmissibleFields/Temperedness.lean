import Gln.Functoriality.Statements.Statements.AdmissibleFields.TensorDominance
import Gln.Functoriality.SmallRank.AutomorphicForms.RamanujanGL6GL7.CuspFormStatement
import Gln.Functoriality.SmallRank.LFunctions.ArchimedeanRankinSelberg.ThreeCircles
open NumberField IsDedekindDomain Filter
open scoped Classical
set_option linter.unusedVariables false
noncomputable section
namespace AdmissibleField.In
open AutomorphicRepresentationsGL hiding WBC
open CharactersWithLocalConditions AutomorphyLiftingStatement WeilDeligneTheory SymmetricPowerDeduction.Loc AutomorphicTensorProduct BaseChangeAndInduction
open TotallyRealAndCMFunctoriality (Fam cuspidalLocalParameters isobaricLocalParameters IsSymPowerFinitePlace IsSymPowerRealPlace)
open TotallyRealFunctoriality (realParameterOfSum coI ofUnitaryCusp)
open CyclicBaseChange (Inv Cong ExponentBoundAE Bd exF exI HasQuarterExponents)
open CyclicBaseChange.SymSquareTwistedExteriorOrders (GoodPlacesWithTensor)
open BaseChangeAndInduction.UnitarityOfLifts (yy U)
def AllG (P : ∀ (k : Fld) [NumberField k], (AutomorphicTensorProduct.Isob k → AutomorphicTensorProduct.Pl k → Prop) → Prop) : Prop :=
  ∀ (k : Fld) [NumberField k] (g : AutomorphicTensorProduct.Isob k → AutomorphicTensorProduct.Pl k → Prop), GoodPlacesWithTensor g → P k g
def LargestExponentGoodPlaces₂ : Prop := AllG fun k _ g => ∀ X : AutomorphicTensorProduct.Isob k, AutomorphicTensorProduct.Unit X → X ≠ 0 → ∃ δ : ℝ, 0 ≤ δ ∧ δ < 1 / 2 ∧ ∀ v, g X v → CMBaseChange.Top X v δ
def ClassPowersGoodPlaces : Prop := AllG fun k _ g => ∀ (𝒞 : CF k → Prop) (η : ℝ) (π : CF k), 0 ≤ η → (∀ ρ, 𝒞 ρ → ρ.f.Unitary) → 𝒞 π →
  (∀ ρ B, 𝒞 ρ → IsWeakTensorProduct₂ {π} {ρ} B → ∀ σ ∈ B, 𝒞 (U σ) ∧ |yy σ| ≤ η) → ∀ v, g {π} v → Bd {π} v η
def CongruenceClassTemperedness : Prop := AllG fun k _ g => ∀ ex : CF k → Multiset ℝ, Inv ex → ∀ π : CF k, π.f.Unitary →
  (Cong 1 (ex π) → CMBaseChange.IsTemperedAlmostEverywhere₃ {π}) ∧ (Cong (1 / 2) (ex π) → ExponentBoundAE {π} (1 / 4))
def HasGoodPlaces₂ : Prop := AdA fun K _ => ∃ g : AutomorphicTensorProduct.Isob K → AutomorphicTensorProduct.Pl K → Prop, GoodPlacesWithTensor g
def FiniteExponentInvariant : Prop := AdA fun K _ => ∀ v : AutomorphicTensorProduct.Pl K, Inv (exF v)
def ArchimedeanExponentInvariant : Prop := ∀ (k : Fld) [NumberField k] [IsTotallyComplex k] (φ : k →+* ℂ), Inv (exI φ)
def NoTypeOneAtFinitePlace : Prop := AdA fun K _ => ∀ (ρ : CF K) (v : AutomorphicTensorProduct.Pl K), ρ.f.Unitary → ¬ HasQuarterExponents v ρ
def TemperedOfOneFinitePlace : Prop := AdA fun K _ => ∀ π : UC K, (∃ v, IsTemperedParameter₂ ((cuspidalLocalParameters π).fin v)) → TotallyRealAndCMFunctoriality.Tempered π
def TemperedOfHalfIntegralExponents : Prop := AdA fun K _ => ∀ π : UC K, (∃ φ, ∀ e ∈ exI φ (ofUnitaryCusp π), ∃ m : ℤ, 2 * e = m) → TotallyRealAndCMFunctoriality.Tempered π
end AdmissibleField.In
