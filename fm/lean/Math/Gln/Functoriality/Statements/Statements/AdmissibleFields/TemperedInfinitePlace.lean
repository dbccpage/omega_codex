import Gln.Functoriality.Statements.Statements.AdmissibleFields.Temperedness
open NumberField IsDedekindDomain Filter
open scoped Classical
set_option linter.unusedVariables false
noncomputable section
namespace AdmissibleField.In
open AutomorphicRepresentationsGL hiding WBC
open CharactersWithLocalConditions AutomorphyLiftingStatement WeilDeligneTheory SymmetricPowerDeduction.Loc AutomorphicTensorProduct BaseChangeAndInduction
open TotallyRealAndCMFunctoriality (Fam cuspidalLocalParameters isobaricLocalParameters IsSymPowerFinitePlace IsSymPowerRealPlace)
open TotallyRealFunctoriality (realParameterOfSum coI ofUnitaryCusp)
open CyclicBaseChange (ExponentBoundAE exI projectionDatum)
open BaseChangeAndInduction.UnitarityOfLifts (yy)
structure BaseFieldArchimedeanResults : Prop where
  topI : CyclicBaseChange.InfinitePlaceExponentBound
  zero : CyclicBaseChange.ZeroOrderAtHalf
  mir : CyclicBaseChange.ZeroMirrorImageOrder
  nonvanishingEvenCM₂ : CyclicBaseChange.NonvanishingEvenCM
def ComplexExponentBound : Prop := AdA fun K _ => ∀ (π : CF K) (δ : ℝ), π.f.Unitary → ExponentBoundAE {π} δ → ∀ w, ∀ a ∈ π.f.parC w, |a.2.re| ≤ δ
def ArchimedeanDominanceWithoutBound : Prop := TensorProductLocalParameters.ForallBaseFields fun k _ _ => ∀ (π ρ : CF k) (B : AutomorphicTensorProduct.Isob k) (w : CP k) (c : ℤ × ℂ), π.f.Unitary → ρ.f.Unitary →
  IsWeakTensorProduct₂ {π} {ρ} B → (∀ w, (∀ x ∈ π.f.parC w, |x.2.re| ≤ 1 / 4) ∧ ∀ y ∈ ρ.f.parC w, |y.2.re| ≤ 1 / 4) →
  (∀ σ ∈ B, |yy σ| ≤ 1 / 4) → c.2.re = -1 / 2 → projectionDatum (π.f.parC w) (ρ.f.parC w) c ≤ (coI B w).count c
def ArchimedeanDominanceAdmissible : Prop := AdA fun K _ => IsTotallyComplex K → ∀ (π ρ : CF K) (B : AutomorphicTensorProduct.Isob K) (w : CP K) (c : ℤ × ℂ), π.f.Unitary → ρ.f.Unitary →
  IsWeakTensorProduct₂ {π} {ρ} B → ExponentBoundAE {π} (1 / 4) → ExponentBoundAE {ρ} (1 / 4) → c.2.re = -1 / 2 → projectionDatum (π.f.parC w) (ρ.f.parC w) c ≤ (coI B w).count c
def NotAllExponentsQuarter : Prop := AdA fun K _ => IsTotallyComplex K → ∀ (ρ : CF K) (φ : K →+* ℂ), ρ.f.Unitary →
  ¬ ∀ e ∈ exI φ ρ, ∃ m : ℤ, e = 1 / 4 + m / 2
def TensorExactOfMonodromyZero : Prop := AdA fun K _ => ∀ π₁ π₂ : UC K, ∃ S : TotallyRealAndCMFunctoriality.FormalIsobaricSum K, TotallyRealAndCMFunctoriality.rank S = π₁.1.1 * π₂.1.1 ∧
  (∀ v, sup ((isobaricLocalParameters S).fin v) = sup (tenP ((cuspidalLocalParameters π₁).fin v) ((cuspidalLocalParameters π₂).fin v))) ∧
  (∀ v, sup ((cuspidalLocalParameters π₁).fin v) = (cuspidalLocalParameters π₁).fin v → sup ((cuspidalLocalParameters π₂).fin v) = (cuspidalLocalParameters π₂).fin v →
    (isobaricLocalParameters S).fin v = tenP ((cuspidalLocalParameters π₁).fin v) ((cuspidalLocalParameters π₂).fin v)) ∧
  (TotallyRealAndCMFunctoriality.IsTemperedAlmostEverywhere π₁ ∨ TotallyRealAndCMFunctoriality.IsTemperedAlmostEverywhere π₂ → TotallyRealAndCMFunctoriality.Unitary S ∧ IsTensorFamily₂ (cuspidalLocalParameters π₁) (cuspidalLocalParameters π₂) (isobaricLocalParameters S))
end AdmissibleField.In
