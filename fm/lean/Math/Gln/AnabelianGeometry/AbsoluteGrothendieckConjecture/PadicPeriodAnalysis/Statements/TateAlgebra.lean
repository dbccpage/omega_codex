import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PadicPeriodAnalysis.Defs.TateAlgebra

namespace AbsoluteGrothendieck.PadicPeriodAnalysis.Stmt.TateAlgebraProperties₂

open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs MvPowerSeries

noncomputable section

variable (C' : Type*) [NontriviallyNormedField C'] [IsUltrametricDist C'] (g : ℕ)

def tateGaussNormBasic : Prop :=
  ∀ rh : Fin g → ℝ, (∀ i, 0 < rh i) →
    (∀ f ∈ polyradiusTateAlgebra C' g rh, 0 ≤ polyradiusGaussNorm rh f ∧ (polyradiusGaussNorm rh f = 0 ↔ f = 0)) ∧
    (∀ f ∈ polyradiusTateAlgebra C' g rh, ∀ h ∈ polyradiusTateAlgebra C' g rh,
      polyradiusGaussNorm rh (f + h) ≤ max (polyradiusGaussNorm rh f) (polyradiusGaussNorm rh h)) ∧
    (∀ a : C', polyradiusGaussNorm rh (MvPowerSeries.C a : MvPowerSeries (Fin g) C') = ‖a‖) ∧
    (∀ i, polyradiusGaussNorm rh (MvPowerSeries.X i : MvPowerSeries (Fin g) C') = rh i)

def tateGaussNormMul : Prop :=
  ∀ rh : Fin g → ℝ, (∀ i, 0 < rh i) →
    ∀ f ∈ polyradiusTateAlgebra C' g rh, ∀ h ∈ polyradiusTateAlgebra C' g rh,
      polyradiusGaussNorm rh (f * h) = polyradiusGaussNorm rh f * polyradiusGaussNorm rh h

def tateGaussAbsoluteValue : Prop :=
  ∀ rh : Fin g → ℝ, (∀ i, 0 < rh i) →
    IsDomain (polyradiusTateAlgebra C' g rh) ∧
    ∃ v : AbsoluteValue (FractionRing (polyradiusTateAlgebra C' g rh)) ℝ,
      IsNonarchimedean (v : FractionRing (polyradiusTateAlgebra C' g rh) → ℝ) ∧
      ∀ f : polyradiusTateAlgebra C' g rh,
        v (algebraMap (polyradiusTateAlgebra C' g rh) (FractionRing (polyradiusTateAlgebra C' g rh)) f) =
          polyradiusGaussNorm rh (f : MvPowerSeries (Fin g) C')

def tateDerivBound : Prop :=
  ∀ rh : Fin g → ℝ, (∀ i, 0 < rh i) →
    ∀ i, ∀ f ∈ polyradiusTateAlgebra C' g rh,
      powerSeriesPartialDeriv i f ∈ polyradiusTateAlgebra C' g rh ∧ polyradiusGaussNorm rh (powerSeriesPartialDeriv i f) ≤ polyradiusGaussNorm rh f / rh i

def gaussFieldDerivationExtension : Prop :=
  ∀ rh : Fin g → ℝ, (∀ i, 0 < rh i) →
    ∃ v : AbsoluteValue (FractionRing (polyradiusTateAlgebra C' g rh)) ℝ,
      IsNonarchimedean (v : FractionRing (polyradiusTateAlgebra C' g rh) → ℝ) ∧
      (∀ f : polyradiusTateAlgebra C' g rh,
        v (algebraMap (polyradiusTateAlgebra C' g rh) (FractionRing (polyradiusTateAlgebra C' g rh)) f) =
          polyradiusGaussNorm rh (f : MvPowerSeries (Fin g) C')) ∧
      ∀ i, ∃ D : FractionRing (polyradiusTateAlgebra C' g rh) →+ FractionRing (polyradiusTateAlgebra C' g rh),
        (∀ z w, D (z * w) = D z * w + z * D w) ∧
        (∀ f : polyradiusTateAlgebra C' g rh, ∀ hf : powerSeriesPartialDeriv i (f : MvPowerSeries (Fin g) C') ∈ polyradiusTateAlgebra C' g rh,
          D (algebraMap (polyradiusTateAlgebra C' g rh) (FractionRing (polyradiusTateAlgebra C' g rh)) f) =
            algebraMap (polyradiusTateAlgebra C' g rh) (FractionRing (polyradiusTateAlgebra C' g rh)) ⟨_, hf⟩) ∧
        ∀ z, v (D z) ≤ v z / rh i

def tateVectorFieldBound : Prop :=
  ∀ gc : Fin g → MvPowerSeries (Fin g) C', (∀ i I, ‖coeff I (gc i)‖ ≤ 1) →
  ∀ rh : Fin g → ℝ, (∀ i, 0 < rh i ∧ rh i < 1) →
    ∀ f ∈ polyradiusTateAlgebra C' g rh, vectorFieldDerivation gc f ∈ polyradiusTateAlgebra C' g rh ∧
      ∀ c : ℝ, 0 ≤ c → (∀ i, 1 / rh i ≤ c) → polyradiusGaussNorm rh (vectorFieldDerivation gc f) ≤ c * polyradiusGaussNorm rh f

def tateRestrictionBound : Prop :=
  ∀ rh rh' : Fin g → ℝ, (∀ i, 0 < rh' i) → (∀ i, rh' i ≤ rh i) →
    polyradiusTateAlgebra C' g rh ≤ polyradiusTateAlgebra C' g rh' ∧
    ∀ f ∈ polyradiusTateAlgebra C' g rh, polyradiusGaussNorm rh' f ≤ polyradiusGaussNorm rh f

def openPolydiscDerivStable : Prop :=
  ∀ i, ∀ f ∈ openPolydiscFunctions C' g, powerSeriesPartialDeriv i f ∈ openPolydiscFunctions C' g

def tateAlgebraOneVarPrincipalIdealDomain (F₁ : Type*) [NontriviallyNormedField F₁] [IsUltrametricDist F₁]
    [CompleteSpace F₁] : Prop :=
  IsDomain (tateAlgebraEqualRadius F₁ 1 1) ∧ IsPrincipalIdealRing (tateAlgebraEqualRadius F₁ 1 1)

def tateAlgebraProperties : Prop :=
  tateGaussNormBasic C' g ∧ tateGaussNormMul C' g ∧ tateGaussAbsoluteValue C' g ∧ tateDerivBound C' g ∧
    gaussFieldDerivationExtension C' g ∧ tateVectorFieldBound C' g ∧ tateRestrictionBound C' g ∧ openPolydiscDerivStable C' g

end

end AbsoluteGrothendieck.PadicPeriodAnalysis.Stmt.TateAlgebraProperties₂
