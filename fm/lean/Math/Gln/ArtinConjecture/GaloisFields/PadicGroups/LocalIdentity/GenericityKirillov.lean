import Gln.ArtinConjecture.GaloisFields.PadicGroups.CompactInduction.MackeyCoefficient
import Gln.ArtinConjecture.GaloisFields.RealGroups.ArchimedeanTestFunction.Steps
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory Matrix Filter
open scoped Classical ComplexConjugate Topology
noncomputable section
namespace ArtinGalois.EllipticWhittakerLocal
open LocalCorrespondence LocalCorrespondence.LF
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace

def GelfandKazhdanSupercuspidalGeneric : Prop := ∀ (x : LocalCorrespondence.LF) (n : ℕ) (σ : LocalCorrespondence.Irr x n), 1 ≤ n → σ.SC → σ.Generic
def KirillovContainsCompactSupport : Prop := ∀ (x : LocalCorrespondence.LF) (D : LocalCorrespondence.Ms x) (m : ℕ) (σ : LocalCorrespondence.Irr x (m + 1)), σ.Generic →
  ∀ f : x.G m → (Fin m → x.K) → ℂ,
    (∃ (C : Finset (x.G m)), ∀ h c, f h c ≠ 0 → ∃ u ∈ C, ∃ v : x.G m, (v.val.BlockTriangular id ∧ ∀ i, v.val i i = 1) ∧
      h = v * u) →
    (∀ h c (v : x.G m), (v.val.BlockTriangular id ∧ ∀ i, v.val i i = 1) →
      f (v * h) (v.val.mulVec c) = (D.ψ (∑ i : Fin m, ∑ j : Fin m, if i.val + 1 = j.val then v.val i j else 0) : ℂ) * f h c) →
    ∃ W ∈ σ.Wh D.ψ, ∀ h c, LocalCorrespondence.ev W (mirabolicMatrix h.val c) = f h c

def EpsilonConductorOfMackey : Prop := RankinSelbergFunctionalEquationOddRank → WhittakerOrbitalStep → WhittakerFunctionalUnique → EllipticLevelIsSupercuspidal → LocalCorrespondence.LocalDataNonempty → EllipticIsCompactInduction → MackeyDiagonalEigenvector → EllipticEpsilonConductor
def InducingCharacterOfEpsilon : Prop := LocalCorrespondence.LocalDataNonempty → EllipticLevelIsSupercuspidal → GelfandKazhdanSupercuspidalGeneric → EllipticEpsilonConductor → InducingCharacterRegular
def FormalDegreeOfGenericity : Prop := OnlyCenterCompactIntertwines → EllipticLevelIsSupercuspidal → WhittakerFunctionalUnique → SupercuspidalWhittakerMirabolicSupport → GelfandKazhdanSupercuspidalGeneric → KirillovContainsCompactSupport → DeepFormalDegreeBound
def DeepAsm2 : Prop := LocalCorrespondence.LocalDataNonempty → EllipticIsCompactInduction → CliffordInducingTypeDimensionBound → DeepMatrixCoefficient → DeepFormalDegreeBound → DeepDataC

def WhittakerNonvanishingLargeWeightGap : Prop := ∀ N : ℕ, 0 < N → ∃ κ₀ : ℕ, ∀ (l : Fin N → ℤ) (κ : ℕ) (v Φ : Matrix (Fin N) (Fin N) ℂ → ℂ),
  κ₀ ≤ κ → 1 ≤ κ → (∀ i j : Fin N, i < j → (κ : ℤ) ≤ l j - l i) → IsInPrincipalSeries l v →
  IsUnitaryGroupFinite v → ContDiffOn ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) v {g | IsUnit g.det} → (∀ g, ‖g.det‖ = 1 → v g = ArtinGalois.KA.vec l g) →
  ∀ μ : Measure (Matrix.orthogonalGroup (Fin N) ℝ), IsProbabilityMeasure μ → μ.IsMulRightInvariant → PhiOf μ v Φ →
  ∀ ψ : AddChar ℂ Circle, Continuous ψ → ψ ≠ 1 → (∀ x : ℝ, ψ (x : ℂ) = 1) →
    ∃ a : Matrix (Fin N) (Fin N) ℂ, IsUnit a.det ∧ WPhiInf ψ (fun s => Φ (a⁻¹ * s * a.map conj)) ≠ 0
def LargeGapWhittakerNonvanishingOfInputs : Prop := ArtinGalois.KA.IncreasingWeightHaarBound → OrthogonalPeriodWellDefined → WhittakerNonvanishingLargeWeightGap
def L2asm2 : Prop := OrthogonalPeriodWellDefined → WhittakerNonvanishingLargeWeightGap → OrthogonalPeriodDerivativeDecay → PrincipalSeriesTestVectorExists → ArchimedeanTestFunctionWeak
end ArtinGalois.EllipticWhittakerLocal
