import Mathlib
import Gln.AnabelianGeometry.Foundations.GaloisRepresentations.WithLevel.Defs
import Gln.AnabelianGeometry.Foundations.AutomorphicForms.WhittakerZetaSums.NormalisedSums
import Gln.AnabelianGeometry.Foundations.AutomorphicForms.AdditiveCharacterCongruences.Statement
import Gln.AnabelianGeometry.Foundations.Algebra.MultiplicativeMaps.FiniteDegreeStatement

noncomputable section

open scoped Classical

namespace PadicSections
namespace G
namespace PuncturedLineFrobeniusOrbits

variable {l : ℕ} [Fact l.Prime] {ka K : Type} [Field ka] [Field K] [Algebra ka K]

def RelAt (d : FunctionFieldLFunctionRoots.AD l ka K) (ga : Matrix (Fin 2) (Fin 2) K) (D : B.HDiv ka K)
    (ξ : B.HPlace ka K → K) (D' : B.HDiv ka K) (ξ' : B.HPlace ka K → K) (V : B.HPlace ka K) :
    Prop :=
  ∃ c : Kˣ, FunctionFieldLFunctionRoots.IsIntegralUnitDetAtPlace V ((c : K) • (FunctionFieldLFunctionRoots.ballTriangularMatrixInv d D' ξ' V * ga * FunctionFieldLFunctionRoots.ballTriangularMatrix d D ξ V))

def LevelPlaceRelation (d : AutomorphicLevelData l ka K) (ga : Matrix (Fin 2) (Fin 2) K) (D : B.HDiv ka K)
    (ξ : B.HPlace ka K → K) (D' : B.HDiv ka K) (ξ' : B.HPlace ka K → K) : Prop :=
  ∀ V : B.HPlace ka K, (V ∉ d.S → RelAt d.toAD ga D ξ D' ξ' V) ∧
    (V ∈ d.S →
      (RelAt d.toAD ga D ξ D' ξ' V ∧
          RelAt d.toAD ga (D + Finsupp.single V 1) ξ (D' + Finsupp.single V 1) ξ' V) ∨
        (RelAt d.toAD ga D ξ (D' + Finsupp.single V 1) ξ' V ∧
          RelAt d.toAD ga (D + Finsupp.single V 1) ξ D' ξ' V))

def InvariantUpToSignLevel (d : AutomorphicLevelData l ka K) : Prop :=
  ∀ (ga : Matrix (Fin 2) (Fin 2) K) (D D' : B.HDiv ka K) (ξ ξ' : B.HPlace ka K → K),
    ga.det ≠ 0 → ξ ∈ PadicSections.K.RepartitionSpace ka K → ξ' ∈ PadicSections.K.RepartitionSpace ka K → LevelPlaceRelation d ga D ξ D' ξ' →
      FunctionFieldLFunctionRoots.WhittakerSum d.toAD D ξ = FunctionFieldLFunctionRoots.WhittakerSum d.toAD D' ξ' ∨ FunctionFieldLFunctionRoots.WhittakerSum d.toAD D ξ = -FunctionFieldLFunctionRoots.WhittakerSum d.toAD D' ξ'

def levelPlacesOffSupport (d : AutomorphicLevelData l ka K) (M : B.HDiv ka K) : Finset (B.HPlace ka K) :=
  d.S.filter fun V => M V = 0

def IdeleReflectionRelation (d : AutomorphicLevelData l ka K) : Prop :=
  (∀ (D Dx : B.HDiv ka K) (x : FunctionFieldLFunctionRoots.Ide ka K), FunctionFieldLFunctionRoots.IsIdDiv x Dx → 0 ≤ -Dx - D →
      LevelPlaceRelation d FunctionFieldLFunctionRoots.swapMatrix₅ D (FunctionFieldLFunctionRoots.ideleComponentFamily x) (Dx - (-Dx - D) - FunctionFieldLFunctionRoots.fD (levelPlacesOffSupport d (-Dx - D)))
        (FunctionFieldLFunctionRoots.ideleComponentFamily (FunctionFieldLFunctionRoots.piE d.pi (FunctionFieldLFunctionRoots.fD (levelPlacesOffSupport d (-Dx - D))) * x⁻¹))) ∧
    ∀ (D : B.HDiv ka K), ∀ ξ ∈ PadicSections.K.RepartitionSpace ka K, ∃ (x : FunctionFieldLFunctionRoots.Ide ka K) (Dx : B.HDiv ka K),
      FunctionFieldLFunctionRoots.IsIdDiv x Dx ∧ 0 ≤ -Dx - D ∧ ξ - FunctionFieldLFunctionRoots.ideleComponentFamily x ∈ PadicSections.K.RrA D

def SquarefreeReflectionFormula (d : AutomorphicLevelData l ka K) : Prop :=
  ∀ (D Dx : B.HDiv ka K) (x : FunctionFieldLFunctionRoots.Ide ka K), FunctionFieldLFunctionRoots.IsIdDiv x Dx → 0 ≤ -Dx - D →
    (∀ V, (-Dx - D) V ≤ 1) → (-Dx - D) d.x0 = 0 →
      FunctionFieldLFunctionRoots.WhittakerSum d.toAD D (FunctionFieldLFunctionRoots.ideleComponentFamily x) =
        (∏ v ∈ levelPlacesOffSupport d (-Dx - D), -(d.la (Finsupp.single v 1))) *
          FunctionFieldLFunctionRoots.WhittakerSum d.toAD (Dx - (-Dx - D) - FunctionFieldLFunctionRoots.fD (levelPlacesOffSupport d (-Dx - D)))
            (FunctionFieldLFunctionRoots.ideleComponentFamily (FunctionFieldLFunctionRoots.piE d.pi (FunctionFieldLFunctionRoots.fD (levelPlacesOffSupport d (-Dx - D))) * x⁻¹))

def TriangularInvarianceWithLevel : Prop := ∀ (l : ℕ) [Fact l.Prime] (ka K : Type) [Field ka] [Field K] [Algebra ka K]
  (d : AutomorphicLevelData l ka K), d.IsAdmissibleAutomorphicLevelData → FunctionFieldLFunctionRoots.A0P d.toAD
def USv : Prop := ∀ (l : ℕ) [Fact l.Prime] (ka K : Type) [Field ka] [Field K] [Algebra ka K]
  (d : AutomorphicLevelData l ka K), d.IsAdmissibleAutomorphicLevelData → FunctionFieldLFunctionRoots.SvP d.toAD
def AllIdeleReflectionRelation : Prop := ∀ (l : ℕ) [Fact l.Prime] (ka K : Type) [Field ka] [Field K] [Algebra ka K]
  (d : AutomorphicLevelData l ka K), d.IsAdmissibleAutomorphicLevelData → IdeleReflectionRelation d
def AllSquarefreeReflectionFormula : Prop := ∀ (l : ℕ) [Fact l.Prime] (ka K : Type) [Field ka] [Field K] [Algebra ka K]
  (d : AutomorphicLevelData l ka K), d.IsAdmissibleAutomorphicLevelData → SquarefreeReflectionFormula d
def SignInvarianceWithLevel : Prop := ∀ (l : ℕ) [Fact l.Prime] (ka K : Type) [Field ka] [Field K] [Algebra ka K]
  (d : AutomorphicLevelData l ka K), d.IsAdmissibleAutomorphicLevelData → FunctionFieldLFunctionRoots.A0P d.toAD → IdeleReflectionRelation d → SquarefreeReflectionFormula d → FunctionFieldLFunctionRoots.SvP d.toAD → InvariantUpToSignLevel d
def FiniteValuesWithLevel : Prop := ∀ (l : ℕ) [Fact l.Prime] (ka K : Type) [Field ka] [Field K] [Algebra ka K]
  (d : AutomorphicLevelData l ka K), d.IsAdmissibleAutomorphicLevelData → InvariantUpToSignLevel d → FunctionFieldLFunctionRoots.PhFin d.toAD
def InversionWithLevel : Prop := ∀ (l : ℕ) [Fact l.Prime] (ka K : Type) [Field ka] [Field K] [Algebra ka K]
  (d : AutomorphicLevelData l ka K), d.IsAdmissibleAutomorphicLevelData → FunctionFieldLFunctionRoots.WhittakerInversionFormula d.toAD
def LevelValuationBound₂ : Prop := ∀ (l : ℕ) [Fact l.Prime] (ka K : Type) [Field ka] [Field K] [Algebra ka K]
  (d : AutomorphicLevelData l ka K), d.IsAdmissibleAutomorphicLevelData → FunctionFieldLFunctionRoots.PhFin d.toAD → FunctionFieldLFunctionRoots.WhittakerInversionFormula d.toAD → FunctionFieldLFunctionRoots.CoeffBoundedInLargeDegree d.toAD
def LevelDifferenceVanishing : Prop := FunctionFieldLFunctionRoots.DiffChar → FunctionFieldLFunctionRoots.DiffLin → ∀ (l : ℕ) [Fact l.Prime] (ka K : Type)
  [Field ka] [Field K] [Algebra ka K] (d : AutomorphicLevelData l ka K), d.IsAdmissibleAutomorphicLevelData → FunctionFieldLFunctionRoots.PhFin d.toAD →
    FunctionFieldLFunctionRoots.WhittakerInversionFormula d.toAD → FunctionFieldLFunctionRoots.IteratedDifferencesOfPowersSmall d.toAD
def LevelIntegrality : Prop := ∀ (l : ℕ) [Fact l.Prime] (ka K : Type) [Field ka] [Field K] [Algebra ka K]
  (d : AutomorphicLevelData l ka K), d.IsAdmissibleAutomorphicLevelData → FunctionFieldLFunctionRoots.CoeffBoundedInLargeDegree d.toAD → FunctionFieldLFunctionRoots.CoeffIntegralOnEffectiveDivisors d.toAD
def LevelCongruences : Prop := ∀ (l : ℕ) [Fact l.Prime] (ka K : Type) [Field ka] [Field K] [Algebra ka K]
  (d : AutomorphicLevelData l ka K), d.IsAdmissibleAutomorphicLevelData → FunctionFieldLFunctionRoots.CoeffIntegralOnEffectiveDivisors d.toAD → FunctionFieldLFunctionRoots.A5Cong d.toAD
def LevelDifferenceSum : Prop := FunctionFieldLFunctionRoots.DiffSum → ∀ (l : ℕ) [Fact l.Prime] (ka K : Type) [Field ka] [Field K]
  [Algebra ka K] (d : AutomorphicLevelData l ka K), d.IsAdmissibleAutomorphicLevelData → FunctionFieldLFunctionRoots.PhFin d.toAD → FunctionFieldLFunctionRoots.WhittakerInversionFormula d.toAD →
    FunctionFieldLFunctionRoots.CoeffIntegralOnEffectiveDivisors d.toAD → FunctionFieldLFunctionRoots.A5Cong d.toAD → FunctionFieldLFunctionRoots.IteratedDifferencesOfPowersSmall d.toAD →
    d.v (d.la (Finsupp.single d.x0 1)) = 1 →
      {x : B.HPlace ka K | d.v (d.la (Finsupp.single x 1)) ≠ 1}.Finite
def DivisorProductWithLevel : Prop := MultiplicativeFiniteDegreeProd → FunctionFieldLFunctionRoots.DiffSum → ∀ (l : ℕ) [Fact l.Prime] (ka K : Type) [Field ka]
  [Field K] [Algebra ka K] (d : AutomorphicLevelData l ka K), d.IsAdmissibleAutomorphicLevelData → FunctionFieldLFunctionRoots.PhFin d.toAD → FunctionFieldLFunctionRoots.WhittakerInversionFormula d.toAD →
    FunctionFieldLFunctionRoots.CoeffIntegralOnEffectiveDivisors d.toAD → FunctionFieldLFunctionRoots.A5Cong d.toAD → FunctionFieldLFunctionRoots.IteratedDifferencesOfPowersSmall d.toAD →
    d.v (d.la (Finsupp.single d.x0 1)) = 1 →
    ∀ Si : Finset (B.HPlace ka K), d.S ⊆ Si →
      (∀ x : B.HPlace ka K, d.v (d.la (Finsupp.single x 1)) ≠ 1 → x ∈ Si) →
      ∀ (a : K) (D : B.HDiv ka K), a ≠ 0 → B.IsDivOf ka K a D →
        (∀ V ∈ Si, V.1.valuation (a - 1) < 1) →
        d.v ((∏ᶠ x : B.HPlace ka K, d.la (Finsupp.single x 1) ^ (D x)) - 1) < 1

def LevelAddPlaceRecursion : Prop :=
  ∀ (l : ℕ) [Fact l.Prime] (ka K : Type) [Field ka] [Field K] [Algebra ka K]
    (pi : B.HPlace ka K → Kˣ) (la : B.HDiv ka K → PadicAlgCl l)
    (ch : FunctionFieldLFunctionRoots.Ide ka K →* (PadicAlgCl l)ˣ) (S : Finset (B.HPlace ka K)),
    LaL S la → (∀ V : B.HPlace ka K, 1 ≤ V.deg) →
    (∀ n : ℤ, {E : B.HDiv ka K | 0 ≤ E ∧ E.deg = n}.Finite) →
    ∀ (f T : Finset (B.HPlace ka K)) (v : B.HPlace ka K), v ∉ T → v ∉ f → ∀ n : ℤ,
      (v ∉ S → FunctionFieldLFunctionRoots.weightedDivisorSum pi la ch f (insert v T) n =
        -FunctionFieldLFunctionRoots.weightedDivisorSum pi la ch f T n +
          ((Nat.card ka ^ v.deg : ℕ) : PadicAlgCl l) * la (Finsupp.single v 1) *
            (ch (FunctionFieldLFunctionRoots.piE pi (Finsupp.single v 1)) : PadicAlgCl l) *
              FunctionFieldLFunctionRoots.weightedDivisorSum pi la ch f T (n - v.deg) -
          ((Nat.card ka ^ v.deg : ℕ) : PadicAlgCl l) ^ 2 *
            (ch (FunctionFieldLFunctionRoots.piE pi (Finsupp.single v 1)) : PadicAlgCl l) ^ 2 *
              FunctionFieldLFunctionRoots.weightedDivisorSum pi la ch f T (n - 2 * v.deg)) ∧
      (v ∈ S → FunctionFieldLFunctionRoots.weightedDivisorSum pi la ch f (insert v T) n =
        -FunctionFieldLFunctionRoots.weightedDivisorSum pi la ch f T n +
          ((Nat.card ka ^ v.deg : ℕ) : PadicAlgCl l) * la (Finsupp.single v 1) *
            (ch (FunctionFieldLFunctionRoots.piE pi (Finsupp.single v 1)) : PadicAlgCl l) *
              FunctionFieldLFunctionRoots.weightedDivisorSum pi la ch f T (n - v.deg))

def ZetaSumFunctionalEquationWithLevel : Prop :=
  ∀ (l : ℕ) [Fact l.Prime] (ka K : Type) [Field ka] [Field K] [Algebra ka K] (d : AutomorphicLevelData l ka K),
    d.IsAdmissibleAutomorphicLevelData → ∀ (Mf : Finset (B.HPlace ka K)) (ch : FunctionFieldLFunctionRoots.Ide ka K →* (PadicAlgCl l)ˣ), d.x0 ∉ Mf →
      FunctionFieldLFunctionRoots.IsHecke Mf ch → FunctionFieldLFunctionRoots.TrivAt d.x0 ch → ∀ T : Finset (B.HPlace ka K), T ⊆ Mf →
        Disjoint T (FunctionFieldLFunctionRoots.HeckeConductorPlaces Mf ch) → ∀ j : ℤ,
          FunctionFieldLFunctionRoots.normalisedZetaSum d.toAD ch (FunctionFieldLFunctionRoots.HeckeConductorPlaces Mf ch) T j =
            (∏ v ∈ (d.S \ FunctionFieldLFunctionRoots.HeckeConductorPlaces Mf ch) \ T, (-(d.la (Finsupp.single v 1)) *
              (ch (FunctionFieldLFunctionRoots.piE d.pi (Finsupp.single v 1)) : PadicAlgCl l))) *
            FunctionFieldLFunctionRoots.normalisedZetaSum d.toAD ch⁻¹ (FunctionFieldLFunctionRoots.HeckeConductorPlaces Mf ch) T
              ((FunctionFieldLFunctionRoots.fD ((d.S \ FunctionFieldLFunctionRoots.HeckeConductorPlaces Mf ch) \ T)).deg - j)

def AutomorphicLevelConclusion : Prop := ∀ (l : ℕ) [Fact l.Prime] (ka K : Type) [Field ka] [Field K] [Algebra ka K]
  (d : AutomorphicLevelData l ka K), d.IsAdmissibleAutomorphicLevelData → OrdinaryLevelConclusion d

theorem automorphicLevelConclusion_of_level_statements (hM : MultiplicativeFiniteDegreeProd) (hs : FunctionFieldLFunctionRoots.DiffSum) (hc : FunctionFieldLFunctionRoots.DiffChar) (hl : FunctionFieldLFunctionRoots.DiffLin)
    (h0 : TriangularInvarianceWithLevel) (hS : USv) (h1a : AllIdeleReflectionRelation) (h1b : AllSquarefreeReflectionFormula) (h2 : SignInvarianceWithLevel) (h3 : FiniteValuesWithLevel) (h4 : InversionWithLevel)
    (hV : LevelValuationBound₂) (hD : LevelDifferenceVanishing) (hI : LevelIntegrality) (hC : LevelCongruences) (h5 : LevelDifferenceSum) (h6 : DivisorProductWithLevel) :
    AutomorphicLevelConclusion := by
  intro l _ ka K _ _ _ d hok hx0
  have hInv := h2 l ka K d hok (h0 l ka K d hok) (h1a l ka K d hok) (h1b l ka K d hok)
    (hS l ka K d hok)
  have hF := h3 l ka K d hok hInv
  have hIv := h4 l ka K d hok
  have hv := hV l ka K d hok hF hIv
  have hi := hI l ka K d hok hv
  have hco := hC l ka K d hok hi
  have hdi := hD hc hl l ka K d hok hF hIv
  exact ⟨h5 hs l ka K d hok hF hIv hi hco hdi hx0, h6 hM hs l ka K d hok hF hIv hi hco hdi hx0⟩

end PuncturedLineFrobeniusOrbits
end G
end PadicSections
