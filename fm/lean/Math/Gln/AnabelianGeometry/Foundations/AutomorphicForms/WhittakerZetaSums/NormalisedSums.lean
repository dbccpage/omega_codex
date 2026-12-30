import Mathlib
import Gln.AnabelianGeometry.Foundations.AutomorphicForms.WhittakerZetaSums.Statement

noncomputable section

open scoped Classical

namespace PadicSections
namespace G
namespace FunctionFieldLFunctionRoots

variable {l : ℕ} [Fact l.Prime] {ka K : Type} [Field ka] [Field K] [Algebra ka K]

def placeWeightAtOrder (v : B.HPlace ka K) (k : ℤ) : PadicAlgCl l :=
  if k = 0 then -1 else ((Nat.card ka ^ v.deg : ℕ) : PadicAlgCl l) - 1

def weightedDivisorSum (pi : B.HPlace ka K → Kˣ) (la : B.HDiv ka K → PadicAlgCl l)
    (ch : Ide ka K →* (PadicAlgCl l)ˣ) (f T : Finset (B.HPlace ka K)) (n : ℤ) : PadicAlgCl l :=
  ∑ᶠ (E : B.HDiv ka K) (_ : 0 ≤ E ∧ E.deg = n ∧ ∀ v ∈ f, E v = 0),
    la E * (ch (piE pi E) : PadicAlgCl l) * ∏ v ∈ T, placeWeightAtOrder v (E v)

def normalisedZetaSum (d : AD l ka K) (ch : Ide ka K →* (PadicAlgCl l)ˣ) (f T : Finset (B.HPlace ka K))
    (j : ℤ) : PadicAlgCl l :=
  (Nat.card ka : PadicAlgCl l) ^ (-(j + (2 * d.g - 2 + (fD f).deg + (fD T).deg))) *
    (ch (piE d.pi (-fD T)) : PadicAlgCl l) * HeckeGaussSum₂ d.ψ d.om d.pi d.K0 ch f *
      weightedDivisorSum d.pi d.la ch f T (j + (2 * d.g - 2 + (fD f).deg + (fD T).deg))

def ZetaSumEqNormalisedSum : Prop :=
  ∀ (l : ℕ) [Fact l.Prime] (ka K : Type) [Field ka] [Field K] [Algebra ka K] (d : AD l ka K),
    d.IsAdmissibleWhittakerData → RepartitionDuality → ∀ M : B.HDiv ka K, 0 ≤ M → (∀ V, M V ≤ 1) → M d.x0 = 0 →
      ∃ κ : PadicAlgCl l, ∀ ch : Ide ka K →* (PadicAlgCl l)ˣ, (∀ h ∈ principalMulCongruenceIdeles ka K M, ch h = 1) →
        ch (basePointIdele d) = 1 → ∀ j : ℤ,
          gradedCharacterSum (principalMulCongruenceIdeles ka K M) (fun x => (ideleDivisor₂ x).deg) ch (ideleBallFunction d M) j =
            κ * normalisedZetaSum d ch (HeckeConductorPlaces M.support ch) (M.support \ HeckeConductorPlaces M.support ch) j

def NormalisedSumFunctionalEquation : Prop :=
  ∀ (l : ℕ) [Fact l.Prime] (ka K : Type) [Field ka] [Field K] [Algebra ka K] (d : AD l ka K),
    d.IsAdmissibleWhittakerData → ∀ (Mf : Finset (B.HPlace ka K)) (ch : Ide ka K →* (PadicAlgCl l)ˣ), d.x0 ∉ Mf →
      IsHecke Mf ch → TrivAt d.x0 ch → ∀ T : Finset (B.HPlace ka K), T ⊆ Mf →
        Disjoint T (HeckeConductorPlaces Mf ch) → ∀ j : ℤ,
          normalisedZetaSum d ch (HeckeConductorPlaces Mf ch) T j = normalisedZetaSum d ch⁻¹ (HeckeConductorPlaces Mf ch) T (-j)

def WeightedDivisorSumRecurrence : Prop :=
  ∀ (l : ℕ) [Fact l.Prime] (ka K : Type) [Field ka] [Field K] [Algebra ka K]
    (pi : B.HPlace ka K → Kˣ) (la : B.HDiv ka K → PadicAlgCl l) (ch : Ide ka K →* (PadicAlgCl l)ˣ),
    IsHeckeMultiplicative la → (∀ V : B.HPlace ka K, 1 ≤ V.deg) → (∀ n : ℤ, {E : B.HDiv ka K | 0 ≤ E ∧ E.deg = n}.Finite) →
    ∀ (f T : Finset (B.HPlace ka K)) (v : B.HPlace ka K), v ∉ T → v ∉ f → ∀ n : ℤ,
      weightedDivisorSum pi la ch f (insert v T) n =
        -weightedDivisorSum pi la ch f T n +
          ((Nat.card ka ^ v.deg : ℕ) : PadicAlgCl l) * la (Finsupp.single v 1) *
            (ch (piE pi (Finsupp.single v 1)) : PadicAlgCl l) * weightedDivisorSum pi la ch f T (n - v.deg) -
          ((Nat.card ka ^ v.deg : ℕ) : PadicAlgCl l) ^ 2 *
            (ch (piE pi (Finsupp.single v 1)) : PadicAlgCl l) ^ 2 * weightedDivisorSum pi la ch f T (n - 2 * v.deg)

end FunctionFieldLFunctionRoots
end G
end PadicSections
