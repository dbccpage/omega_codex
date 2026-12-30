import Mathlib
import Gln.AnabelianGeometry.Foundations.FinitenessOfRationalPoints.DivisorClasses.GaloisAction

universe u

namespace PadicSections
namespace V

open B

section One

variable {k F : Type u} [Field k] [Field F] [Algebra k F]

def IsValueAtPlace (V : HPlace k F) (f : F) (c : k) : Prop :=
  V.1.valuation (f - algebraMap k F c) < 1

def IsValueOnDivisor (f : F) (D : HDiv k F) (z : k) : Prop :=
  ∃ c : HPlace k F → k, (∀ V ∈ D.support, IsValueAtPlace V f (c V) ∧ c V ≠ 0) ∧
    z = D.prod fun V n => c V ^ n

noncomputable def LaurentSeriesX : LaurentSeries k := HahnSeries.single 1 1

def IsLaurentExpansionAt (V : HPlace k F) (t : F) (φ : F →ₐ[k] LaurentSeries k) : Prop :=
  IsUnif V t ∧ φ t = LaurentSeriesX ∧
    ∀ f : F, V.1.valuation f ≤ 1 ↔ ∀ n : ℤ, n < 0 → (φ f).coeff n = 0

noncomputable def LaurentResidueMulDeriv (a b : LaurentSeries k) : k :=
  ∑ᶠ n : ℤ, (n : k) * b.coeff n * a.coeff (-n)

def IsResidueMapAt (V : HPlace k F) (r : Ω[F⁄k] →ₗ[k] k) : Prop :=
  ∃ (t : F) (φ : F →ₐ[k] LaurentSeries k), IsLaurentExpansionAt V t φ ∧
    ∀ f h : F, r (f • KaehlerDifferential.D k F h) = LaurentResidueMulDeriv (φ f) (φ h)

def IsRegularDerivation (δ : Derivation k F F) : Prop :=
  ∀ (V : HPlace k F) (f : F), f ∈ V.1 → δ f ∈ V.1

def ActsOnConstantsBy (s : ConstantPreservingAut₃ k F) (τ : k ≃+* k) : Prop :=
  ∀ c : k, s.σ (algebraMap k F c) = algebraMap k F (τ c)

def FixesDivisor (s : ConstantPreservingAut₃ k F) (D : HDiv k F) : Prop := HDiv.push s D = D

end One

section Two

variable {k F F' : Type u} [Field k] [Field F] [Field F'] [Algebra k F] [Algebra k F']
  [Algebra F F']

def PlaceLiesOver₅ (V' : HPlace k F') (V : HPlace k F) : Prop :=
  V'.1.comap (algebraMap F F') = V.1

def LiesOverWithRamificationIndex (V' : HPlace k F') (V : HPlace k F) (e : ℕ) : Prop :=
  PlaceLiesOver₅ V' V ∧ ∀ (t : F) (t' : F'), IsUnif V t → IsUnif V' t' →
    V'.1.valuation (algebraMap F F' t) = V'.1.valuation t' ^ e

end Two

end V
end PadicSections
