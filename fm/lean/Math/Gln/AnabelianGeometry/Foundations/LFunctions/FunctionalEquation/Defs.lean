import Mathlib
import Gln.AnabelianGeometry.Foundations.Adeles.FunctionFieldIdeles.HeckeCharacters
import Gln.AnabelianGeometry.Foundations.Adeles.FunctionFieldIdeles.DivisorsAndWeilDifferentials
import Gln.AnabelianGeometry.Foundations.Statements.ProLReconstruction.AbsoluteGaloisGroup

noncomputable section

open scoped Classical

namespace PadicSections
namespace G
namespace FunctionFieldLFunctionRoots

variable {ka K : Type} [Field ka] [Field K] [Algebra ka K]

def IsFrobeniusOverPlace (x : B.HPlace ka K) (g : HE.GK K) : Prop :=
  ∃ w : ValuationSubring (HE.Cl K), HE.below w = x.1 ∧ HE.FrobAt g w

def frX (x : B.HPlace ka K) : HE.GK K := Classical.epsilon (IsFrobeniusOverPlace x)

def IsUnramifiedClassFunction {R : Type} (y : HE.GK K → R) : Prop :=
  (∀ g h, y (h * g * h⁻¹) = y g) ∧
    ∀ g i, (∃ w : ValuationSubring (HE.Cl K), w ≠ ⊤ ∧ HE.InertAt i w) → y (g * i) = y g

def tS {R : Type} [CommRing R] (pi : B.HPlace ka K → Kˣ) (S : Finset (B.HPlace ka K))
    (y : HE.GK K → R) (ch : Ide ka K →* Rˣ) (m : ℕ) : R :=
  ∑ᶠ (x : B.HPlace ka K) (_ : x ∉ S ∧ x.deg ∣ m),
    (x.deg : R) * (ch (piE pi (Finsupp.single x 1)) : R) ^ (m / x.deg) * y (frX x ^ (m / x.deg))

def GalOf {R : Type} [CommRing R] (pi : B.HPlace ka K → Kˣ) (M : Finset (B.HPlace ka K))
    (ch : Ide ka K →* Rˣ) (et : HE.GK K →* Rˣ) : Prop :=
  IsOpen ((et.ker : Subgroup (HE.GK K)) : Set (HE.GK K)) ∧
    (∀ w : ValuationSubring (HE.Cl K), w ≠ ⊤ → (∀ x ∈ M, HE.below w ≠ x.1) →
      ∀ i, HE.InertAt i w → et i = 1) ∧
    ∀ x : B.HPlace ka K, x ∉ M → ∀ g, IsFrobeniusOverPlace x g → et g = ch (piE pi (Finsupp.single x 1))

def ps {R : Type} [CommRing R] (A : Multiset R) (m : ℕ) : R := (A.map fun b => b ^ m).sum

def cC {R : Type} [CommMonoid R] (g : ℤ) (M : Finset (B.HPlace ka K)) (ch : Ide ka K →* Rˣ) : ℤ :=
  2 * g - 2 + (fD (HeckeConductorPlaces M ch)).deg

def epC {l : ℕ} [Fact l.Prime] (g : ℤ) (K0 : B.HDiv ka K) (om : (B.HPlace ka K → K) →ₗ[ka] ka)
    (ψ : AddChar ka (PadicAlgCl l)) (pi : B.HPlace ka K → Kˣ) (M : Finset (B.HPlace ka K))
    (ch : Ide ka K →* (PadicAlgCl l)ˣ) : PadicAlgCl l :=
  (Nat.card ka : PadicAlgCl l) ^ (g - 1) * HeckeGaussSum₂ ψ om pi K0 ch⁻¹ (HeckeConductorPlaces M ch)

def FunctionalEquationEnv {l : ℕ} [Fact l.Prime] (g : ℤ) (K0 : B.HDiv ka K) (om : (B.HPlace ka K → K) →ₗ[ka] ka)
    (ψ : AddChar ka (PadicAlgCl l)) (pi : B.HPlace ka K → Kˣ) : Prop :=
  B.IsFunField ka K ∧ WeilDifferentialData ka K g K0 om ∧ ψ ≠ 1 ∧ ∀ V, B.IsUnif V (pi V : K)

def IsUnitAtAllPlaces (u : Ide ka K) : Prop := ∀ v : B.HPlace ka K, v.1.valuation ((u : B.HPlace ka K → Kˣ) v : K) = 1

end FunctionFieldLFunctionRoots
end G
end PadicSections
