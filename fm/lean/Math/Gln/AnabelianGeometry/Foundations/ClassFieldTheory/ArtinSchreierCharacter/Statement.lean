import Gln.AnabelianGeometry.Foundations.ClassFieldTheory.ArtinSchreierCharacter.GaloisCharacter

noncomputable section
open scoped Classical

namespace PadicSections
namespace G
namespace FunctionFieldLFunctionRoots₂

open FunctionFieldLFunctionRoots

variable {ka K : Type} [Field ka] [Field K] [Algebra ka K]

def asH (p : ℕ) [Fact p.Prime] [CharP (HE.Cl K) p] {l : ℕ} [Fact l.Prime] (φ : K) (y : HE.Cl K)
    (hy : y ^ p - y = algebraMap K (HE.Cl K) φ) (ζ : (EllAdicAlgClosure l)ˣ) (hζ : ζ ^ p = 1) (e D : B.HDiv ka K) : (EllAdicAlgClosure l)ˣ :=
  ∏ x ∈ D.support.filter (fun x => x ∉ e.support), artinSchreierChar p φ y hy ζ hζ (frX x) ^ D x

def RayClassCharLiftsToIdeles : Prop := ∀ (ka K : Type) [Field ka] [Finite ka] [Field K] [Algebra ka K], B.IsFunField ka K →
  ∀ (l : ℕ) [Fact l.Prime] (pi : B.HPlace ka K → Kˣ), (∀ V, B.IsUnif V (pi V : K)) →
  ∀ (m : B.HDiv ka K), 0 ≤ m → ∀ (h : B.HDiv ka K → (EllAdicAlgClosure l)ˣ) (n : ℕ), 0 < n →
    (∀ D D', h (D + D') = h D * h D') → (∀ D, h D ^ n = 1) →
    (∀ (a : K) (D : B.HDiv ka K), a ≠ 0 → B.IsDivOf ka K a D →
      (∀ v ∈ m.support, Og v (a - 1) (m v)) → h D = 1) →
    ∃ ch : Ide ka K →* (EllAdicAlgClosure l)ˣ, (∀ x, ch x ^ n = 1) ∧
      (∀ x : Ide ka K, (∃ a : Kˣ, ∀ v, (x : B.HPlace ka K → Kˣ) v = a) → ch x = 1) ∧
      (∀ x ∈ UnitIdelesOneModDivisor m, ch x = 1) ∧ ∀ D : B.HDiv ka K, (∀ v ∈ m.support, D v = 0) → ch (piE pi D) = h D

def ArtinSchreierReciprocity : Prop := ∀ (l p : ℕ) [Fact l.Prime] [Fact p.Prime], l ≠ p →
  ∀ (ka K : Type) [Field ka] [Finite ka] [CharP ka p] [Field K] [Algebra ka K] [CharP (HE.Cl K) p],
    B.IsFunField ka K →
  ∀ (φ : K) (e : B.HDiv ka K) (y : HE.Cl K) (ζ : (EllAdicAlgClosure l)ˣ) (hP : ASd p φ e y ζ),
  ∀ (a : K) (D : B.HDiv ka K), a ≠ 0 → B.IsDivOf ka K a D →
    (∀ v ∈ e.support, Og v (a - 1) (e v + 1)) →
    asH p φ y hP.2.2.2.1 ζ (by rw [hP.2.2.2.2.pow_eq_one]) e D = 1

def ArtinSchreierConductorExact : Prop := ∀ (l p : ℕ) [Fact l.Prime] [Fact p.Prime], l ≠ p →
  ∀ (ka K : Type) [Field ka] [Finite ka] [CharP ka p] [Field K] [Algebra ka K] [CharP (HE.Cl K) p],
    B.IsFunField ka K →
  ∀ (φ : K) (e : B.HDiv ka K) (y : HE.Cl K) (ζ : (EllAdicAlgClosure l)ˣ) (hP : ASd p φ e y ζ),
  ∀ v ∈ e.support, ∃ (a : K) (D : B.HDiv ka K), a ≠ 0 ∧ B.IsDivOf ka K a D ∧
    (∀ w ∈ e.support, Og w (a - 1) ((e + fD e.support - Finsupp.single v 1 : B.HDiv ka K) w)) ∧
    asH p φ y hP.2.2.2.1 ζ (by rw [hP.2.2.2.2.pow_eq_one]) e D ≠ 1

def UnramifiedCharFrobeniusValue : Prop := ∀ (ka K : Type) [Field ka] [Finite ka] [Field K] [Algebra ka K], B.IsFunField ka K →
  ∀ (R : Type) [CommMonoid R] (η : HE.GK K →* Rˣ) (x : B.HPlace ka K),
    (∀ w : ValuationSubring (HE.Cl K), HE.below w = x.1 → ∀ i, HE.InertAt i w → η i = 1) →
    ∀ g g', IsFrobeniusOverPlace x g → IsFrobeniusOverPlace x g' → η g = η g'

def ArtinSchreierCharReduction : Prop := RayClassCharLiftsToIdeles → ArtinSchreierReciprocity → ArtinSchreierConductorExact → UnramifiedCharFrobeniusValue → ArtinSchreierConstantExists

end FunctionFieldLFunctionRoots₂
end G
end PadicSections
