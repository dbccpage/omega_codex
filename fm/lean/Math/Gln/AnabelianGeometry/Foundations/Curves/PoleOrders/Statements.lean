import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.DualCohomology.Defs
import Gln.AnabelianGeometry.Foundations.Curves.SeparatingFunctionFibres.ValueAtPlaceStatement

namespace PadicSections
namespace G

open PadicSections.B
open Classical

def HasPoleOrderAt {k L : Type} [Field k] [Field L] [Algebra k L] (c : HPlace k L) (y : L) (n : ℤ) : Prop :=
  ∀ u : L, IsUnif c u → c.1.valuation y = c.1.valuation u ^ (-n)

def regularOffPlace {k L : Type} [Field k] [Field L] [Algebra k L] (c : HPlace k L) : Set L :=
  {y | ∀ P : HPlace k L, P ≠ c → y ∈ P.1}

noncomputable def placeMultipleDivisor {k L : Type} [Field k] [Field L] [Algebra k L] (c : HPlace k L) (j : ℤ) : HDiv k L :=
  Finsupp.single c j

def PoleOrderBasisGivesBases : Prop := ∀ (k L : Type) [Field k] [IsAlgClosed k] [Field L] [Algebra k L], IsFunField k L →
  ∀ (c : HPlace k L) (t : L) (m : ℕ) (y : Fin m → L) (n : Fin m → ℤ), 1 ≤ m → t ∈ regularOffPlace c → HasPoleOrderAt c t m →
  (∀ i, y i ∈ regularOffPlace c ∧ y i ≠ 0 ∧ HasPoleOrderAt c (y i) (n i)) → Function.Injective (fun i => (n i : ZMod m)) →
  (∀ z ∈ regularOffPlace c, ∃ p : Fin m → Polynomial k, z = ∑ i, Polynomial.aeval t (p i) * y i) →
  (∀ (p : Fin m → Polynomial k) (N : ℤ), (∀ i, p i ≠ 0 → (m : ℤ) * (p i).natDegree + n i ≤ N) →
    (∃ i, p i ≠ 0 ∧ (m : ℤ) * (p i).natDegree + n i = N) →
    HasPoleOrderAt c (∑ i, Polynomial.aeval t (p i) * y i) N) ∧
  (∀ j : ℤ, LinearIndependent k (fun x : {x : ℕ × Fin m // (m : ℤ) * x.1 + n x.2 ≤ j} =>
      t ^ x.1.1 * y x.1.2) ∧
    Submodule.span k (Set.range (fun x : {x : ℕ × Fin m // (m : ℤ) * x.1 + n x.2 ≤ j} =>
      t ^ x.1.1 * y x.1.2)) = LSp (placeMultipleDivisor c j)) ∧
  (∀ j : ℤ, 1 ≤ j →
    LinearIndependent k (fun x : {x : ℕ × Fin m // 1 ≤ x.1 ∧ (m : ℤ) * x.1 - n x.2 < j} =>
      (Submodule.Quotient.mk (t⁻¹ ^ x.1.1 * y x.1.2) : DualCohomologyQuotient k ({c} : Set (HPlace k L)) (placeMultipleDivisor c j))) ∧
    Submodule.span k (Set.range (fun x : {x : ℕ × Fin m // 1 ≤ x.1 ∧ (m : ℤ) * x.1 - n x.2 < j} =>
      (Submodule.Quotient.mk (t⁻¹ ^ x.1.1 * y x.1.2) : DualCohomologyQuotient k ({c} : Set (HPlace k L)) (placeMultipleDivisor c j)))) = ⊤ ∧
    (∀ (e : ℕ) (i : Fin m), (Submodule.Quotient.mk (t ^ e * y i) : DualCohomologyQuotient k ({c} : Set (HPlace k L)) (placeMultipleDivisor c j)) = 0) ∧
    (∀ (a : ℕ) (i : Fin m), j ≤ (m : ℤ) * a - n i →
      (Submodule.Quotient.mk (t⁻¹ ^ a * y i) : DualCohomologyQuotient k ({c} : Set (HPlace k L)) (placeMultipleDivisor c j)) = 0))

def IsLeastPoleOrderInClass {k L : Type} [Field k] [Field L] [Algebra k L] (c : HPlace k L) (m : ℕ) (y : Fin m → L) (n : Fin m → ℤ) : Prop :=
  ∀ i : Fin m, y i ∈ regularOffPlace c ∧ y i ≠ 0 ∧ HasPoleOrderAt c (y i) (n i) ∧ (n i : ZMod m) = ((i : ℕ) : ZMod m) ∧
    ∀ z ∈ regularOffPlace c, z ≠ 0 → ∀ N : ℤ, HasPoleOrderAt c z N → (N : ZMod m) = ((i : ℕ) : ZMod m) → n i ≤ N

def LeastPoleElementsGenerate : Prop := ∀ (k L : Type) [Field k] [IsAlgClosed k] [Field L] [Algebra k L], IsFunField k L →
  ∀ (c : HPlace k L) (t : L) (m : ℕ) (g : ℤ), IsGenus k L g → 1 ≤ m → t ∈ regularOffPlace c → HasPoleOrderAt c t m →
  (∃ (y : Fin m → L) (n : Fin m → ℤ), IsLeastPoleOrderInClass c m y n) ∧
  ∀ (y : Fin m → L) (n : Fin m → ℤ), IsLeastPoleOrderInClass c m y n →
    (∀ z ∈ regularOffPlace c, ∃ p : Fin m → Polynomial k, z = ∑ i, Polynomial.aeval t (p i) * y i) ∧
    ∀ i, n i ≤ 2 * g + m - 1

def MonicEquationDiscriminant : Prop := ∀ (k L : Type) [Field k] [IsAlgClosed k] [Field L] [Algebra k L], IsFunField k L →
  ∀ (c : HPlace k L) (f f' : L) (d d' : ℕ), 1 ≤ d → 1 ≤ d' → Nat.Coprime d d' →
  HasPoleOnlyAt c f d → HasPoleOnlyAt c f' d' →
  IntermediateField.adjoin (IntermediateField.adjoin k {f}) {f'} = ⊤ ∧
  (∃ Ph : Polynomial (Polynomial k), Ph.Monic ∧ Ph.natDegree = d ∧
    (Ph.map (Polynomial.aeval f).toRingHom).eval f' = 0) ∧
  ∀ Ph : Polynomial (Polynomial k), Ph.Monic → Ph.natDegree = d →
    (Ph.map (Polynomial.aeval f).toRingHom).eval f' = 0 →
    (∀ (De : Polynomial k) (a b : Polynomial (Polynomial k)), Polynomial.C De = a * Ph + b * Ph.derivative →
      (∀ x : k, De.eval x ≠ 0 → Nat.card {P : HPlace k L // FunctionHasValueAtPlace P f x} = d) ∧
      (De ≠ 0 → Algebra.IsSeparable (IntermediateField.adjoin k {f}) L)) ∧
    (Algebra.IsSeparable (IntermediateField.adjoin k {f}) L →
      ∃ (De : Polynomial k) (a b : Polynomial (Polynomial k)), De ≠ 0 ∧ Polynomial.C De = a * Ph + b * Ph.derivative)

end G
end PadicSections
