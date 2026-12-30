import Mathlib
import Gln.AnabelianGeometry.Foundations.FinitenessOfRationalPoints.DivisorClasses.DegreeZeroClasses
import Gln.AnabelianGeometry.Foundations.Curves.SeparatingFunctionFibres.SinglePoleStatement

namespace PadicSections
namespace G

def FunctionHasValueAtPlace {k L : Type} [Field k] [Field L] [Algebra k L] (P : B.HPlace k L) (f : L) (a : k) : Prop :=
  P.1.valuation (f - algebraMap k L a) < 1

def gfBrV {k L : Type} [Field k] [Field L] [Algebra k L] (f : L) (d : ℕ) : Set k :=
  {a | Nat.card {P : B.HPlace k L // FunctionHasValueAtPlace P f a} < d}

def FibreSumPlacesGenus : Prop := ∃ G : ℤ → ℕ → ℤ, ∀ (k L : Type) [Field k] [IsAlgClosed k] [Field L] [Algebra k L],
  B.IsFunField k L → ∀ (c : B.HPlace k L) (f f' : L) (d : ℕ) (th : k) (g : ℤ), 1 ≤ d → B.IsGenus k L g →
  HasPoleOnlyAt c f d → HasPoleOnlyAt c f' (d + 1) →
  Algebra.IsSeparable (IntermediateField.adjoin k {f}) L → Algebra.IsSeparable (IntermediateField.adjoin k {f'}) L →
  (∀ a ∈ gfBrV f d, ∀ a' ∈ gfBrV f' (d + 1), a + a' ≠ th) →
  ∀ (M : Type) [Field M] [Algebra k M] (io io' : L →ₐ[k] M), B.IsFunField k M →
  io f + io' f' = algebraMap k M th → Algebra.adjoin k (Set.range io ∪ Set.range io') = ⊤ →
  ∀ S : B.HPlace k M, io f ∉ S.1 →
    (∀ (y : L) (D : B.HDiv k L) (D' : B.HDiv k M), B.IsDivOf k L y D → B.IsDivOf k M (io y) D' →
      D' S = (d + 1) * D c) ∧
    (∀ (y : L) (D : B.HDiv k L) (D' : B.HDiv k M), B.IsDivOf k L y D → B.IsDivOf k M (io' y) D' →
      D' S = d * D c) ∧
    (∀ V : B.HPlace k M, V ≠ S → ∃ (P P' : B.HPlace k L) (a a' : k), P ≠ c ∧ P' ≠ c ∧ a + a' = th ∧
      FunctionHasValueAtPlace P f a ∧ FunctionHasValueAtPlace P' f' a' ∧ V.1.comap io.toRingHom = P.1 ∧ V.1.comap io'.toRingHom = P'.1) ∧
    (∀ (P P' : B.HPlace k L) (a a' : k), P ≠ c → P' ≠ c → a + a' = th → FunctionHasValueAtPlace P f a → FunctionHasValueAtPlace P' f' a' →
      ∃! V : B.HPlace k M, V.1.comap io.toRingHom = P.1 ∧ V.1.comap io'.toRingHom = P'.1) ∧
    {x : M | ∀ V : B.HPlace k M, V ≠ S → x ∈ V.1} =
      (Algebra.adjoin k (io '' {y : L | ∀ P : B.HPlace k L, P ≠ c → y ∈ P.1} ∪
        io' '' {y : L | ∀ P : B.HPlace k L, P ≠ c → y ∈ P.1}) : Set M) ∧
    ∀ gM : ℤ, B.IsGenus k M gM → gM ≤ G g d

end G
end PadicSections
