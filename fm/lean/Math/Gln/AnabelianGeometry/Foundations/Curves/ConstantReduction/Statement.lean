import Mathlib
import Gln.AnabelianGeometry.Foundations.Statements.CurveModels.Part08
noncomputable section
open Classical
namespace PadicSections.G.LocalCurveModels
open PadicSections.B
open ArtinSchreierPicard (Val IsPrincipalDivisorOf)
def IsCompositePlace {k K F' L : Type} [Field k] [Field K] [Field F'] [Field L] [Algebra k F'] [Algebra K L] [Algebra F' L]
    (U : ValuationSubring K) (R : HPlace K L) (P : HPlace k F') : Prop :=
  ∀ z : F', z ∈ P.1 ↔ ∃ a ∈ U, Val R (algebraMap F' L z) a
def ConstantReductionOfDivisors : Prop := ∀ (k K F' L : Type) [Field k] [Field K] [Field F'] [Field L] [Algebra k K] [Algebra k F'] [Algebra K L] [Algebra F' L],
  IsAlgClosed k → IsAlgClosed K → IsFunField k F' → IsFunField K L → PadicSections.V.IsConstantFieldExtension k F' K L →
  (∀ c, algebraMap F' L (algebraMap k F' c) = algebraMap K L (algebraMap k K c)) →
  ∀ U : ValuationSubring K, U ≠ ⊤ → (∀ c : k, algebraMap k K c ∈ U) → (∀ a ∈ U, ∃ c : k, U.valuation (a - algebraMap k K c) < 1) →
  (∀ R : HPlace K L, ∃! P : HPlace k F', IsCompositePlace U R P) ∧
  ∀ (m : ℕ) (a : Fin m → K) (v : Fin m → k) (g : Fin m → F') (D : HDiv K L) (D' : HDiv k F'),
    (∀ q, U.valuation (a q - algebraMap k K (v q)) < 1) → IsPrincipalDivisorOf (∑ q, a q • algebraMap F' L (g q)) D → IsPrincipalDivisorOf (∑ q, v q • g q) D' →
    ∀ P : HPlace k F', D' P = ∑ R ∈ D.support.filter (fun R => IsCompositePlace U R P), D R
end PadicSections.G.LocalCurveModels
