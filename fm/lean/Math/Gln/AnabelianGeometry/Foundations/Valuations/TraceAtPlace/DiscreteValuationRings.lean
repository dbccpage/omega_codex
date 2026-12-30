import Gln.AnabelianGeometry.Foundations.Valuations.TraceAtPlace.MultiplicationMatrices
import Gln.AnabelianGeometry.Foundations.Adeles.LevelNorm.NormResidueDefs

noncomputable section
open scoped Classical

namespace PadicSections
namespace G
namespace FunctionFieldLFunctionRoots₂

def DiscreteValuationBlockMatrixForm : Prop := ∀ (F L : Type) [Field F] [Field L] [Algebra F L], FiniteDimensional F L →
  ∀ (A : ValuationSubring F) (t : F) (S : Finset (ValuationSubring L))
    (hS : ∀ O', O' ∈ S ↔ O'.comap (algebraMap F L) = A) (e : ValuationSubring L → ℕ),
  IsDiscreteValuationRing A → (∀ O' ∈ S, IsDiscreteValuationRing O') →
  t ≠ 0 → A.valuation t < 1 → (∀ y : F, A.valuation y < 1 → A.valuation y ≤ A.valuation t) →
  (∀ O' ∈ S, ∃ π : L, O'.valuation π < 1 ∧
    (∀ y : L, O'.valuation y < 1 → O'.valuation y ≤ O'.valuation π) ∧
    O'.valuation (algebraMap F L t) = O'.valuation π ^ e O') →
  (∀ O' (h : O' ∈ S), letI := (residueFieldMapOver₂ A O' ((hS O').1 h)).toAlgebra
    FiniteDimensional (IsLocalRing.ResidueField A) (IsLocalRing.ResidueField O')) →
  ∑ O' ∈ S.attach, e O'.1 * residueDegreeOver A O'.1 ((hS O'.1).1 O'.2) = Module.finrank F L →
  ∃ (n : ℕ) (b : Module.Basis (Fin n) F L) (blk : Fin n → ℕ) (o : ℕ → ValuationSubring L),
    (∀ c : L, (∀ O' ∈ S, c ∈ O') → ∀ i j, Algebra.leftMulMatrix b c i j ∈ A) ∧
    (∀ i, o (blk i) ∈ S) ∧
    (∀ O' ∈ S, ((Finset.univ.image blk).filter (fun m => o m = O')).card = e O') ∧
    (∀ c : L, (∀ O' ∈ S, c ∈ O') →
      (Matrix.of fun i j => residueOrZero₂ A (Algebra.leftMulMatrix b c i j)).BlockTriangular blk) ∧
    ∀ i (h : o (blk i) ∈ S), letI := (residueFieldMapOver₂ A (o (blk i)) ((hS _).1 h)).toAlgebra
      ∃ β : Module.Basis {j // blk j = blk i} (IsLocalRing.ResidueField A) (IsLocalRing.ResidueField (o (blk i))),
        ∀ c : L, (∀ O' ∈ S, c ∈ O') →
          (Matrix.of fun i j => residueOrZero₂ A (Algebra.leftMulMatrix b c i j)).toSquareBlock blk (blk i) =
            Algebra.leftMulMatrix β (residueOrZero₂ (o (blk i)) c)

def DiscreteValuationBelow : Prop := ∀ (F L : Type) [Field F] [Field L] [Algebra F L] (V : ValuationSubring L),
  IsDiscreteValuationRing V → ∀ t : F, t ≠ 0 → (V.comap (algebraMap F L)).valuation t < 1 →
  (∀ y : F, (V.comap (algebraMap F L)).valuation y < 1 →
    (V.comap (algebraMap F L)).valuation y ≤ (V.comap (algebraMap F L)).valuation t) →
  IsDiscreteValuationRing (V.comap (algebraMap F L))
