import Gln.AnabelianGeometry.Foundations.ClassFieldTheory.ArtinSchreierCharacter.TraceStatements
import Gln.AnabelianGeometry.Foundations.Adeles.LevelNorm.NormResidueDefs

noncomputable section
open scoped Classical

namespace PadicSections
namespace G
namespace FunctionFieldLFunctionRoots₂

def ValuationBlockMatrixForm : Prop := ∀ (F L : Type) [Field F] [Field L] [Algebra F L], FiniteDimensional F L →
  ∀ (A : ValuationSubring F) (t : F) (S : Finset (ValuationSubring L))
    (hS : ∀ O', O' ∈ S ↔ O'.comap (algebraMap F L) = A) (e : ValuationSubring L → ℕ),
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

def adjoinGenSubConst {ka K : Type} [Field ka] [Field K] [Algebra ka K] (a : K) (c : ka) :
    IntermediateField.adjoin ka ({a} : Set K) :=
  IntermediateField.AdjoinSimple.gen ka a - algebraMap ka _ c

def RationalPlaceBelowZero : Prop := ∀ (ka K : Type) [Field ka] [Finite ka] [Field K] [Algebra ka K], B.IsFunField ka K →
  ∀ (a : K), Transcendental ka a → ∀ (c : ka) (D : B.HDiv ka K), B.IsDivOf ka K (a - algebraMap ka K c) D →
  ∀ x0, 0 < D x0 →
    FiniteDimensional (IntermediateField.adjoin ka ({a} : Set K)) K ∧
    (x0.1.comap (algebraMap (IntermediateField.adjoin ka ({a} : Set K)) K)).valuation (adjoinGenSubConst a c) < 1 ∧
    (∀ y, (x0.1.comap (algebraMap (IntermediateField.adjoin ka ({a} : Set K)) K)).valuation y < 1 →
      (x0.1.comap (algebraMap (IntermediateField.adjoin ka ({a} : Set K)) K)).valuation y ≤
      (x0.1.comap (algebraMap (IntermediateField.adjoin ka ({a} : Set K)) K)).valuation (adjoinGenSubConst a c)) ∧
    (∀ x : B.HPlace ka K, 0 < D x ↔ x.1.comap (algebraMap (IntermediateField.adjoin ka ({a} : Set K)) K) =
      x0.1.comap (algebraMap (IntermediateField.adjoin ka ({a} : Set K)) K)) ∧
    (∀ y ∈ x0.1.comap (algebraMap (IntermediateField.adjoin ka ({a} : Set K)) K), ∃ c' : ka,
      (x0.1.comap (algebraMap (IntermediateField.adjoin ka ({a} : Set K)) K)).valuation
        (y - algebraMap ka _ c') < 1) ∧
    (∀ V : ValuationSubring K, V.comap (algebraMap (IntermediateField.adjoin ka ({a} : Set K)) K) =
      x0.1.comap (algebraMap (IntermediateField.adjoin ka ({a} : Set K)) K) → V ≠ ⊤) ∧
    ∑ x ∈ D.support.filter (fun x => 0 < D x), D x * (x.deg : ℤ) =
      Module.finrank (IntermediateField.adjoin ka ({a} : Set K)) K
