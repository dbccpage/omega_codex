import Mathlib
import Gln.AnabelianGeometry.Foundations.FinitenessOfRationalPoints.DivisorClasses.TateModule

namespace PadicSections
namespace H

open PadicSections.B

abbrev ArtinSchreierRing (q : ℕ) (k : Type) [Field k] : Type :=
  AdjoinRoot (Polynomial.X ^ q - Polynomial.X - Polynomial.C (Polynomial.X ^ 2) :
    Polynomial (Polynomial k))

abbrev ArtinSchreierFunctionField (q : ℕ) (k : Type) [Field k] : Type := FractionRing (ArtinSchreierRing q k)

noncomputable def ArtinSchreierRoot (q : ℕ) (k : Type) [Field k] : ArtinSchreierFunctionField q k :=
  algebraMap (ArtinSchreierRing q k) (ArtinSchreierFunctionField q k) (AdjoinRoot.root _)

noncomputable def ArtinSchreierBaseCoord (q : ℕ) (k : Type) [Field k] : ArtinSchreierFunctionField q k :=
  algebraMap (ArtinSchreierRing q k) (ArtinSchreierFunctionField q k) (AdjoinRoot.of _ Polynomial.X)

def ArtinSchreierIsFunctionField : Prop :=
  ∀ (q : ℕ) [Fact q.Prime] (k : Type) [Field k] [IsAlgClosed k] [CharP k q] [IsDomain (ArtinSchreierRing q k)],
    q ≠ 2 → IsFunField k (ArtinSchreierFunctionField q k)

def ArtinSchreierGenusFormula : Prop :=
  ∀ (q : ℕ) [Fact q.Prime] (k : Type) [Field k] [IsAlgClosed k] [CharP k q] [IsDomain (ArtinSchreierRing q k)],
    q ≠ 2 → IsGenus k (ArtinSchreierFunctionField q k) (((q : ℤ) - 1) / 2)

def ArtinSchreierAutomorphismsExist : Prop :=
  ∀ (q : ℕ) [Fact q.Prime] (k : Type) [Field k] [IsAlgClosed k] [CharP k q] [IsDomain (ArtinSchreierRing q k)]
    (a c r : k), q ≠ 2 → a ^ q = a → c ^ q = c → c ≠ 0 → r ^ 2 = c →
    ∃ σ : ConstantPreservingAut₃ k (ArtinSchreierFunctionField q k), (∀ b : k, σ.σ (algebraMap k _ b) = algebraMap k _ b) ∧
      σ.σ (ArtinSchreierRoot q k) = algebraMap k _ c * ArtinSchreierRoot q k + algebraMap k _ a ∧
      σ.σ (ArtinSchreierBaseCoord q k) = algebraMap k _ r * ArtinSchreierBaseCoord q k

def ArtinSchreierTateNoInvariants : Prop :=
  ∀ (q p : ℕ) [Fact q.Prime] [Fact p.Prime] (k : Type) [Field k] [IsAlgClosed k] [CharP k q]
    [IsDomain (ArtinSchreierRing q k)] (σ : ConstantPreservingAut₃ k (ArtinSchreierFunctionField q k)), q ≠ 2 → p ≠ q →
    (∀ b : k, σ.σ (algebraMap k _ b) = algebraMap k _ b) →
    σ.σ (ArtinSchreierRoot q k) = ArtinSchreierRoot q k + 1 → σ.σ (ArtinSchreierBaseCoord q k) = ArtinSchreierBaseCoord q k →
    ∀ x : TateMod k (ArtinSchreierFunctionField q k) p, TateMod.push p σ x = x → x = 0

end H
end PadicSections
