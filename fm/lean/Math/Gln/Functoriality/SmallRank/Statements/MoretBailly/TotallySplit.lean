import Mathlib
open Polynomial
open scoped Polynomial.Bivariate
namespace MoretBaillyTheory
def MoretBaillyPop : Prop := ∀ (K : Type) [Field K] [CharZero K] (Kb : Type) [Field Kb] [Algebra K Kb] [IsAlgClosure K Kb]
  (S : Type) [Finite S] [Nonempty S] (k : S → Type) [∀ v, NontriviallyNormedField (k v)] [∀ v, ProperSpace (k v)]
  [∀ v, Algebra K (k v)], DenseRange (fun (x : K) (v : S) => algebraMap K (k v) x) →
  ∀ Φ : K[X][Y], Φ.Monic → (∀ v, Irreducible (Φ.map (mapRingHom (algebraMap K (k v))))) →
  ∀ U : ∀ v, Set (k v × k v), (∀ v, IsOpen (U v)) →
  (∀ v, ∃ p ∈ U v, (Φ.map (mapRingHom (algebraMap K (k v)))).evalEval p.1 p.2 = 0 ∧
    (derivative (Φ.map (mapRingHom (algebraMap K (k v))))).evalEval p.1 p.2 ≠ 0) →
  ∃ a b : Kb, (Φ.map (mapRingHom (algebraMap K Kb))).evalEval a b = 0 ∧
    ∀ (v : S) (L : Type) [Field L] [Algebra (k v) L] (σ : Kb →+* L),
      (∀ x : K, σ (algebraMap K Kb x) = algebraMap (k v) L (algebraMap K (k v) x)) →
      ∃ p ∈ U v, σ a = algebraMap (k v) L p.1 ∧ σ b = algebraMap (k v) L p.2
end MoretBaillyTheory
