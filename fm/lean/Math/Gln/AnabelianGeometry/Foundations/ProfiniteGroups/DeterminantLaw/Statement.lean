import Mathlib
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.GenusOne.ActionStatements
import Gln.AnabelianGeometry.Foundations.ProfiniteGroups.WeightFiltration.WordWeights

noncomputable section

namespace PadicSections
namespace G
namespace GenusOneDeterminantLaw

open HR B GenusOneLevelSubgroup

def SemilinearInducesDeckAut : Prop :=
  ∀ (k L A : Type) [Field k] [Field L] [Algebra k L] [Field A] [Algebra L A] (l : ℕ) (S : Set (HPlace k L)),
  twBase k L A l →
  ∀ v : twT k L A l S ≃+* twT k L A l S,
    (∀ x : L, ∃ y : L, v (algebraMap L _ x) = algebraMap L _ y) →
    (∀ y : L, ∃ x : L, v (algebraMap L _ x) = algebraMap L _ y) →
    ∃ de : towerGaloisGroup₂ k L A l S ≃ₜ* towerGaloisGroup₂ k L A l S, ∀ σ x, v (σ x) = de σ (v x)

def SemilinearConjCanonicalGenerator : Prop :=
  ∀ (p l : ℕ) [Fact l.Prime], p.Prime → p ≠ l →
  ∀ (K : Type) [Field K] [CharP K p] (L A : Type) [Field L] [Field A] [Algebra (kF (K := K) p) L] [Algebra L A]
    (S : Fin 1 → HPlace (kF (K := K) p) L), IsHyperbolicCurveData (kF (K := K) p) L A 1 S →
  ∀ W : towerPlace (kF (K := K) p) L A l (Set.range S), twOverSet (kF (K := K) p) L {S 0} _ W.1 →
  ∀ (ta : kF (K := K) p ≃+* kF (K := K) p)
    (v : twT (kF (K := K) p) L A l (Set.range S) ≃+* twT (kF (K := K) p) L A l (Set.range S)),
    (∀ c : kF (K := K) p, v (algebraMap L _ (algebraMap _ L c)) = algebraMap L _ (algebraMap _ L (ta c))) →
    (∀ x : L, ∃ y : L, v (algebraMap L _ x) = algebraMap L _ y) →
    (∀ y : L, ∃ x : L, v (algebraMap L _ x) = algebraMap L _ y) →
    W.1.comap v.symm.toRingHom = W.1 →
  ∀ de : towerGaloisGroup₂ (kF (K := K) p) L A l (Set.range S) ≃ₜ* towerGaloisGroup₂ (kF (K := K) p) L A l (Set.range S),
    (∀ σ x, v (σ x) = de σ (v x)) →
  ∀ ze : ℕ → kF (K := K) p, twRoots (kF (K := K) p) l ze →
  ∀ si, twCan ze W si → ∀ b u : ℕ, ta (ze b) = ze b ^ u →
    ∃ z ∈ (Subgroup.zpowers (si ^ (l ^ b))).topologicalClosure, de si = si ^ u * z

def TwoLetterDeterminantLaw : Prop :=
  ∀ (l : ℕ) [Fact l.Prime] (F : Type) [Group F] [TopologicalSpace F] [IsTopologicalGroup F]
    [CompactSpace F] [T2Space F] [TotallyDisconnectedSpace F] (x : Fin 2 → F)
    (fi : List (Fin 2) → F → ℤ_[l]), HasNonzeroRiemannRochSpace.Setting l x → HasNonzeroRiemannRochSpace.IsWordCoordinateSystem l x fi →
  ∀ c : F, fi [0] c = 0 → fi [1] c = 0 → ∀ de : F ≃ₜ* F,
    fi [0, 1] (de c) =
      (fi [0] (de (x 0)) * fi [1] (de (x 1)) - fi [0] (de (x 1)) * fi [1] (de (x 0))) * fi [0, 1] c

def HomFromLinearCoordinates : Prop :=
  ∀ (l : ℕ) [Fact l.Prime] (F : Type) [Group F] [TopologicalSpace F] [IsTopologicalGroup F]
    [CompactSpace F] [T2Space F] [TotallyDisconnectedSpace F] (x : Fin 2 → F)
    (fi : List (Fin 2) → F → ℤ_[l]), HasNonzeroRiemannRochSpace.Setting l x → HasNonzeroRiemannRochSpace.IsWordCoordinateSystem l x fi →
  ∀ (b : ℕ) (lam : F →* Multiplicative (Fin 2 → ZMod (l ^ b))), Continuous lam →
  ∀ g : F, Multiplicative.toAdd (lam g) =
    ∑ j : Fin 2, (PadicInt.toZModPow b (fi [j] g) : ZMod (l ^ b)) • Multiplicative.toAdd (lam (x j))

end GenusOneDeterminantLaw
end G
end PadicSections
