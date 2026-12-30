import Mathlib
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.GenericTower.DatumAxioms
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.TowerInstance.Statement

noncomputable section

namespace PadicSections
namespace G

open B

def existsRootOfParameterUpToUnit : Prop :=
  ∀ (k L A : Type) [Field k] [Field L] [Algebra k L] [Field A] [Algebra L A] (l b : ℕ)
    (S : Set (HPlace k L)), twTowHyp k L A l S →
    ∀ (W : towerPlace k L A l S), twOverSet k L S _ W.1 →
    ∀ (V : HPlace k L), W.1.comap (algebraMap L _) = V.1 → ∀ t : L, IsUnif V t →
      ∃ y : twT k L A l S, y ≠ 0 ∧ W.1.valuation (y ^ (l ^ b) * algebraMap L _ t ^ (-1 : ℤ)) = 1

def ccK2ResL : Prop :=
  ∀ (k L A : Type) [Field k] [Field L] [Algebra k L] [Field A] [Algebra L A] (l b N : ℕ)
    (S : Fin N → HPlace k L), twTowHyp k L A l (Set.range S) → Function.Injective S →
    ∀ ze : k, IsPrimitiveRoot ze (l ^ b) →
    ∀ (W : Fin N → towerPlace k L A l (Set.range S)) (si : Fin N → towerGaloisGroup₂ k L A l (Set.range S)),
      (∀ i, (W i).1.comap (algebraMap L _) = (S i).1 ∧ FrattiniFrame.IsCanonicalGeneratorAtLevel l b ze (W i) (si i)) →
      (∀ ch : towerGaloisGroup₂ k L A l (Set.range S) →* Multiplicative (ZMod (l ^ b)),
        IsOpen (ch.ker : Set (towerGaloisGroup₂ k L A l (Set.range S))) →
        ∑ i, Multiplicative.toAdd (ch (si i)) = 0) ∧
      ∀ i j, i ≠ j → ∃ ch : towerGaloisGroup₂ k L A l (Set.range S) →* Multiplicative (ZMod (l ^ b)),
        IsOpen (ch.ker : Set (towerGaloisGroup₂ k L A l (Set.range S))) ∧
        Multiplicative.toAdd (ch (si i)) = 1 ∧ Multiplicative.toAdd (ch (si j)) = -1 ∧
        ∀ k', k' ≠ i → k' ≠ j → Multiplicative.toAdd (ch (si k')) = 0

namespace HR

section RamificationCanonicalGenerators

variable {p l n : ℕ} {K : Type} [Field K] {E0 : Type} [Group E0] [TopologicalSpace E0]
  [IsTopologicalGroup E0] {π : E0 →* HE.GK K} {c0 : Fin n → π.ker} {S : Set (ValuationSubring K)}
  {PL : Set (ValuationSubring (HE.Cl K))} {C : CurveFamilyAnyGenus p l n K π} {Gla : ℕ → ℕ → Subgroup (HE.GK K)}

def ccCanSet {Gp : Subgroup (HE.GK K)} (T : VcTowG p l n K E0 π c0 S PL C Gp)
    (ze : ℕ → ValuationSubring (HE.Cl K) → kF (K := K) p) (b r : ℕ) (x : PlaceTuplePoints C r)
    (al : puncturedTowerGaloisGroup (l := l) C x.1 x.2.2 ≃ₜ* (T.pr r).ker) (i : Fin (n + r)) : Set (T.pr r).ker :=
  {g | ∃ (W : towerPlace (kF (K := K) p) (C.L x.1) (C.A x.1) l (FrattiniFrame.labelledPlaces (C.S x.1) x.2.2))
      (si : puncturedTowerGaloisGroup (l := l) C x.1 x.2.2),
    W.1.comap (algebraMap (C.L x.1) _) = (Fin.append (C.S x.1) x.2.2 i).1 ∧
    FrattiniFrame.IsCanonicalGeneratorAtLevel l b (ze b x.1) W si ∧ al si = g}

variable (T : VcTowG p l n K E0 π c0 S PL C (Gla 1 1)) (m b : ℕ) [Fact l.Prime] (PP : ValuationSubring Qb)

def conjWitnessCanonicalGenerators (ka : Type) [Field ka] [Algebra ka K] (ze : ℕ → ValuationSubring (HE.Cl K) → kF (K := K) p) :
    Prop :=
  CcHyp T PP ka ze → 1 ≤ m → 1 ≤ b → ∀ r x al ph e, T.Wt r x al ph e →
    ∀ y ∈ (ccHs T Gla m b r).comap (T.pr r), ∃ x' al' ph' e', T.Wt r x' al' ph' e' ∧
      ∀ i, ccCanSet T ze b r x' al' i = (towerKernelConjEquiv T r y) '' ccCanSet T ze b r x al i

end RamificationCanonicalGenerators

end HR
end G
end PadicSections

end
