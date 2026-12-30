import Mathlib
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.GenusOne.TwistStatements
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.GenusOne.LayerAtCusp

noncomputable section

open Pointwise

namespace PadicSections
namespace G
namespace GenusOneDeterminantLaw

open HR B GenusOneLevelSubgroup

def CuspCompatibleIsomorphism : Prop :=
  ∀ (p l : ℕ) [Fact l.Prime], p.Prime → l ≠ p →
  ∀ (k k' L L' A A' : Type) [Field k] [Field k'] [Field L] [Field L'] [Field A] [Field A'] [CharP k p] [CharP k' p]
    [Algebra k L] [Algebra k' L'] [Algebra L A] [Algebra L' A'] {n : ℕ} (h0 : 0 < n)
    (S : Fin n → HPlace k L) (S' : Fin n → HPlace k' L'), IsHyperbolicCurveData k L A 1 S → IsHyperbolicCurveData k' L' A' 1 S' →
  ∀ (b : ℕ), 3 ≤ l ^ b →
  ∀ (lam : towerGaloisGroup₂ k L A l (Set.range S) →* Multiplicative (Fin 2 → ZMod (l ^ b)))
    (lam' : towerGaloisGroup₂ k' L' A' l (Set.range S') →* Multiplicative (Fin 2 → ZMod (l ^ b)))
    (W : towerPlace k L A l (Set.range S)) (Wj : Fin n → towerPlace k L A l (Set.range S))
    (W' : towerPlace k' L' A' l (Set.range S')) (Wj' : Fin n → towerPlace k' L' A' l (Set.range S'))
    (Tr : Fin n → Tri k (kernelFixedField₂ lam) (Fin 2 → ZMod (l ^ b))) (Tr' : Fin n → Tri k' (kernelFixedField₂ lam') (Fin 2 → ZMod (l ^ b))),
    (∀ j, IsTwoCuspLayerTriple S ⟨0, h0⟩ j lam W (Wj j) (Tr j)) → (∀ j, IsTwoCuspLayerTriple S' ⟨0, h0⟩ j lam' W' (Wj' j) (Tr' j)) →
  ∀ si : k ≃+* k', (∀ j a, (Tr' j).z a = ((Tr j).z a).map si) →
  ∃ th : kernelFixedField₂ lam ≃+* kernelFixedField₂ lam', (∀ j, TriIso (Tr j) (Tr' j) si th) ∧
    ∀ (j : Fin n) (V : ValuationSubring (kernelFixedField₂ lam)),
      twOverSet k L {S j} _ V ↔ twOverSet k' L' {S' j} _ (V.comap th.symm.toRingHom)

def OpenSubgroupLayerAction : Prop :=
  ∀ (p l : ℕ) [Fact l.Prime], p.Prime → p ≠ l →
  ∀ (ka K : Type) [Field ka] [Finite ka] [CharP ka p] [Field K] [Algebra ka K], B.IsFunField ka K →
  ∀ {n : ℕ} (h0 : 0 < n) (L A : Type) [Field L] [Field A] [Algebra (HE.Cl K) L] [Algebra L A]
    (S : Fin n → HPlace (HE.Cl K) L), IsHyperbolicCurveData (HE.Cl K) L A 1 S →
  ∀ (b : ℕ), 3 ≤ l ^ b →
  ∀ (lam : towerGaloisGroup₂ (HE.Cl K) L A l (Set.range S) →* Multiplicative (Fin 2 → ZMod (l ^ b)))
    (W : towerPlace (HE.Cl K) L A l (Set.range S)) (Wj : Fin n → towerPlace (HE.Cl K) L A l (Set.range S))
    (Tr : Fin n → Tri (HE.Cl K) (kernelFixedField₂ lam) (Fin 2 → ZMod (l ^ b))),
    (∀ j, IsTwoCuspLayerTriple S ⟨0, h0⟩ j lam W (Wj j) (Tr j)) →
  ∀ G' : Subgroup (HE.GK K), IsOpen (G' : Set (HE.GK K)) →
    (∀ g ∈ G', ∀ j ta, Option.map (⇑g) ((Tr j).z ta) = (Tr j).z ta) →
  ∃ mA : G' → L ≃+* L, LA.IsSubgroupActionOnField S G' mA ∧
    ∀ g : G', ∃ gh : twT (HE.Cl K) L A l (Set.range S) ≃+* twT (HE.Cl K) L A l (Set.range S),
      (∀ x : L, gh (algebraMap L _ x) = algebraMap L _ (mA g x)) ∧ W.1.comap gh.symm.toRingHom = W.1 ∧
      (∀ (σ σ' : towerGaloisGroup₂ (HE.Cl K) L A l (Set.range S)), (∀ x, gh (σ x) = σ' (gh x)) → lam σ' = lam σ) ∧
      ∃ th : kernelFixedField₂ lam ≃+* kernelFixedField₂ lam, (∀ j, TriIso (Tr j) (Tr j) (g : HE.GK K).toRingEquiv th) ∧
        ∀ x : kernelFixedField₂ lam, gh (x : twT (HE.Cl K) L A l (Set.range S)) = (th x : twT (HE.Cl K) L A l (Set.range S))

def SemilinearAutActsByDeterminant : Prop :=
  ∀ (p l : ℕ) [Fact l.Prime], p.Prime → p ≠ l →
  ∀ (K : Type) [Field K] [CharP K p] (L A : Type) [Field L] [Field A] [Algebra (kF (K := K) p) L] [Algebra L A]
    (S : Fin 1 → HPlace (kF (K := K) p) L), IsHyperbolicCurveData (kF (K := K) p) L A 1 S →
  ∀ (b : ℕ), 3 ≤ l ^ b →
  ∀ (lam : towerGaloisGroup₂ (kF (K := K) p) L A l (Set.range S) →* Multiplicative (Fin 2 → ZMod (l ^ b)))
    (W Ws : towerPlace (kF (K := K) p) L A l (Set.range S)) (Tr : Tri (kF (K := K) p) (kernelFixedField₂ lam) (Fin 2 → ZMod (l ^ b))),
    IsTwoCuspLayerTriple S 0 0 lam W Ws Tr →
  ∀ (ta : kF (K := K) p ≃+* kF (K := K) p)
    (v : twT (kF (K := K) p) L A l (Set.range S) ≃+* twT (kF (K := K) p) L A l (Set.range S)),
    (∀ c : kF (K := K) p, v (algebraMap L _ (algebraMap _ L c)) = algebraMap L _ (algebraMap _ L (ta c))) →
    (∀ x : L, ∃ y : L, v (algebraMap L _ x) = algebraMap L _ y) →
    (∀ y : L, ∃ x : L, v (algebraMap L _ x) = algebraMap L _ y) →
    W.1.comap v.symm.toRingHom = W.1 →
  ∀ rh : Matrix (Fin 2) (Fin 2) (ZMod (l ^ b)),
    (∀ (σ σ' : towerGaloisGroup₂ (kF (K := K) p) L A l (Set.range S)), (∀ x, v (σ x) = σ' (v x)) →
      Multiplicative.toAdd (lam σ') = rh.mulVec (Multiplicative.toAdd (lam σ))) →
  ∀ ze : ℕ → kF (K := K) p, twRoots (kF (K := K) p) l ze → ta (ze b) = ze b ^ rh.det.val

end GenusOneDeterminantLaw
end G
end PadicSections
