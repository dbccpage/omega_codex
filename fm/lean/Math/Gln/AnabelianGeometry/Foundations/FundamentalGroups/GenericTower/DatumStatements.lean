import Mathlib
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.GenericTower.CharacterDatum
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.GenericTower.GaloisStatements

noncomputable section

namespace PadicSections
namespace G

open B

def twSdDat {k L A : Type} [Field k] [Field L] [Algebra k L] [Field A] [Algebra L A] (l : ℕ)
    (S : Set (HPlace k L)) (hc : CompactSpace (towerGaloisGroup₂ k L A l S))
    (ht : TotallyDisconnectedSpace (towerGaloisGroup₂ k L A l S))
    (hp : ∀ N : Subgroup (towerGaloisGroup₂ k L A l S), N.Normal → IsOpen (N : Set (towerGaloisGroup₂ k L A l S)) →
      ∃ a : ℕ, N.index = l ^ a)
    (hf : ∃ s : Finset (towerGaloisGroup₂ k L A l S),
      (Subgroup.closure (↑s : Set (towerGaloisGroup₂ k L A l S))).topologicalClosure = ⊤)
    (r : ℕ) (de : towerGaloisGroup₂ k L A l S) (c : Fin r → towerGaloisGroup₂ k L A l S) : SdDatum l where
  E := towerGaloisGroup₂ k L A l S
  cpt := hc
  tds := ht
  proL := hp
  fg := hf
  r := r
  de := de
  c := c

def twDatHyp {k L A : Type} [Field k] [Field L] [Algebra k L] [Field A] [Algebra L A] (l : ℕ)
    (S : Set (HPlace k L)) (x : HPlace k L) (z : ℕ → k) (W : towerPlace k L A l (insert x S)) (r : ℕ)
    (Wc : Fin r → towerPlace k L A l (insert x S)) (de : towerGaloisGroup₂ k L A l (insert x S))
    (c : Fin r → towerGaloisGroup₂ k L A l (insert x S)) : Prop :=
  twTowHyp k L A l S ∧ x ∉ S ∧ twRoots k l z ∧ W.1.comap (algebraMap L _) = x.1 ∧
    (∀ i, ∃ V ∈ S, (Wc i).1.comap (algebraMap L _) = V.1) ∧
    (∀ V ∈ S, ∃! i, (Wc i).1.comap (algebraMap L _) = V.1) ∧
    twCan z W de ∧ (∀ i, twCan z (Wc i) (c i))

def TowerGroupTopologicallyFG : Prop :=
  ∀ (k L A : Type) [Field k] [Field L] [Algebra k L] [Field A] [Algebra L A] (l : ℕ)
    (S : Set (HPlace k L)) (x : HPlace k L), twTowHyp k L A l S → x ∉ S →
    ∃ s : Finset (towerGaloisGroup₂ k L A l (insert x S)),
      (Subgroup.closure (↑s : Set (towerGaloisGroup₂ k L A l (insert x S)))).topologicalClosure = ⊤

def TowerRestrictionKernel₂ : Prop :=
  ∀ (k L A : Type) [Field k] [Field L] [Algebra k L] [Field A] [Algebra L A] (l : ℕ)
    (S S' : Set (HPlace k L)), twBase k L A l → S ⊆ S' →
    ∀ g : towerGaloisGroup₂ k L A l S',
      (∀ (y : twT k L A l S) (y' : twT k L A l S'), (y' : A) = (y : A) →
        ((g y' : twT k L A l S') : A) = (y' : A)) ↔
      g ∈ (Subgroup.closure (⋃ W : towerPlace k L A l S', ⋃ (_ : ∃ V ∈ S' \ S,
        W.1.comap (algebraMap L _) = V.1), (twStab W : Set (towerGaloisGroup₂ k L A l S')))).topologicalClosure

def HoldsForTowerDatum (P : (l : ℕ) → SdDatum l → Prop) : Prop :=
  ∀ (k L A : Type) [Field k] [Field L] [Algebra k L] [Field A] [Algebra L A] (l : ℕ)
    (S : Set (HPlace k L)) (x : HPlace k L) (z : ℕ → k) (W : towerPlace k L A l (insert x S)) (r : ℕ)
    (Wc : Fin r → towerPlace k L A l (insert x S)) (de : towerGaloisGroup₂ k L A l (insert x S))
    (c : Fin r → towerGaloisGroup₂ k L A l (insert x S)) (hc ht hp hf),
    twDatHyp l S x z W r Wc de c → P l (twSdDat l (insert x S) hc ht hp hf r de c)

def TwFrC : Prop := HoldsForTowerDatum fun _ D => freeRankFormulaByCharacters D

def TwResC : Prop := HoldsForTowerDatum fun _ D => sdRes D

def DatumNormProperty : Prop := HoldsForTowerDatum fun _ D => sdNm D

def TowerDatumRankCondition : Prop := HoldsForTowerDatum fun _ D => characterLiftRankFormula D

def TowerQuotientByInertia : Prop :=
  ∀ (k L A : Type) [Field k] [Field L] [Algebra k L] [Field A] [Algebra L A] (l : ℕ)
    (S : Set (HPlace k L)) (x : HPlace k L) (z : ℕ → k) (W : towerPlace k L A l (insert x S)) (r : ℕ)
    (Wc : Fin r → towerPlace k L A l (insert x S)) (de : towerGaloisGroup₂ k L A l (insert x S))
    (c : Fin r → towerGaloisGroup₂ k L A l (insert x S)) (hc ht hp hf),
    twDatHyp l S x z W r Wc de c →
    (sdJ (twSdDat l (insert x S) hc ht hp hf r de c) : Subgroup (towerGaloisGroup₂ k L A l (insert x S))) =
      (Subgroup.normalClosure (twStab W : Set (towerGaloisGroup₂ k L A l (insert x S)))).topologicalClosure ∧
    ∃ eb : DatumQuotientGroup (twSdDat l (insert x S) hc ht hp hf r de c) ≃ₜ* towerGaloisGroup₂ k L A l S,
      ∀ (g : towerGaloisGroup₂ k L A l (insert x S)) (y : twT k L A l S) (y' : twT k L A l (insert x S)),
        (y' : A) = (y : A) →
        ((eb (QuotientGroup.mk g) y : twT k L A l S) : A) = ((g y' : twT k L A l (insert x S)) : A)

end G
end PadicSections

end
