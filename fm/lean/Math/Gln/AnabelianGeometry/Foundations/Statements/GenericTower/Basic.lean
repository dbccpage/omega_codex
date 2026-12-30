import Mathlib
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.GenericTower.Basic

noncomputable section

namespace PadicSections
namespace G

open B

section Seams

variable {k L A k' L' A' : Type} [Field k] [Field L] [Algebra k L] [Field A] [Algebra L A]
  [Field k'] [Field L'] [Algebra k' L'] [Field A'] [Algebra L' A'] {l : ℕ}

def fixedPlacesOfTowerAut {S : Set (HPlace k L)} (ph : twT k L A l S ≃+* twT k L A l S) : Set (HPlace k L) :=
  {V | ∀ x y : L, ph (algebraMap L _ x) = algebraMap L _ y → (x ∈ V.1 ↔ y ∈ V.1)}

def matchFixedPlaceCountAt : Prop :=
  ∀ (Q : ℕ) (ph : twT k L A l ∅ ≃+* twT k L A l ∅) (ps : twT k' L' A' l ∅ ≃+* twT k' L' A' l ∅)
    (al : towerGaloisGroup₂ k L A l ∅ ≃ₜ* towerGaloisGroup₂ k' L' A' l ∅), twMatch ∅ ∅ Q ph ps al →
    (fixedPlacesOfTowerAut ph).Finite ∧ (fixedPlacesOfTowerAut ps).Finite ∧ (fixedPlacesOfTowerAut ph).ncard = (fixedPlacesOfTowerAut ps).ncard

def matchFixedPlaceTransferAt : Prop :=
  ∀ (S : Set (HPlace k L)) (S' : Set (HPlace k' L')) (Q : ℕ)
    (ph : twT k L A l S ≃+* twT k L A l S) (ps : twT k' L' A' l S' ≃+* twT k' L' A' l S')
    (al : towerGaloisGroup₂ k L A l S ≃ₜ* towerGaloisGroup₂ k' L' A' l S'), twMatch S S' Q ph ps al →
    (∃ W : towerPlace k L A l S, ¬ twOverSet k L S _ W.1 ∧ W.1.comap ph.toRingHom = W.1) →
    ∃ W' : towerPlace k' L' A' l S', ¬ twOverSet k' L' S' _ W'.1 ∧ W'.1.comap ps.toRingHom = W'.1

abbrev towerLayerField {S : Set (HPlace k L)} (H : Subgroup (towerGaloisGroup₂ k L A l S)) : Type :=
  IntermediateField.fixedField H

def layerConstantAlgebra {S : Set (HPlace k L)} (H : Subgroup (towerGaloisGroup₂ k L A l S)) : Algebra k (towerLayerField H) :=
  RingHom.toAlgebra ((algebraMap L (towerLayerField H)).comp (algebraMap k L))

def matchGenusTorsionRanksAt : Prop :=
  ∀ (S : Set (HPlace k L)) (S' : Set (HPlace k' L')) (Q : ℕ)
    (ph : twT k L A l S ≃+* twT k L A l S) (ps : twT k' L' A' l S' ≃+* twT k' L' A' l S')
    (al : towerGaloisGroup₂ k L A l S ≃ₜ* towerGaloisGroup₂ k' L' A' l S'), twMatch S S' Q ph ps al →
    ∀ (p : ℕ), CharP k p → ∀ H : Subgroup (towerGaloisGroup₂ k L A l S), IsOpen (H : Set (towerGaloisGroup₂ k L A l S)) →
      letI := layerConstantAlgebra H
      letI := layerConstantAlgebra (H.map al.toMulEquiv.toMonoidHom)
      (∀ g : ℤ, IsGenus k (towerLayerField H) g ↔ IsGenus k' (towerLayerField (H.map al.toMulEquiv.toMonoidHom)) g) ∧
      Nat.card (Pic0Tors k (towerLayerField H) p) =
        Nat.card (Pic0Tors k' (towerLayerField (H.map al.toMulEquiv.toMonoidHom)) p) ∧
      Nat.card (Pic0Tors k (towerLayerField H) l) =
        Nat.card (Pic0Tors k' (towerLayerField (H.map al.toMulEquiv.toMonoidHom)) l)

def towerIsoLiesOver {S S₁ : Set (HPlace k L)} {S' S₁' : Set (HPlace k' L')}
    (alp : towerGaloisGroup₂ k L A l S₁ ≃ₜ* towerGaloisGroup₂ k' L' A' l S₁') (al : towerGaloisGroup₂ k L A l S ≃ₜ* towerGaloisGroup₂ k' L' A' l S') :
    Prop :=
  ∀ (gp : towerGaloisGroup₂ k L A l S₁) (g : towerGaloisGroup₂ k L A l S),
    (∀ (y : A) (hp : y ∈ twT k L A l S₁) (h : y ∈ twT k L A l S),
      ((gp ⟨y, hp⟩ : twT k L A l S₁) : A) = g ⟨y, h⟩) →
    ∀ (y : A') (hp : y ∈ twT k' L' A' l S₁') (h : y ∈ twT k' L' A' l S'),
      ((alp gp ⟨y, hp⟩ : twT k' L' A' l S₁') : A') = al g ⟨y, h⟩

def matchExtendsByPlaceAt : Prop :=
  ∀ (S : Set (HPlace k L)) (S' : Set (HPlace k' L')) (Q : ℕ)
    (ph : twT k L A l S ≃+* twT k L A l S) (ps : twT k' L' A' l S' ≃+* twT k' L' A' l S')
    (al : towerGaloisGroup₂ k L A l S ≃ₜ* towerGaloisGroup₂ k' L' A' l S'), twMatch S S' Q ph ps al →
    ∀ x : HPlace k L, x ∉ S → ∃ (x' : HPlace k' L') (s : ℕ), x' ∉ S' ∧ 1 ≤ s ∧
      ∃ (php : twT k L A l (insert x S) ≃+* twT k L A l (insert x S))
        (psp : twT k' L' A' l (insert x' S') ≃+* twT k' L' A' l (insert x' S'))
        (alp : towerGaloisGroup₂ k L A l (insert x S) ≃ₜ* towerGaloisGroup₂ k' L' A' l (insert x' S')),
        twMatch (insert x S) (insert x' S') (Q ^ s) php psp alp ∧ towerIsoLiesOver alp al

end Seams

section MatchRestrictionToLayer

variable {k L A k' L' A' : Type} [Field k] [Field L] [Algebra k L] [Field A] [Algebra L A]
  [Field k'] [Field L'] [Algebra k' L'] [Field A'] [Algebra L' A'] {l : ℕ}

def layerAmbientAlgebra {S : Set (HPlace k L)} (H : Subgroup (towerGaloisGroup₂ k L A l S)) : Algebra (towerLayerField H) A :=
  RingHom.toAlgebra ((twT k L A l S).val.toRingHom.comp (IntermediateField.fixedField H).val.toRingHom)

def matchRestrictsToLayerAt : Prop :=
  ∀ (S : Set (HPlace k L)) (S' : Set (HPlace k' L')) (Q : ℕ)
    (ph : twT k L A l S ≃+* twT k L A l S) (ps : twT k' L' A' l S' ≃+* twT k' L' A' l S')
    (al : towerGaloisGroup₂ k L A l S ≃ₜ* towerGaloisGroup₂ k' L' A' l S'), twMatch S S' Q ph ps al →
    ∀ H : Subgroup (towerGaloisGroup₂ k L A l S), IsOpen (H : Set (towerGaloisGroup₂ k L A l S)) →
      (∀ y : twT k L A l S, y ∈ IntermediateField.fixedField H ↔
        ph y ∈ IntermediateField.fixedField H) →
      letI := layerConstantAlgebra H
      letI := layerAmbientAlgebra H
      letI := layerConstantAlgebra (H.map al.toMulEquiv.toMonoidHom)
      letI := layerAmbientAlgebra (H.map al.toMulEquiv.toMonoidHom)
      (∃ g : ℤ, 2 ≤ g ∧ IsGenus k (towerLayerField H) g) →
      ∃ (phH : twT k (towerLayerField H) A l ∅ ≃+* twT k (towerLayerField H) A l ∅)
        (psH : twT k' (towerLayerField (H.map al.toMulEquiv.toMonoidHom)) A' l ∅ ≃+*
          twT k' (towerLayerField (H.map al.toMulEquiv.toMonoidHom)) A' l ∅)
        (alH : towerGaloisGroup₂ k (towerLayerField H) A l ∅ ≃ₜ* towerGaloisGroup₂ k' (towerLayerField (H.map al.toMulEquiv.toMonoidHom)) A' l ∅),
        twMatch ∅ ∅ Q phH psH alH ∧
        (∀ (y : A) (h₁ : y ∈ twT k (towerLayerField H) A l ∅) (h₂ : y ∈ twT k L A l S),
          ((phH ⟨y, h₁⟩ : twT k (towerLayerField H) A l ∅) : A) = ph ⟨y, h₂⟩) ∧
        (∀ (y : A') (h₁ : y ∈ twT k' (towerLayerField (H.map al.toMulEquiv.toMonoidHom)) A' l ∅)
          (h₂ : y ∈ twT k' L' A' l S'),
          ((psH ⟨y, h₁⟩ : twT k' (towerLayerField (H.map al.toMulEquiv.toMonoidHom)) A' l ∅) : A') =
            ps ⟨y, h₂⟩) ∧
        ∀ (gH : towerGaloisGroup₂ k (towerLayerField H) A l ∅) (g : towerGaloisGroup₂ k L A l S), g ∈ H →
          (∀ (y : A) (h₁ : y ∈ twT k (towerLayerField H) A l ∅) (h₂ : y ∈ twT k L A l S),
            ((gH ⟨y, h₁⟩ : twT k (towerLayerField H) A l ∅) : A) = g ⟨y, h₂⟩) →
          ∀ (y : A') (h₁ : y ∈ twT k' (towerLayerField (H.map al.toMulEquiv.toMonoidHom)) A' l ∅)
            (h₂ : y ∈ twT k' L' A' l S'),
            ((alH gH ⟨y, h₁⟩ : twT k' (towerLayerField (H.map al.toMulEquiv.toMonoidHom)) A' l ∅) : A') =
              al g ⟨y, h₂⟩

end MatchRestrictionToLayer


section TowerMatchProperties

variable {k L A k' L' A' : Type} [Field k] [Field L] [Algebra k L] [Field A] [Algebra L A]
  [Field k'] [Field L'] [Algebra k' L'] [Field A'] [Algebra L' A'] {l : ℕ}

def matchTwistStableAt : Prop :=
  ∀ (S : Set (HPlace k L)) (S' : Set (HPlace k' L')) (Q : ℕ)
    (ph : twT k L A l S ≃+* twT k L A l S) (ps : twT k' L' A' l S' ≃+* twT k' L' A' l S')
    (al : towerGaloisGroup₂ k L A l S ≃ₜ* towerGaloisGroup₂ k' L' A' l S'), twMatch S S' Q ph ps al →
    ∀ (ga : towerGaloisGroup₂ k L A l S) (s : ℕ), 1 ≤ s →
      twMatch S S' (Q ^ s) ((ph ^ s).trans ga.toRingEquiv) ((ps ^ s).trans (al ga).toRingEquiv) al

def matchSymmetricAt : Prop :=
  ∀ (S : Set (HPlace k L)) (S' : Set (HPlace k' L')) (Q : ℕ)
    (ph : twT k L A l S ≃+* twT k L A l S) (ps : twT k' L' A' l S' ≃+* twT k' L' A' l S')
    (al : towerGaloisGroup₂ k L A l S ≃ₜ* towerGaloisGroup₂ k' L' A' l S'), twMatch S S' Q ph ps al →
    twMatch S' S Q ps ph al.symm

end TowerMatchProperties

def matchFixedPlaceCount : Prop :=
  ∀ (k L A k' L' A' : Type) [Field k] [Field L] [Algebra k L] [Field A] [Algebra L A]
    [Field k'] [Field L'] [Algebra k' L'] [Field A'] [Algebra L' A'] (l : ℕ),
    matchFixedPlaceCountAt (k := k) (L := L) (A := A) (k' := k') (L' := L') (A' := A') (l := l)

def matchFixedPlaceTransfer : Prop :=
  ∀ (k L A k' L' A' : Type) [Field k] [Field L] [Algebra k L] [Field A] [Algebra L A]
    [Field k'] [Field L'] [Algebra k' L'] [Field A'] [Algebra L' A'] (l : ℕ),
    matchFixedPlaceTransferAt (k := k) (L := L) (A := A) (k' := k') (L' := L') (A' := A') (l := l)

def matchGenusTorsionRanks : Prop :=
  ∀ (k L A k' L' A' : Type) [Field k] [Field L] [Algebra k L] [Field A] [Algebra L A]
    [Field k'] [Field L'] [Algebra k' L'] [Field A'] [Algebra L' A'] (l : ℕ),
    matchGenusTorsionRanksAt (k := k) (L := L) (A := A) (k' := k') (L' := L') (A' := A') (l := l)

def matchExtendsByPlace : Prop :=
  ∀ (k L A k' L' A' : Type) [Field k] [Field L] [Algebra k L] [Field A] [Algebra L A]
    [Field k'] [Field L'] [Algebra k' L'] [Field A'] [Algebra L' A'] (l : ℕ),
    matchExtendsByPlaceAt (k := k) (L := L) (A := A) (k' := k') (L' := L') (A' := A') (l := l)

def matchRestrictsToLayer : Prop :=
  ∀ (k L A k' L' A' : Type) [Field k] [Field L] [Algebra k L] [Field A] [Algebra L A]
    [Field k'] [Field L'] [Algebra k' L'] [Field A'] [Algebra L' A'] (l : ℕ),
    matchRestrictsToLayerAt (k := k) (L := L) (A := A) (k' := k') (L' := L') (A' := A') (l := l)

def matchTwistStable : Prop :=
  ∀ (k L A k' L' A' : Type) [Field k] [Field L] [Algebra k L] [Field A] [Algebra L A]
    [Field k'] [Field L'] [Algebra k' L'] [Field A'] [Algebra L' A'] (l : ℕ),
    matchTwistStableAt (k := k) (L := L) (A := A) (k' := k') (L' := L') (A' := A') (l := l)

def matchSymmetric : Prop :=
  ∀ (k L A k' L' A' : Type) [Field k] [Field L] [Algebra k L] [Field A] [Algebra L A]
    [Field k'] [Field L'] [Algebra k' L'] [Field A'] [Algebra L' A'] (l : ℕ),
    matchSymmetricAt (k := k) (L := L) (A := A) (k' := k') (L' := L') (A' := A') (l := l)

end G
end PadicSections

end
