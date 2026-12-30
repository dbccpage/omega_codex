import Mathlib
import Gln.AnabelianGeometry.Foundations.Statements.GenericTower.Basic
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.GenericTower.DatumAxioms
import Gln.AnabelianGeometry.Foundations.Statements.PRank.TorsionClassNumbers
import Gln.AnabelianGeometry.Foundations.Curves.PRank.FiniteFieldModel

noncomputable section

namespace PadicSections
namespace G

open B PadicSections.K AbsoluteGrothendieck.ClassGroupPTorsion

section PtDefs

variable {k L A : Type} [Field k] [Field L] [Algebra k L] [Field A] [Algebra L A] {l : ℕ}

def towerLayerFixedPlaces {S : Set (HPlace k L)} (H : Subgroup (towerGaloisGroup₂ k L A l S))
    (σ : twT k L A l S ≃+* twT k L A l S) : Set (@HPlace k (towerLayerField H) _ _ (layerConstantAlgebra H)) :=
  {V | ∀ x y : towerLayerField H, σ (x : twT k L A l S) = (y : twT k L A l S) → (x ∈ V.1 ↔ y ∈ V.1)}

def ptOverS {S : Set (HPlace k L)} (H : Subgroup (towerGaloisGroup₂ k L A l S))
    (V : @HPlace k (towerLayerField H) _ _ (layerConstantAlgebra H)) : Prop :=
  ∃ U ∈ S, V.1.comap (algebraMap L (towerLayerField H)) = U.1

def ptStab {S : Set (HPlace k L)} (H : Subgroup (towerGaloisGroup₂ k L A l S))
    (σ : twT k L A l S ≃+* twT k L A l S) : Prop :=
  ∀ y : twT k L A l S, y ∈ IntermediateField.fixedField H ↔ σ y ∈ IntermediateField.fixedField H

def ptBig {S : Set (HPlace k L)} (H : Subgroup (towerGaloisGroup₂ k L A l S)) : Prop :=
  ∃ g : ℤ, 2 ≤ g ∧ @IsGenus k (towerLayerField H) _ _ (layerConstantAlgebra H) g

def unramifiedHomZMod {S : Set (HPlace k L)} (H : Subgroup (towerGaloisGroup₂ k L A l S)) : Type :=
  {χ : H →* Multiplicative (ZMod l) // IsOpen {x : H | χ x = 1} ∧
    ∀ I ∈ towerInertiaGroupsOverSet l S, ∀ x : H, (x : towerGaloisGroup₂ k L A l S) ∈ I → χ x = 1}

def ptReps {G : Type} [Group G] (H N : Subgroup G) (R : Finset G) : Prop :=
  (∀ g ∈ R, g ∈ H) ∧ ∀ h ∈ H, ∃! g, g ∈ R ∧ g⁻¹ * h ∈ N

end PtDefs

section PtLeaves

variable {k L A k' L' A' : Type} [Field k] [Field L] [Algebra k L] [Field A] [Algebra L A]
  [Field k'] [Field L'] [Algebra k' L'] [Field A'] [Algebra L' A'] {l : ℕ}

def ptFunAt : Prop :=
  ∀ S : Set (HPlace k L), twTowHyp k L A l S → ∀ H : Subgroup (towerGaloisGroup₂ k L A l S),
    IsOpen (H : Set (towerGaloisGroup₂ k L A l S)) →
    letI := layerConstantAlgebra H
    IsFunField k (towerLayerField H) ∧ ∃ g : ℕ, IsGenus k (towerLayerField H) g ∧ ∀ g' : ℤ, IsGenus k (towerLayerField H) g' → g' = g

def kummerPicTorsionCountAt : Prop :=
  ∀ S : Set (HPlace k L), twTowHyp k L A l S → ∀ H : Subgroup (towerGaloisGroup₂ k L A l S),
    IsOpen (H : Set (towerGaloisGroup₂ k L A l S)) →
    letI := layerConstantAlgebra H
    Nat.card (unramifiedHomZMod H) = Nat.card (Pic0Tors k (towerLayerField H) l)

def unramifiedHomCountInvariantAt : Prop :=
  ∀ (S : Set (HPlace k L)) (S' : Set (HPlace k' L')) (Q : ℕ)
    (ph : twT k L A l S ≃+* twT k L A l S) (ps : twT k' L' A' l S' ≃+* twT k' L' A' l S')
    (al : towerGaloisGroup₂ k L A l S ≃ₜ* towerGaloisGroup₂ k' L' A' l S'), twMatch S S' Q ph ps al →
    ∀ H : Subgroup (towerGaloisGroup₂ k L A l S), IsOpen (H : Set (towerGaloisGroup₂ k L A l S)) →
      Nat.card (unramifiedHomZMod H) = Nat.card (unramifiedHomZMod (H.map al.toMulEquiv.toMonoidHom))

def ptDeepAt : Prop :=
  ∀ (S : Set (HPlace k L)) (S' : Set (HPlace k' L')) (Q : ℕ)
    (ph : twT k L A l S ≃+* twT k L A l S) (ps : twT k' L' A' l S' ≃+* twT k' L' A' l S')
    (al : towerGaloisGroup₂ k L A l S ≃ₜ* towerGaloisGroup₂ k' L' A' l S'), twMatch S S' Q ph ps al →
    ∀ H : Subgroup (towerGaloisGroup₂ k L A l S), IsOpen (H : Set (towerGaloisGroup₂ k L A l S)) →
      ∃ N ≤ H, N.Normal ∧ IsOpen (N : Set (towerGaloisGroup₂ k L A l S)) ∧ ptStab N ph ∧ ptBig N

open Classical in
def ptMapAt : Prop :=
  ∀ (S : Set (HPlace k L)) (S' : Set (HPlace k' L')) (Q : ℕ)
    (ph : twT k L A l S ≃+* twT k L A l S) (ps : twT k' L' A' l S' ≃+* twT k' L' A' l S')
    (al : towerGaloisGroup₂ k L A l S ≃ₜ* towerGaloisGroup₂ k' L' A' l S'), twMatch S S' Q ph ps al →
    ∀ H : Subgroup (towerGaloisGroup₂ k L A l S), IsOpen (H : Set (towerGaloisGroup₂ k L A l S)) →
      IsOpen ((H.map al.toMulEquiv.toMonoidHom : Subgroup _) : Set (towerGaloisGroup₂ k' L' A' l S')) ∧
      (H.Normal → (H.map al.toMulEquiv.toMonoidHom).Normal) ∧
      (∀ t : ℕ, 1 ≤ t → ptStab H (ph ^ t) → ptStab (H.map al.toMulEquiv.toMonoidHom) (ps ^ t)) ∧
      (∀ N ≤ H, N.Normal → IsOpen (N : Set (towerGaloisGroup₂ k L A l S)) →
        ∃ R : Finset (towerGaloisGroup₂ k L A l S), R.Nonempty ∧ ptReps H N R ∧
          ptReps (H.map al.toMulEquiv.toMonoidHom) (N.map al.toMulEquiv.toMonoidHom) (R.image al))

def ptStabTwAt : Prop :=
  ∀ (S : Set (HPlace k L)) (Q : ℕ) (ph : twT k L A l S ≃+* twT k L A l S), twFrob Q ph →
    ∀ N : Subgroup (towerGaloisGroup₂ k L A l S), N.Normal → ptStab N ph →
      ∀ (ga : towerGaloisGroup₂ k L A l S) (t : ℕ), 1 ≤ t → ptStab N ((ph ^ t).trans ga.toRingEquiv)

def ptFixIdAt : Prop :=
  ∀ (S : Set (HPlace k L)) (H : Subgroup (towerGaloisGroup₂ k L A l S)) (σ : twT k L A l S ≃+* twT k L A l S),
    letI := layerConstantAlgebra H
    letI := layerAmbientAlgebra H
    ∀ phH : twT k (towerLayerField H) A l ∅ ≃+* twT k (towerLayerField H) A l ∅,
      (∀ (y : A) (h₁ : y ∈ twT k (towerLayerField H) A l ∅) (h₂ : y ∈ twT k L A l S),
        ((phH ⟨y, h₁⟩ : twT k (towerLayerField H) A l ∅) : A) = σ ⟨y, h₂⟩) →
      fixedPlacesOfTowerAut phH = towerLayerFixedPlaces H σ

def ptAvgAt : Prop :=
  ∀ (S : Set (HPlace k L)) (Q : ℕ) (σ : twT k L A l S ≃+* twT k L A l S), twTowHyp k L A l S →
    twFrob Q σ → ∀ H N : Subgroup (towerGaloisGroup₂ k L A l S), N ≤ H → N.Normal →
      IsOpen (N : Set (towerGaloisGroup₂ k L A l S)) → ptStab H σ → ptStab N σ →
      ∀ R : Finset (towerGaloisGroup₂ k L A l S), ptReps H N R →
        (∀ g ∈ R, (towerLayerFixedPlaces N (σ.trans g.toRingEquiv)).Finite) →
        (towerLayerFixedPlaces H σ).Finite ∧
          (towerLayerFixedPlaces H σ).ncard * R.card = ∑ g ∈ R, (towerLayerFixedPlaces N (σ.trans g.toRingEquiv)).ncard

def commonFrobeniusModelsAt : Prop :=
  ∀ (S : Set (HPlace k L)) (S' : Set (HPlace k' L')) (Q : ℕ)
    (ph : twT k L A l S ≃+* twT k L A l S) (ps : twT k' L' A' l S' ≃+* twT k' L' A' l S')
    (al : towerGaloisGroup₂ k L A l S ≃ₜ* towerGaloisGroup₂ k' L' A' l S'), twMatch S S' Q ph ps al →
    ∀ (p : ℕ), CharP k p → ∀ H : Subgroup (towerGaloisGroup₂ k L A l S), IsOpen (H : Set (towerGaloisGroup₂ k L A l S)) →
      letI := layerConstantAlgebra H
      letI := layerConstantAlgebra (H.map al.toMulEquiv.toMonoidHom)
      p.Prime ∧ CharP k' p ∧ ∃ t : ℕ, 1 ≤ t ∧ ptStab H (ph ^ t) ∧
        ∃ (o : PadicSections.O.FrobeniusModel p k (towerLayerField H))
          (o' : PadicSections.O.FrobeniusModel p k' (towerLayerField (H.map al.toMulEquiv.toMonoidHom))), o.s = o'.s ∧
          ∀ r : ℕ, 1 ≤ r → {V | (PlacePermOfAut o.pi ^ r) V = V} = towerLayerFixedPlaces H (ph ^ (t * r)) ∧
            {V | (PlacePermOfAut o'.pi ^ r) V = V} =
              towerLayerFixedPlaces (H.map al.toMulEquiv.toMonoidHom) (ps ^ (t * r))

def ptCuspAt : Prop :=
  ∀ (S : Set (HPlace k L)) (S' : Set (HPlace k' L')) (Q : ℕ)
    (ph : twT k L A l S ≃+* twT k L A l S) (ps : twT k' L' A' l S' ≃+* twT k' L' A' l S')
    (al : towerGaloisGroup₂ k L A l S ≃ₜ* towerGaloisGroup₂ k' L' A' l S'), twMatch S S' Q ph ps al →
    ∀ N : Subgroup (towerGaloisGroup₂ k L A l S), N.Normal → IsOpen (N : Set (towerGaloisGroup₂ k L A l S)) → ptStab N ph →
      {V | V ∈ towerLayerFixedPlaces N ph ∧ ptOverS N V}.Finite ∧
      {V | V ∈ towerLayerFixedPlaces (N.map al.toMulEquiv.toMonoidHom) ps ∧
        ptOverS (N.map al.toMulEquiv.toMonoidHom) V}.Finite ∧
      {V | V ∈ towerLayerFixedPlaces N ph ∧ ptOverS N V}.ncard =
        {V | V ∈ towerLayerFixedPlaces (N.map al.toMulEquiv.toMonoidHom) ps ∧
          ptOverS (N.map al.toMulEquiv.toMonoidHom) V}.ncard

def ptDownAt : Prop :=
  ∀ (S : Set (HPlace k L)) (Q : ℕ) (ph : twT k L A l S ≃+* twT k L A l S),
    twTowHyp k L A l S → twFrob Q ph →
    ∀ W : towerPlace k L A l S, ¬ twOverSet k L S _ W.1 → W.1.comap ph.toRingHom = W.1 →
      ∀ N : Subgroup (towerGaloisGroup₂ k L A l S), IsOpen (N : Set (towerGaloisGroup₂ k L A l S)) → ptStab N ph →
        ∃ V ∈ towerLayerFixedPlaces N ph, ¬ ptOverS N V

def ptUpAt : Prop :=
  ∀ (S : Set (HPlace k L)) (S' : Set (HPlace k' L')) (Q : ℕ)
    (ph : twT k L A l S ≃+* twT k L A l S) (ps : twT k' L' A' l S' ≃+* twT k' L' A' l S')
    (al : towerGaloisGroup₂ k L A l S ≃ₜ* towerGaloisGroup₂ k' L' A' l S'), twMatch S S' Q ph ps al →
    (∀ N : Subgroup (towerGaloisGroup₂ k L A l S), N.Normal → IsOpen (N : Set (towerGaloisGroup₂ k L A l S)) →
      ptStab N ph → ptBig N →
        (towerLayerFixedPlaces (N.map al.toMulEquiv.toMonoidHom) ps).Finite ∧
        ∃ V ∈ towerLayerFixedPlaces (N.map al.toMulEquiv.toMonoidHom) ps,
          ¬ ptOverS (N.map al.toMulEquiv.toMonoidHom) V) →
    ∃ W' : towerPlace k' L' A' l S', ¬ twOverSet k' L' S' _ W'.1 ∧ W'.1.comap ps.toRingHom = W'.1

end PtLeaves

def PicZeroPrimeTorsionCard : Prop :=
  ∀ (k F : Type) [Field k] [IsAlgClosed k] [Field F] [Algebra k F] (l : ℕ), l.Prime →
    (l : k) ≠ 0 → PadicSections.V.IsAlgebraicOverFiniteField k → IsFunField k F → ∀ g : ℕ, IsGenus k F g →
      Nat.card (Pic0Tors k F l) = l ^ (2 * g)

def ClassNumbersOfFixedPointCounts : Prop := ∀ (X X' : Type) (τ : Equiv.Perm X) (τ' : Equiv.Perm X') (P0 : X)
  (P0' : X') (Pr : AddSubgroup (X →₀ ℤ)) (Pr' : AddSubgroup (X' →₀ ℤ)) (Q g : ℕ),
  AbstractFrobeniusSetting X τ P0 Pr Q g → AbstractFrobeniusSetting X' τ' P0' Pr' Q g →
    (∀ m : ℕ, 1 ≤ m → {x | (τ ^ m) x = x}.ncard = {x | (τ' ^ m) x = x}.ncard) →
    ∀ r : ℕ, 1 ≤ r → Nat.card (InvariantDegreeZeroClasses (τ ^ r) Pr) = Nat.card (InvariantDegreeZeroClasses (τ' ^ r) Pr')

section PtAll

def ptOne (P : ∀ (k L A : Type) [Field k] [Field L] [Algebra k L] [Field A] [Algebra L A] (l : ℕ), Prop) : Prop :=
  ∀ (k L A : Type) [Field k] [Field L] [Algebra k L] [Field A] [Algebra L A] (l : ℕ), P k L A l

def LayerIsFunctionField : Prop := ptOne fun k L A _ _ _ _ _ l => ptFunAt (k := k) (L := L) (A := A) (l := l)
def KummerPicTorsionCount : Prop := ptOne fun k L A _ _ _ _ _ l => kummerPicTorsionCountAt (k := k) (L := L) (A := A) (l := l)
def StabilizerTwistOnTower : Prop :=
  ptOne fun k L A _ _ _ _ _ l => ptStabTwAt (k := k) (L := L) (A := A) (l := l)
def FixedPlacesIdentityOnTower : Prop :=
  ptOne fun k L A _ _ _ _ _ l => ptFixIdAt (k := k) (L := L) (A := A) (l := l)
def FixedPlaceAveraging : Prop := ptOne fun k L A _ _ _ _ _ l => ptAvgAt (k := k) (L := L) (A := A) (l := l)
def TowerDescentOfPoint : Prop := ptOne fun k L A _ _ _ _ _ l => ptDownAt (k := k) (L := L) (A := A) (l := l)

def ptTwo (P : ∀ (k L A k' L' A' : Type) [Field k] [Field L] [Algebra k L] [Field A] [Algebra L A]
    [Field k'] [Field L'] [Algebra k' L'] [Field A'] [Algebra L' A'] (l : ℕ), Prop) : Prop :=
  ∀ (k L A k' L' A' : Type) [Field k] [Field L] [Algebra k L] [Field A] [Algebra L A]
    [Field k'] [Field L'] [Algebra k' L'] [Field A'] [Algebra L' A'] (l : ℕ), P k L A k' L' A' l

def UnramifiedHomCountInvariant : Prop := ptTwo fun k L A k' L' A' _ _ _ _ _ _ _ _ _ _ l =>
  unramifiedHomCountInvariantAt (k := k) (L := L) (A := A) (k' := k') (L' := L') (A' := A') (l := l)
def MatchedDeepLayer : Prop := ptTwo fun k L A k' L' A' _ _ _ _ _ _ _ _ _ _ l =>
  ptDeepAt (k := k) (L := L) (A := A) (k' := k') (L' := L') (A' := A') (l := l)
def MatchedLayerMap : Prop := ptTwo fun k L A k' L' A' _ _ _ _ _ _ _ _ _ _ l =>
  ptMapAt (k := k) (L := L) (A := A) (k' := k') (L' := L') (A' := A') (l := l)
def CommonFrobeniusModels : Prop := ptTwo fun k L A k' L' A' _ _ _ _ _ _ _ _ _ _ l =>
  commonFrobeniusModelsAt (k := k) (L := L) (A := A) (k' := k') (L' := L') (A' := A') (l := l)
def MatchedCusps : Prop := ptTwo fun k L A k' L' A' _ _ _ _ _ _ _ _ _ _ l =>
  ptCuspAt (k := k) (L := L) (A := A) (k' := k') (L' := L') (A' := A') (l := l)
def MatchedTowerAscent : Prop := ptTwo fun k L A k' L' A' _ _ _ _ _ _ _ _ _ _ l =>
  ptUpAt (k := k) (L := L) (A := A) (k' := k') (L' := L') (A' := A') (l := l)

structure PtLeaves : Prop where
  fn : LayerIsFunctionField
  kummerPicTorsionCount₂ : KummerPicTorsionCount
  stabTw : StabilizerTwistOnTower
  fixId : FixedPlacesIdentityOnTower
  avg : FixedPlaceAveraging
  down : TowerDescentOfPoint
  unramifiedHomCount : UnramifiedHomCountInvariant
  deep : MatchedDeepLayer
  map : MatchedLayerMap
  ot : CommonFrobeniusModels
  cusp : MatchedCusps
  up : MatchedTowerAscent
  picL : PicZeroPrimeTorsionCard
  cls : ClassNumbersOfFixedPointCounts

end PtAll

end G
end PadicSections

end
