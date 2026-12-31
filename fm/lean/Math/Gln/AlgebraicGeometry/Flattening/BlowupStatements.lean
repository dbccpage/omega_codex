import Gln.AlgebraicGeometry.Flattening.Defs

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TopologicalSpace
open scoped nonZeroDivisors

universe u

namespace FlatteningTheory

structure Piece {S T : Scheme.{u}} (I : S.IdealSheafData) (t : T ⟶ S) : Prop where
  cartier : IsCartier (I.comap t)
  uniq : ∀ (Y : Scheme.{u}) (h h' : Y ⟶ T), IsCartier (I.comap (h ≫ t)) → h ≫ t = h' ≫ t → h = h'
  near : ∀ (Y Z : Scheme.{u}) (g : Y ⟶ S) (k : Z ⟶ Y) (h : Z ⟶ T), IsCartier (I.comap g) →
    IsCartier (I.comap (k ≫ g)) → h ≫ t = k ≫ g → ∀ z : Z,
    ∃ W : Y.Opens, k z ∈ W ∧ ∃ h' : W.toScheme ⟶ T, h' ≫ t = W.ι ≫ g

def RowComap : Prop := ∀ (S Y : Scheme.{u}) (I : S.IdealSheafData) (g : Y ⟶ S)
  (V : S.affineOpens) (W : Y.affineOpens) (e : W.1 ≤ g ⁻¹ᵁ V.1),
  (I.comap g).ideal W = (I.ideal V).map (g.appLE V.1 W.1 e).hom

def CartierLocalCriterion : Prop := ∀ (Y : Scheme.{u}) (K : Y.IdealSheafData),
  (IsCartier K → ∀ (y : Y) (W : Y.Opens), y ∈ W → ∃ V : Y.affineOpens, y ∈ V.1 ∧ V.1 ≤ W ∧
    ∃ a ∈ (Γ(Y, V.1))⁰, K.ideal V = Ideal.span {a}) ∧
  (∀ (Z : Scheme.{u}) (j : Z ⟶ Y) [IsOpenImmersion j], IsCartier K → IsCartier (K.comap j)) ∧
  ((∀ y : Y, ∃ (Z : Scheme.{u}) (j : Z ⟶ Y), IsOpenImmersion j ∧ y ∈ Set.range j ∧
    IsCartier (K.comap j)) → IsCartier K)

def RowCover : Prop := ∀ (S Y : Scheme.{u}) (I : S.IdealSheafData) (g : Y ⟶ S),
  IsCartier (I.comap g) → ∀ (V : S.affineOpens) (T : Set Γ(S, V.1)), Ideal.span T = I.ideal V →
  ∀ y : Y, g y ∈ V.1 → ∃ a ∈ T, ∃ W : Y.Opens, y ∈ W ∧
    ∃ h : W.toScheme ⟶ Spec (.of (blowupAlg (I.ideal V) a)), h ≫ chartMap I V a = W.ι ≫ g

def RowChart : Prop := ∀ (S : Scheme.{u}) (I : S.IdealSheafData) (V : S.affineOpens),
  ∀ a ∈ I.ideal V, Piece I (chartMap I V a)

def RowPieceOpen : Prop := ∀ (S T T' : Scheme.{u}) (I : S.IdealSheafData) (t : T ⟶ S)
  (h : T' ⟶ T), Piece I t → (Piece I (h ≫ t) ↔ IsOpenImmersion h)

def RowPieceGlue : Prop := ∀ (S : Scheme.{u}) (I : S.IdealSheafData) (ι : Type u)
  (T : ι → Scheme.{u}) (t : ∀ i, T i ⟶ S), (∀ i, Piece I (t i)) →
  (∀ (Y : Scheme.{u}) (g : Y ⟶ S), IsCartier (I.comap g) → ∀ y : Y, ∃ (i : ι) (W : Y.Opens),
    y ∈ W ∧ ∃ h : W.toScheme ⟶ T i, h ≫ t i = W.ι ≫ g) →
  ∃ (S' : Scheme.{u}) (b : S' ⟶ S), IsBlowup I b

def RowProper : Prop := ∀ (S S' : Scheme.{u}) (I : S.IdealSheafData) (b : S' ⟶ S),
  IsBlowup I b → HasCharts I b → FinType I → IsProper b

def RowExt : Prop := ∀ (S : Scheme.{u}) [CompactSpace S] [QuasiSeparatedSpace S]
  (K : S.IdealSheafData) (W : S.Opens), IsCompact (W : Set S) →
  (∀ x ∈ W, ∃ V : S.affineOpens, x ∈ V.1 ∧ (K.ideal V).FG) →
  ∃ K' : S.IdealSheafData, FinType K' ∧ K' ≤ K ∧
    ∀ V : S.affineOpens, V.1 ≤ W → K'.ideal V = K.ideal V

def RowCentre : Prop := ∀ (S : Scheme.{u}) [CompactSpace S] [QuasiSeparatedSpace S]
  (U : S.Opens), IsCompact (U : Set S) →
  (∃ I : S.IdealSheafData, FinType I ∧ (I.support : Set S) = (U : Set S)ᶜ) ∧
  ∀ (I : S.IdealSheafData), (I.support : Set S) = (U : Set S)ᶜ →
    ∀ (V : S.affineOpens) (J : Ideal Γ(S, V.1)), J.FG → (∃ k, I.ideal V ^ k ≤ J) →
    ∃ K : S.IdealSheafData, FinType K ∧ K.ideal V = J ∧ (K.support : Set S) ⊆ (U : Set S)ᶜ

def RowFlatten : Prop := ∀ (S X : Scheme.{u}) [CompactSpace S] [QuasiSeparatedSpace S]
  (U : S.Opens) (f : X ⟶ S) [LocallyOfFiniteType f] [QuasiCompact f], IsCompact (U : Set S) →
  Flat (f ∣_ U) → LocallyOfFinitePresentation (f ∣_ U) →
  ∃ I : S.IdealSheafData, FinType I ∧ (I.support : Set S) = (U : Set S)ᶜ ∧
    ∀ (S' : Scheme.{u}) (b : S' ⟶ S), IsCartier (I.comap b) →
      Flat (strictTransform f b U) ∧ LocallyOfFinitePresentation (strictTransform f b U)

def RowMono : Prop := ∀ (S X : Scheme.{u}) (K : S.IdealSheafData) (U : S.Opens) (g : X ⟶ S)
  [Flat g] [IsSeparated g], IsCartier K → (K.support : Set S) = (U : Set S)ᶜ → Mono (g ∣_ U) →
  Mono g

end FlatteningTheory
