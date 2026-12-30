import Mathlib
import Gln.AlgebraicGeometry.Resolution.Blowup.Transforms
import Gln.AlgebraicGeometry.Resolution.Coordinates.SNC
import Gln.AlgebraicGeometry.Resolution.Derivations.IdealSheafOrder
import Gln.AlgebraicGeometry.Resolution.Principalization.AlgorithmSpec
import Gln.AlgebraicGeometry.Resolution.Principalization.Monomial.Monomial
import Gln.AlgebraicGeometry.Resolution.Principalization.Seq.MarkedSeq
import Gln.AlgebraicGeometry.Resolution.Principalization.Seq.MarkedTriple
import Gln.AlgebraicGeometry.Resolution.Principalization.Seq.SeqLevels
import Gln.AlgebraicGeometry.Resolution.Statement

universe u

open CategoryTheory AlgebraicGeometry

noncomputable section

namespace Hironaka

namespace MarkedTriple

def pullbackGen (T : MarkedTriple.{u}) (Y : Scheme.{u}) (k' : Type u) [Field k']
    (q : Y ⟶ Spec (CommRingCat.of k')) (h : Y ⟶ T.scheme) : MarkedTriple.{u} where
  base := k'
  instField := inferInstance
  scheme := Y
  structMap := q
  ideal := T.ideal.comap h
  mult := T.mult
  boundary := T.boundary.map fun D => D.comap h

theorem pullbackGen_base (T : MarkedTriple.{u}) (Y : Scheme.{u}) (k' : Type u) [Field k']
    (q : Y ⟶ Spec (CommRingCat.of k')) (h : Y ⟶ T.scheme) :
    (T.pullbackGen Y k' q h).base = k' := rfl

@[simp] theorem pullbackGen_scheme (T : MarkedTriple.{u}) (Y : Scheme.{u}) (k' : Type u) [Field k']
    (q : Y ⟶ Spec (CommRingCat.of k')) (h : Y ⟶ T.scheme) :
    (T.pullbackGen Y k' q h).scheme = Y := rfl

theorem pullbackGen_structMap (T : MarkedTriple.{u}) (Y : Scheme.{u}) (k' : Type u) [Field k']
    (q : Y ⟶ Spec (CommRingCat.of k')) (h : Y ⟶ T.scheme) :
    (T.pullbackGen Y k' q h).structMap = q := rfl

@[simp] theorem pullbackGen_ideal (T : MarkedTriple.{u}) (Y : Scheme.{u}) (k' : Type u) [Field k']
    (q : Y ⟶ Spec (CommRingCat.of k')) (h : Y ⟶ T.scheme) :
    (T.pullbackGen Y k' q h).ideal = T.ideal.comap h := rfl

@[simp] theorem pullbackGen_mult (T : MarkedTriple.{u}) (Y : Scheme.{u}) (k' : Type u) [Field k']
    (q : Y ⟶ Spec (CommRingCat.of k')) (h : Y ⟶ T.scheme) :
    (T.pullbackGen Y k' q h).mult = T.mult := rfl

@[simp] theorem pullbackGen_boundary (T : MarkedTriple.{u}) (Y : Scheme.{u}) (k' : Type u)
    [Field k'] (q : Y ⟶ Spec (CommRingCat.of k')) (h : Y ⟶ T.scheme) :
    (T.pullbackGen Y k' q h).boundary = T.boundary.map fun D => D.comap h := rfl

theorem pullbackGen_eq_pullbackAlong (T : MarkedTriple.{u}) (Y : Scheme.{u})
    (q : Y ⟶ Spec (CommRingCat.of T.base)) (h : Y ⟶ T.scheme) :
    T.pullbackGen Y T.base q h = T.pullbackAlong Y q h :=
  rfl

theorem pullbackGen_boundary_length (T : MarkedTriple.{u}) (Y : Scheme.{u}) (k' : Type u)
    [Field k'] (q : Y ⟶ Spec (CommRingCat.of k')) (h : Y ⟶ T.scheme) :
    (T.pullbackGen Y k' q h).boundary.length = T.boundary.length :=
  List.length_map _

theorem pullbackAlong_boundary_length (T : MarkedTriple.{u}) (Y : Scheme.{u})
    (q : Y ⟶ Spec (CommRingCat.of T.base)) (h : Y ⟶ T.scheme) :
    (T.pullbackAlong Y q h).boundary.length = T.boundary.length :=
  (congrArg List.length (MarkedTriple.pullbackAlong_boundary T Y q h)).trans (List.length_map _)

end MarkedTriple

def pullbackGenIndex (T : MarkedTriple.{u}) (Y : Scheme.{u}) (k' : Type u) [Field k']
    (q : Y ⟶ Spec (CommRingCat.of k')) (h : Y ⟶ T.scheme) :
    Fin T.boundary.length → Fin (T.pullbackGen Y k' q h).boundary.length :=
  Fin.cast (MarkedTriple.pullbackGen_boundary_length T Y k' q h).symm

theorem pullbackGenIndex_val (T : MarkedTriple.{u}) (Y : Scheme.{u}) (k' : Type u) [Field k']
    (q : Y ⟶ Spec (CommRingCat.of k')) (h : Y ⟶ T.scheme) (j : Fin T.boundary.length) :
    ((pullbackGenIndex T Y k' q h j : Fin (T.pullbackGen Y k' q h).boundary.length) : ℕ)
      = (j : ℕ) := rfl

def pullbackAlongIndex (T : MarkedTriple.{u}) (Y : Scheme.{u})
    (q : Y ⟶ Spec (CommRingCat.of T.base)) (h : Y ⟶ T.scheme) :
    Fin T.boundary.length → Fin (T.pullbackAlong Y q h).boundary.length :=
  Fin.cast (MarkedTriple.pullbackAlong_boundary_length T Y q h).symm

theorem pullbackAlongIndex_val (T : MarkedTriple.{u}) (Y : Scheme.{u})
    (q : Y ⟶ Spec (CommRingCat.of T.base)) (h : Y ⟶ T.scheme) (j : Fin T.boundary.length) :
    ((pullbackAlongIndex T Y q h j : Fin (T.pullbackAlong Y q h).boundary.length) : ℕ)
      = (j : ℕ) := rfl

def IsComponentOf {Y : Scheme.{u}} (C S : Set ↥Y) : Prop :=
  IsIrreducible C ∧ C ⊆ S ∧ ∀ C' : Set ↥Y, IsIrreducible C' → C ⊆ C' → C' ⊆ S → C' = C

theorem mem_components_iff {Y : Scheme.{u}} (L : List Y.IdealSheafData)
    (J : Finset (Fin L.length)) (C : Set ↥Y) :
    C ∈ components L J ↔ IsComponentOf C ↑(interIdeal L J).support :=
  Iff.rfl

abbrev transformedBoundary {X' X : Scheme.{u}} (π : X' ⟶ X) (Z : X.IdealSheafData)
    (L : List X.IdealSheafData) : List X'.IdealSheafData :=
  L.map (strictTransform π Z) ++ [exceptionalIdeal π Z]

theorem transformedBoundary_length {X' X : Scheme.{u}} (π : X' ⟶ X) (Z : X.IdealSheafData)
    (L : List X.IdealSheafData) :
    (transformedBoundary π Z L).length = L.length + 1 := by
  simp [transformedBoundary]

def oldIndex {X' X : Scheme.{u}} (π : X' ⟶ X) (Z : X.IdealSheafData)
    (L : List X.IdealSheafData) (j : Fin L.length) :
    Fin (transformedBoundary π Z L).length :=
  Fin.cast (transformedBoundary_length π Z L).symm j.castSucc

theorem oldIndex_val {X' X : Scheme.{u}} (π : X' ⟶ X) (Z : X.IdealSheafData)
    (L : List X.IdealSheafData) (j : Fin L.length) :
    ((oldIndex π Z L j : Fin (transformedBoundary π Z L).length) : ℕ) = (j : ℕ) := rfl

def newIndex {X' X : Scheme.{u}} (π : X' ⟶ X) (Z : X.IdealSheafData)
    (L : List X.IdealSheafData) : Fin (transformedBoundary π Z L).length :=
  Fin.cast (transformedBoundary_length π Z L).symm (Fin.last L.length)

theorem newIndex_val {X' X : Scheme.{u}} (π : X' ⟶ X) (Z : X.IdealSheafData)
    (L : List X.IdealSheafData) :
    ((newIndex π Z L : Fin (transformedBoundary π Z L).length) : ℕ) = L.length := rfl

def oldPart {X' X : Scheme.{u}} (π : X' ⟶ X) (Z : X.IdealSheafData)
    (L : List X.IdealSheafData)
    (J' : Finset (Fin (transformedBoundary π Z L).length)) : Finset (Fin L.length) :=
  Finset.univ.filter fun j => oldIndex π Z L j ∈ J'

theorem mem_oldPart_iff {X' X : Scheme.{u}} (π : X' ⟶ X) (Z : X.IdealSheafData)
    (L : List X.IdealSheafData)
    (J' : Finset (Fin (transformedBoundary π Z L).length)) (j : Fin L.length) :
    j ∈ oldPart π Z L J' ↔ oldIndex π Z L j ∈ J' := by
  simp [oldPart]

def componentsOpens {Y : Scheme.{u}} (L : List Y.IdealSheafData) (J : Finset (Fin L.length))
    (𝒞 : Set (Set ↥Y)) (hop : IsOpen (⇑(interIdeal L J).subschemeι ⁻¹' ⋃₀ 𝒞)) :
    (interIdeal L J).subscheme.Opens :=
  ⟨⇑(interIdeal L J).subschemeι ⁻¹' ⋃₀ 𝒞, hop⟩

def componentsIdeal {Y : Scheme.{u}} (L : List Y.IdealSheafData) (J : Finset (Fin L.length))
    (𝒞 : Set (Set ↥Y)) (hop : IsOpen (⇑(interIdeal L J).subschemeι ⁻¹' ⋃₀ 𝒞)) :
    Y.IdealSheafData :=
  Scheme.Hom.ker ((componentsOpens L J 𝒞 hop).ι ≫ (interIdeal L J).subschemeι)

theorem componentsIdeal_eq {Y : Scheme.{u}} (L : List Y.IdealSheafData)
    (J : Finset (Fin L.length)) (𝒞 : Set (Set ↥Y))
    (hop : IsOpen (⇑(interIdeal L J).subschemeι ⁻¹' ⋃₀ 𝒞)) :
    componentsIdeal L J 𝒞 hop =
      Scheme.Hom.ker ((componentsOpens L J 𝒞 hop).ι ≫ (interIdeal L J).subschemeι) := rfl

structure MonomialGeomInputs : Prop where
  card_lt_dim : ∀ (T : MarkedTriple.{u}), T.Valid →
    ∀ J : Finset (Fin T.boundary.length),
      (components T.boundary J).Nonempty → J.card < schemeDim T.scheme
  flat_comap_center : ∀ (T : MarkedTriple.{u}), T.Valid →
    ∀ (Y : Scheme.{u}) (k' : Type u) [Field k'] (q : Y ⟶ Spec (CommRingCat.of k'))
      (g : Y ⟶ T.scheme) [AlgebraicGeometry.Flat g],
      (T.pullbackGen Y k' q g).Valid →
      ∀ (J : Finset (Fin T.boundary.length)) (𝒞 : Set (Set ↥T.scheme)),
        𝒞 ⊆ components T.boundary J →
        ∀ hop : IsOpen (⇑(interIdeal T.boundary J).subschemeι ⁻¹' ⋃₀ 𝒞),
          ∃ hop' : IsOpen (⇑(interIdeal (T.pullbackGen Y k' q g).boundary
                  (J.image (pullbackGenIndex T Y k' q g))).subschemeι ⁻¹'
                ⋃₀ {C' : Set ↥Y | C' ∈ components (T.pullbackGen Y k' q g).boundary
                    (J.image (pullbackGenIndex T Y k' q g)) ∧
                  ∃ C ∈ 𝒞, Set.MapsTo (⇑g) C' C}),
            (componentsIdeal T.boundary J 𝒞 hop).comap g =
              componentsIdeal (T.pullbackGen Y k' q g).boundary
                (J.image (pullbackGenIndex T Y k' q g))
                {C' : Set ↥Y | C' ∈ components (T.pullbackGen Y k' q g).boundary
                    (J.image (pullbackGenIndex T Y k' q g)) ∧
                  ∃ C ∈ 𝒞, Set.MapsTo (⇑g) C' C} hop'
  center_smooth : ∀ (T : MarkedTriple.{u}), T.Valid →
    ∀ (J : Finset (Fin T.boundary.length)) (𝒞 : Set (Set ↥T.scheme)),
      𝒞 ⊆ components T.boundary J →
      ∀ hop : IsOpen (⇑(interIdeal T.boundary J).subschemeι ⁻¹' ⋃₀ 𝒞),
        AlgebraicGeometry.Smooth ((componentsIdeal T.boundary J 𝒞 hop).subschemeι ≫ T.structMap)
  markedOrderReductionField1 : ∀ (T : MarkedTriple.{u}), T.Valid →
    ∀ (J : Finset (Fin T.boundary.length)) (𝒞 : Set (Set ↥T.scheme)),
      𝒞 ⊆ components T.boundary J →
      ∀ hop : IsOpen (⇑(interIdeal T.boundary J).subschemeι ⁻¹' ⋃₀ 𝒞),
        CoordinatesDef1 T.structMap (componentsIdeal T.boundary J 𝒞 hop) T.boundary
  center_support : ∀ (T : MarkedTriple.{u}), T.Valid →
    ∀ (J : Finset (Fin T.boundary.length)) (𝒞 : Set (Set ↥T.scheme)),
      𝒞 ⊆ components T.boundary J →
      ∀ hop : IsOpen (⇑(interIdeal T.boundary J).subschemeι ⁻¹' ⋃₀ 𝒞),
        (↑(componentsIdeal T.boundary J 𝒞 hop).support : Set ↥T.scheme) = ⋃₀ 𝒞
  blowup_total_transform : ∀ (T : MarkedTriple.{u}), T.Valid →
    ∀ Z : T.scheme.IdealSheafData,
      AlgebraicGeometry.Smooth (Z.subschemeι ≫ T.structMap) →
      CoordinatesDef1 T.structMap Z T.boundary →
      ∀ (X' : Scheme.{u}) (π : X' ⟶ T.scheme), IsBlowup π Z →
      ∀ D ∈ T.boundary, ∀ x' : ↥X',
        ∃ (U' : X'.Opens) (ε : ℕ), x' ∈ U' ∧ (ε = 0 ∨ ε = 1) ∧
          (ε = 1 ↔ ∃ V : T.scheme.Opens, π x' ∈ V ∧
            ((↑Z.support : Set ↥T.scheme) ∩ (V : Set ↥T.scheme)) ⊆ (↑D.support : Set ↥T.scheme)) ∧
          (D.comap π).comap U'.ι =
            (strictTransform π Z D).comap U'.ι * ((exceptionalIdeal π Z).comap U'.ι) ^ ε
  flat_components_down : ∀ (T : MarkedTriple.{u}), T.Valid →
    ∀ (Y : Scheme.{u}) (k' : Type u) [Field k'] (q : Y ⟶ Spec (CommRingCat.of k'))
      (g : Y ⟶ T.scheme) [AlgebraicGeometry.Flat g],
      (T.pullbackGen Y k' q g).Valid →
      ∀ (J : Finset (Fin T.boundary.length)) (C' : Set ↥Y),
        C' ∈ components (T.pullbackGen Y k' q g).boundary
            (J.image (pullbackGenIndex T Y k' q g)) →
        ∃ C ∈ components T.boundary J,
          Set.MapsTo (⇑g) C' C ∧
            ∀ (ξ' : ↥Y) (ξ : ↥T.scheme), IsGenericPoint ξ' C' → IsGenericPoint ξ C → g ξ' = ξ
  flat_components_up : ∀ (T : MarkedTriple.{u}), T.Valid →
    ∀ (Y : Scheme.{u}) (k' : Type u) [Field k'] (q : Y ⟶ Spec (CommRingCat.of k'))
      (g : Y ⟶ T.scheme) [AlgebraicGeometry.Flat g],
      (T.pullbackGen Y k' q g).Valid →
      ∀ (J : Finset (Fin T.boundary.length)) (C : Set ↥T.scheme),
        C ∈ components T.boundary J →
        ∀ y : ↥Y, g y ∈ C →
          ∃ C' ∈ components (T.pullbackGen Y k' q g).boundary
              (J.image (pullbackGenIndex T Y k' q g)),
            y ∈ C' ∧
              ∀ (ξ' : ↥Y) (ξ : ↥T.scheme), IsGenericPoint ξ' C' → IsGenericPoint ξ C → g ξ' = ξ
  smooth_components_down : ∀ (T : MarkedTriple.{u}), T.Valid →
    ∀ (Y : Scheme.{u}) (q : Y ⟶ Spec (CommRingCat.of T.base)) (h : Y ⟶ T.scheme)
      [AlgebraicGeometry.Smooth h],
      h ≫ T.structMap = q →
      (T.pullbackAlong Y q h).Valid →
      ∀ (J : Finset (Fin T.boundary.length)) (C' : Set ↥Y),
        C' ∈ components (T.pullbackAlong Y q h).boundary
            (J.image (pullbackAlongIndex T Y q h)) →
        ∃ C ∈ components T.boundary J,
          Set.MapsTo (⇑h) C' C ∧
            ∀ (ξ' : ↥Y) (ξ : ↥T.scheme), IsGenericPoint ξ' C' → IsGenericPoint ξ C → h ξ' = ξ
  smooth_components_up : ∀ (T : MarkedTriple.{u}), T.Valid →
    ∀ (Y : Scheme.{u}) (q : Y ⟶ Spec (CommRingCat.of T.base)) (h : Y ⟶ T.scheme)
      [AlgebraicGeometry.Smooth h],
      h ≫ T.structMap = q →
      (T.pullbackAlong Y q h).Valid →
      ∀ (J : Finset (Fin T.boundary.length)) (C : Set ↥T.scheme),
        C ∈ components T.boundary J →
        ∀ y : ↥Y, h y ∈ C →
          ∃ C' ∈ components (T.pullbackAlong Y q h).boundary
              (J.image (pullbackAlongIndex T Y q h)),
            y ∈ C' ∧
              ∀ (ξ' : ↥Y) (ξ : ↥T.scheme), IsGenericPoint ξ' C' → IsGenericPoint ξ C → h ξ' = ξ
  components_disjoint : ∀ (T : MarkedTriple.{u}), T.Valid →
    ∀ J : Finset (Fin T.boundary.length),
      ∀ C ∈ components T.boundary J, ∀ C' ∈ components T.boundary J, C ≠ C' → Disjoint C C'
  components_finite : ∀ (T : MarkedTriple.{u}), T.Valid →
    ∀ J : Finset (Fin T.boundary.length), (components T.boundary J).Finite
  components_subset_divisor_iff : ∀ (T : MarkedTriple.{u}), T.Valid →
    ∀ (J : Finset (Fin T.boundary.length)) (C : Set ↥T.scheme),
      C ∈ components T.boundary J →
      ∀ i : Fin T.boundary.length,
        (C ⊆ (↑(T.boundary.get i).support : Set ↥T.scheme) ↔ i ∈ J)
  transformed_components : ∀ (T : MarkedTriple.{u}), T.Valid →
    ∀ (J₀ : Finset (Fin T.boundary.length)) (𝒞 : Set (Set ↥T.scheme)),
      𝒞 ⊆ components T.boundary J₀ →
      ∀ hop : IsOpen (⇑(interIdeal T.boundary J₀).subschemeι ⁻¹' ⋃₀ 𝒞),
      ∀ (X' : Scheme.{u}) (π : X' ⟶ T.scheme),
        IsBlowup π (componentsIdeal T.boundary J₀ 𝒞 hop) →
        ∀ (J : Finset (Fin T.boundary.length)) (C' : Set ↥X'),
          C' ∈ components
              (transformedBoundary π (componentsIdeal T.boundary J₀ 𝒞 hop) T.boundary)
              (J.image (oldIndex π (componentsIdeal T.boundary J₀ 𝒞 hop) T.boundary)) →
          ∀ ξ' : ↥X', IsGenericPoint ξ' C' →
            ξ' ∉ (exceptionalIdeal π (componentsIdeal T.boundary J₀ 𝒞 hop)).support ∧
              ∃ C ∈ components T.boundary J, C ∉ 𝒞 ∧
                C' = closure ((⇑π ⁻¹' C) \
                    (↑(exceptionalIdeal π (componentsIdeal T.boundary J₀ 𝒞 hop)).support :
                      Set ↥X')) ∧
                  ∀ ξ : ↥T.scheme, IsGenericPoint ξ C → π ξ' = ξ
  level_schemeDim_le : ∀ (T : MarkedTriple.{u}), T.Valid →
    ∀ (s : T.Seq) (i : ℕ), i ≤ s.toBlowupSeq.length →
      schemeDim (s.toBlowupSeq.obj i) ≤ T.dim
  stratum_smooth : ∀ (T : MarkedTriple.{u}), T.Valid →
    ∀ J : Finset (Fin T.boundary.length),
      AlgebraicGeometry.Smooth ((interIdeal T.boundary J).subschemeι ≫ T.structMap)
  level_valid : ∀ (T : MarkedTriple.{u}), T.Valid →
    ∀ (s : T.Seq) (i : ℕ), i ≤ s.toBlowupSeq.length → (T.level s i).Valid
  orderAt_bounded : ∀ (T : MarkedTriple.{u}), T.Valid →
    ∀ I : T.scheme.IdealSheafData, NonzeroOnComponents I →
      ∃ B : ℕ, ∀ x : ↥T.scheme, orderAt I x ≤ (B : ℕ∞)
  orderAt_comap_off_exceptional : ∀ (T : MarkedTriple.{u}), T.Valid →
    ∀ (X' : Scheme.{u}) (π : X' ⟶ T.scheme) (Z : T.scheme.IdealSheafData), IsBlowup π Z →
      ∀ x' : ↥X', x' ∉ (exceptionalIdeal π Z).support →
        ∀ A : T.scheme.IdealSheafData, orderAt (A.comap π) x' = orderAt A (π x')
  orderAt_boundary_eq_one : ∀ (T : MarkedTriple.{u}), T.Valid →
    ∀ D ∈ T.boundary, ∀ x : ↥T.scheme, x ∈ D.support → orderAt D x = 1
  sUnion_isOpen : ∀ (T : MarkedTriple.{u}), T.Valid →
    ∀ (J : Finset (Fin T.boundary.length)) (𝒞 : Set (Set ↥T.scheme)),
      𝒞 ⊆ components T.boundary J →
      IsOpen (⇑(interIdeal T.boundary J).subschemeι ⁻¹' ⋃₀ 𝒞)
  withBoundary_valid : ∀ (T : MarkedTriple.{u}), T.Valid →
    ∀ E' : List T.scheme.IdealSheafData, MarkedTriple.BoundaryEquiv T.boundary E' →
      (T.withBoundary E').Valid

end Hironaka

end
