import Mathlib
import Gln.AlgebraicGeometry.Resolution.Blowup.BlowupCoprod
import Gln.AlgebraicGeometry.Resolution.Blowup.BlowupProperties
import Gln.AlgebraicGeometry.Resolution.Derivations.IdealSheafOrder
import Gln.AlgebraicGeometry.Resolution.Principalization.AlgorithmSpec
import Gln.AlgebraicGeometry.Resolution.Principalization.Monomial.Monomial
import Gln.AlgebraicGeometry.Resolution.Principalization.Monomial.MonomialCenter
import Gln.AlgebraicGeometry.Resolution.Principalization.Monomial.MonomialGeom
import Gln.AlgebraicGeometry.Resolution.Principalization.Monomial.MonomialKey
import Gln.AlgebraicGeometry.Resolution.Principalization.Monomial.MonomialLex
import Gln.AlgebraicGeometry.Resolution.Principalization.Monomial.MonomialLocal
import Gln.AlgebraicGeometry.Resolution.Principalization.Seq.MarkedSeq
import Gln.AlgebraicGeometry.Resolution.Principalization.Seq.MarkedTriple
import Gln.AlgebraicGeometry.Resolution.Statement

universe u

open CategoryTheory AlgebraicGeometry

noncomputable section

namespace Hironaka

namespace MonomialStep

theorem pullbackGen_boundary_length_eq (T : MarkedTriple.{u}) (Y : Scheme.{u}) (k' : Type u)
    [Field k'] (q : Y ⟶ Spec (CommRingCat.of k')) (g : Y ⟶ T.scheme) :
    (T.pullbackGen Y k' q g).boundary.length = T.boundary.length :=
  MarkedTriple.pullbackGen_boundary_length T Y k' q g

def genIndex (T : MarkedTriple.{u}) (Y : Scheme.{u}) (k' : Type u) [Field k']
    (q : Y ⟶ Spec (CommRingCat.of k')) (g : Y ⟶ T.scheme) :
    Fin T.boundary.length → Fin (T.pullbackGen Y k' q g).boundary.length :=
  pullbackGenIndex T Y k' q g

@[simp]
theorem genIndex_val (T : MarkedTriple.{u}) (Y : Scheme.{u}) (k' : Type u) [Field k']
    (q : Y ⟶ Spec (CommRingCat.of k')) (g : Y ⟶ T.scheme) (j : Fin T.boundary.length) :
    ((genIndex T Y k' q g j : Fin (T.pullbackGen Y k' q g).boundary.length) : ℕ) = (j : ℕ) :=
  pullbackGenIndex_val T Y k' q g j

def genIndexBack (T : MarkedTriple.{u}) (Y : Scheme.{u}) (k' : Type u) [Field k']
    (q : Y ⟶ Spec (CommRingCat.of k')) (g : Y ⟶ T.scheme) :
    Fin (T.pullbackGen Y k' q g).boundary.length → Fin T.boundary.length :=
  Fin.cast (MarkedTriple.pullbackGen_boundary_length T Y k' q g)

@[simp]
theorem genIndexBack_val (T : MarkedTriple.{u}) (Y : Scheme.{u}) (k' : Type u) [Field k']
    (q : Y ⟶ Spec (CommRingCat.of k')) (g : Y ⟶ T.scheme)
    (j : Fin (T.pullbackGen Y k' q g).boundary.length) :
    ((genIndexBack T Y k' q g j : Fin T.boundary.length) : ℕ) = (j : ℕ) :=
  rfl

@[simp]
theorem genIndexBack_genIndex (T : MarkedTriple.{u}) (Y : Scheme.{u}) (k' : Type u) [Field k']
    (q : Y ⟶ Spec (CommRingCat.of k')) (g : Y ⟶ T.scheme) (j : Fin T.boundary.length) :
    genIndexBack T Y k' q g (genIndex T Y k' q g j) = j := by
  apply Fin.val_injective
  rw [genIndexBack_val, genIndex_val]

@[simp]
theorem genIndex_genIndexBack (T : MarkedTriple.{u}) (Y : Scheme.{u}) (k' : Type u) [Field k']
    (q : Y ⟶ Spec (CommRingCat.of k')) (g : Y ⟶ T.scheme)
    (j : Fin (T.pullbackGen Y k' q g).boundary.length) :
    genIndex T Y k' q g (genIndexBack T Y k' q g j) = j := by
  apply Fin.val_injective
  rw [genIndex_val, genIndexBack_val]

def genIndexAlong (T : MarkedTriple.{u}) (Y : Scheme.{u})
    (q : Y ⟶ Spec (CommRingCat.of T.base)) (g : Y ⟶ T.scheme) :
    Fin T.boundary.length → Fin (T.pullbackAlong Y q g).boundary.length :=
  pullbackAlongIndex T Y q g

@[simp]
theorem genIndexAlong_val (T : MarkedTriple.{u}) (Y : Scheme.{u})
    (q : Y ⟶ Spec (CommRingCat.of T.base)) (g : Y ⟶ T.scheme) (j : Fin T.boundary.length) :
    ((genIndexAlong T Y q g j : Fin (T.pullbackAlong Y q g).boundary.length) : ℕ) = (j : ℕ) :=
  pullbackAlongIndex_val T Y q g j

theorem exists_monomial_form_of_isLocallyMonomialTriple (T : MarkedTriple.{u})
    (hT : IsLocallyMonomialTriple T) (x : ↥T.scheme) (hx : x ∈ coSupport T.ideal T.mult) :
    ∃ U : T.scheme.Opens, x ∈ U ∧ ∃ a : Fin T.boundary.length → ℕ,
      T.ideal.comap U.ι =
        (List.ofFn fun i : Fin T.boundary.length =>
          (T.boundary.get i).comap U.ι ^ a i).foldr (· * ·) ⊤ := by
  obtain ⟨U, hxU, a, hmon⟩ := hT.monomialNear x hx
  exact ⟨U, hxU, a, hmon⟩

theorem isLocallyMonomialTriple_of_monomial_form (T : MarkedTriple.{u}) (hV : T.Valid)
    (h : ∀ x ∈ coSupport T.ideal T.mult,
      ∃ U : T.scheme.Opens, x ∈ U ∧ ∃ a : Fin T.boundary.length → ℕ,
        T.ideal.comap U.ι =
          (List.ofFn fun i : Fin T.boundary.length =>
            (T.boundary.get i).comap U.ι ^ a i).foldr (· * ·) ⊤) :
    IsLocallyMonomialTriple T := by
  refine ⟨hV, ?_⟩
  intro x hx
  obtain ⟨U, hxU, a, hmon⟩ := h x hx
  exact ⟨U, hxU, a, hmon⟩

def ComapCenterCompatible (T : MarkedTriple.{u}) (Y : Scheme.{u}) (k' : Type u) [Field k']
    (q : Y ⟶ Spec (CommRingCat.of k')) (g : Y ⟶ T.scheme) : Prop :=
  ∀ (J : Finset (Fin T.boundary.length)) (𝒞 : Set (Set ↥T.scheme)),
    𝒞 ⊆ components T.boundary J →
    ∀ hop : IsOpen (⇑(interIdeal T.boundary J).subschemeι ⁻¹' ⋃₀ 𝒞),
      ∃ hop' : IsOpen (⇑(interIdeal (T.pullbackGen Y k' q g).boundary
          (Finset.image (genIndex T Y k' q g) J)).subschemeι ⁻¹'
          ⋃₀ {C' | C' ∈ components (T.pullbackGen Y k' q g).boundary
              (Finset.image (genIndex T Y k' q g) J) ∧ ∃ C ∈ 𝒞, Set.MapsTo (⇑g) C' C}),
        (componentsIdeal T.boundary J 𝒞 hop).comap g =
          componentsIdeal (T.pullbackGen Y k' q g).boundary
            (Finset.image (genIndex T Y k' q g) J)
            {C' | C' ∈ components (T.pullbackGen Y k' q g).boundary
              (Finset.image (genIndex T Y k' q g) J) ∧ ∃ C ∈ 𝒞, Set.MapsTo (⇑g) C' C} hop'

structure TransportPackage (T : MarkedTriple.{u}) (Y : Scheme.{u}) (k' : Type u) [Field k']
    (q : Y ⟶ Spec (CommRingCat.of k')) (g : Y ⟶ T.scheme) : Prop where
  comapCenter : ∀ (J : Finset (Fin T.boundary.length)) (𝒞 : Set (Set ↥T.scheme)),
    𝒞 ⊆ components T.boundary J →
    ∀ hop : IsOpen (⇑(interIdeal T.boundary J).subschemeι ⁻¹' ⋃₀ 𝒞),
      ∃ hop' : IsOpen (⇑(interIdeal (T.pullbackGen Y k' q g).boundary
          (Finset.image (genIndex T Y k' q g) J)).subschemeι ⁻¹'
          ⋃₀ {C' | C' ∈ components (T.pullbackGen Y k' q g).boundary
              (Finset.image (genIndex T Y k' q g) J) ∧ ∃ C ∈ 𝒞, Set.MapsTo (⇑g) C' C}),
        (componentsIdeal T.boundary J 𝒞 hop).comap g =
          componentsIdeal (T.pullbackGen Y k' q g).boundary
            (Finset.image (genIndex T Y k' q g) J)
            {C' | C' ∈ components (T.pullbackGen Y k' q g).boundary
              (Finset.image (genIndex T Y k' q g) J) ∧ ∃ C ∈ 𝒞, Set.MapsTo (⇑g) C' C} hop'
  componentsDown : ∀ (J : Finset (Fin T.boundary.length)),
    ∀ C' ∈ components (T.pullbackGen Y k' q g).boundary (Finset.image (genIndex T Y k' q g) J),
      ∃ C ∈ components T.boundary J, Set.MapsTo (⇑g) C' C ∧
        ∀ (ξ' : ↥Y) (ξ : ↥T.scheme), IsGenericPoint ξ' C' → IsGenericPoint ξ C → g ξ' = ξ
  componentsUp : ∀ (J : Finset (Fin T.boundary.length)),
    ∀ C ∈ components T.boundary J, ∀ y : ↥Y, g y ∈ C →
      ∃ C' ∈ components (T.pullbackGen Y k' q g).boundary (Finset.image (genIndex T Y k' q g) J),
        y ∈ C' ∧
          ∀ (ξ' : ↥Y) (ξ : ↥T.scheme), IsGenericPoint ξ' C' → IsGenericPoint ξ C → g ξ' = ξ
  orderAtComap : ∀ (I : T.scheme.IdealSheafData) (y : ↥Y), orderAt (I.comap g) y = orderAt I (g y)

theorem TransportPackage.comapCenterCompatible {T : MarkedTriple.{u}} {Y : Scheme.{u}}
    {k' : Type u} [Field k'] {q : Y ⟶ Spec (CommRingCat.of k')} {g : Y ⟶ T.scheme}
    (hP : TransportPackage T Y k' q g) : ComapCenterCompatible T Y k' q g :=
  hP.comapCenter

theorem key_le_iff {Y Y' : Scheme.{u}} (I : Y.IdealSheafData) (m : ℕ) (L : List Y.IdealSheafData)
    (I' : Y'.IdealSheafData) (m' : ℕ) (L' : List Y'.IdealSheafData) :
    (key I m L).Le (key I' m' L') ↔
      ((key I m L).Lt (key I' m' L') ∨
        (minLevel I m L = minLevel I' m' L' ∧ maxOrder I m L = maxOrder I' m' L' ∧
          sortedPositions (chosenIndices I m L) = sortedPositions (chosenIndices I' m' L'))) :=
  Iff.rfl

theorem minLevel_ne_zero_and_le (_hGeom : MonomialGeomInputs.{u}) (T : MarkedTriple.{u})
    (Y : Scheme.{u}) (k' : Type u) [Field k'] (q : Y ⟶ Spec (CommRingCat.of k'))
    (g : Y ⟶ T.scheme) (_hT : IsLocallyMonomialTriple T)
    (_hT' : IsLocallyMonomialTriple (T.pullbackGen Y k' q g))
    (hP : TransportPackage T Y k' q g)
    (h0 : minLevel (T.pullbackGen Y k' q g).ideal (T.pullbackGen Y k' q g).mult
        (T.pullbackGen Y k' q g).boundary ≠ 0) :
    minLevel T.ideal T.mult T.boundary ≠ 0 ∧
      minLevel T.ideal T.mult T.boundary ≤
        minLevel (T.pullbackGen Y k' q g).ideal (T.pullbackGen Y k' q g).mult
          (T.pullbackGen Y k' q g).boundary := by
  obtain ⟨J', C', hcard', hmem', hord'⟩ :=
    exists_isCandidate_minLevel (T.pullbackGen Y k' q g).ideal
      (T.pullbackGen Y k' q g).mult (T.pullbackGen Y k' q g).boundary h0
  have hinj : Function.Injective (genIndexBack T Y k' q g) := by
    intro a b hab
    apply Fin.val_injective
    have h := congrArg (fun z : Fin T.boundary.length => (z : ℕ)) hab
    simpa using h
  have hJ : Finset.image (genIndex T Y k' q g)
      (Finset.image (genIndexBack T Y k' q g) J') = J' := by
    ext x
    constructor
    · intro hx
      obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 hx
      obtain ⟨b, hb, rfl⟩ := Finset.mem_image.1 ha
      rwa [genIndex_genIndexBack]
    · intro hx
      exact Finset.mem_image.2 ⟨genIndexBack T Y k' q g x,
        Finset.mem_image.2 ⟨x, hx, rfl⟩, genIndex_genIndexBack T Y k' q g x⟩
  obtain ⟨C, hC, -, hgen⟩ :=
    hP.componentsDown (Finset.image (genIndexBack T Y k' q g) J') C'
      (by rw [hJ]; exact hmem')
  have h4 : g (irreducible_of_mem_components hmem').genericPoint
      = (irreducible_of_mem_components hC).genericPoint :=
    hgen _ _ (isGenericPoint_genericPoint_of_mem_components hmem')
      (isGenericPoint_genericPoint_of_mem_components hC)
  have heq : orderAlong (T.pullbackGen Y k' q g).ideal C' = orderAlong T.ideal C := by
    have e1 : orderAlong (T.pullbackGen Y k' q g).ideal C'
        = orderAt (T.pullbackGen Y k' q g).ideal
            (irreducible_of_mem_components hmem').genericPoint :=
      orderAlong_eq_orderAt_genericPoint _ hmem'
    have e2 : orderAt (T.pullbackGen Y k' q g).ideal
          (irreducible_of_mem_components hmem').genericPoint
        = orderAt T.ideal (g (irreducible_of_mem_components hmem').genericPoint) :=
      hP.orderAtComap T.ideal _
    have e3 : orderAlong T.ideal C
        = orderAt T.ideal (irreducible_of_mem_components hC).genericPoint :=
      orderAlong_eq_orderAt_genericPoint _ hC
    rw [e1, e2, h4, e3]
  have hord2 : (T.mult : ℕ∞) ≤ orderAlong T.ideal C := by
    have hx : (T.mult : ℕ∞) ≤ orderAlong (T.pullbackGen Y k' q g).ideal C' := hord'
    rw [heq] at hx
    exact hx
  have hcardJ : (Finset.image (genIndexBack T Y k' q g) J').card = J'.card :=
    Finset.card_image_of_injective J' hinj
  have hcand : IsCandidate T.ideal T.mult T.boundary
      (minLevel (T.pullbackGen Y k' q g).ideal (T.pullbackGen Y k' q g).mult
        (T.pullbackGen Y k' q g).boundary)
      (Finset.image (genIndexBack T Y k' q g) J') C :=
    ⟨hcardJ.trans hcard', hC, hord2⟩
  have hone : 1 ≤ minLevel (T.pullbackGen Y k' q g).ideal (T.pullbackGen Y k' q g).mult
      (T.pullbackGen Y k' q g).boundary := Nat.pos_of_ne_zero h0
  have hex : ∃ r : ℕ, 1 ≤ r ∧ ∃ (J : Finset (Fin T.boundary.length)) (C : Set ↥T.scheme),
      IsCandidate T.ideal T.mult T.boundary r J C :=
    ⟨minLevel (T.pullbackGen Y k' q g).ideal (T.pullbackGen Y k' q g).mult
        (T.pullbackGen Y k' q g).boundary, hone,
      Finset.image (genIndexBack T Y k' q g) J', C, hcand⟩
  have hspec := minLevel_spec T.ideal T.mult T.boundary hex
  refine ⟨?_, hspec.2.2 _ hone _ _ hcand⟩
  have h1 := hspec.1
  omega

theorem maxOrder_le_of_minLevel_eq (hGeom : MonomialGeomInputs.{u}) (T : MarkedTriple.{u})
    (Y : Scheme.{u}) (k' : Type u) [Field k'] (q : Y ⟶ Spec (CommRingCat.of k'))
    (g : Y ⟶ T.scheme) (hT : IsLocallyMonomialTriple T)
    (hT' : IsLocallyMonomialTriple (T.pullbackGen Y k' q g))
    (hP : TransportPackage T Y k' q g)
    (hmin : minLevel (T.pullbackGen Y k' q g).ideal (T.pullbackGen Y k' q g).mult
        (T.pullbackGen Y k' q g).boundary = minLevel T.ideal T.mult T.boundary)
    (h0 : minLevel T.ideal T.mult T.boundary ≠ 0) :
    maxOrder (T.pullbackGen Y k' q g).ideal (T.pullbackGen Y k' q g).mult
        (T.pullbackGen Y k' q g).boundary ≤ maxOrder T.ideal T.mult T.boundary := by
  have h0' : minLevel (T.pullbackGen Y k' q g).ideal (T.pullbackGen Y k' q g).mult
      (T.pullbackGen Y k' q g).boundary ≠ 0 := by
    rw [hmin]
    exact h0
  obtain ⟨J', C', hcand', hord'⟩ := (maxOrder_spec hGeom hT' h0').1
  have hcandSplit :
      J'.card = minLevel (T.pullbackGen Y k' q g).ideal (T.pullbackGen Y k' q g).mult
          (T.pullbackGen Y k' q g).boundary ∧
        C' ∈ components (T.pullbackGen Y k' q g).boundary J' ∧
        ((T.pullbackGen Y k' q g).mult : ℕ∞) ≤
          orderAlong (T.pullbackGen Y k' q g).ideal C' := hcand'
  obtain ⟨hcard', hmemC', hmult'⟩ := hcandSplit
  have hback_inj : Function.Injective (genIndexBack T Y k' q g) := by
    intro a b hab
    apply Fin.val_injective
    have h := congrArg Fin.val hab
    rwa [genIndexBack_val, genIndexBack_val] at h
  have himg : Finset.image (genIndex T Y k' q g)
      (Finset.image (genIndexBack T Y k' q g) J') = J' := by
    apply Finset.ext
    intro j
    constructor
    · intro hj
      obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 hj
      obtain ⟨b, hb, rfl⟩ := Finset.mem_image.1 ha
      rw [genIndex_genIndexBack]
      exact hb
    · intro hj
      exact Finset.mem_image.2 ⟨genIndexBack T Y k' q g j,
        Finset.mem_image.2 ⟨j, hj, rfl⟩, genIndex_genIndexBack T Y k' q g j⟩
  have hmem : C' ∈ components (T.pullbackGen Y k' q g).boundary
      (Finset.image (genIndex T Y k' q g) (Finset.image (genIndexBack T Y k' q g) J')) := by
    rw [himg]
    exact hmemC'
  obtain ⟨C, hC, _hmaps, hgen⟩ :=
    hP.componentsDown (Finset.image (genIndexBack T Y k' q g) J') C' hmem
  have hg : g (irreducible_of_mem_components hmemC').genericPoint =
      (irreducible_of_mem_components hC).genericPoint :=
    hgen _ _ (isGenericPoint_genericPoint_of_mem_components hmemC')
      (isGenericPoint_genericPoint_of_mem_components hC)
  have hord : orderAlong (T.pullbackGen Y k' q g).ideal C' = orderAlong T.ideal C := by
    rw [orderAlong_eq_orderAt_genericPoint (T.pullbackGen Y k' q g).ideal hmemC',
      orderAlong_eq_orderAt_genericPoint T.ideal hC, ← hg]
    exact hP.orderAtComap T.ideal (irreducible_of_mem_components hmemC').genericPoint
  have hcardJ : (Finset.image (genIndexBack T Y k' q g) J').card
      = minLevel T.ideal T.mult T.boundary := by
    rw [Finset.card_image_of_injective _ hback_inj, hcard']
    exact hmin
  have hmultC : (T.mult : ℕ∞) ≤ orderAlong T.ideal C := by
    have hb := hmult'
    rw [hord] at hb
    exact hb
  have hcandT : IsCandidate T.ideal T.mult T.boundary (minLevel T.ideal T.mult T.boundary)
      (Finset.image (genIndexBack T Y k' q g) J') C :=
    And.intro hcardJ (And.intro hC hmultC)
  have hfinal := (maxOrder_spec hGeom hT h0).2.1 _ _ hcandT
  rw [← hord', hord]
  exact hfinal

private theorem key_lt_iff_lex {Y Y' : Scheme.{u}} (I : Y.IdealSheafData) (m : ℕ)
    (L : List Y.IdealSheafData) (I' : Y'.IdealSheafData) (m' : ℕ)
    (L' : List Y'.IdealSheafData) :
    (key I m L).Lt (key I' m' L') ↔
      (minLevel I m L < minLevel I' m' L' ∨
        (minLevel I m L = minLevel I' m' L' ∧
          (maxOrder I' m' L' < maxOrder I m L ∨
            (maxOrder I m L = maxOrder I' m' L' ∧
              List.Lex (· < ·) (sortedPositions (chosenIndices I m L))
                (sortedPositions (chosenIndices I' m' L')))))) :=
  Iff.rfl

private theorem genIndexBack_injective (T : MarkedTriple.{u}) (Y : Scheme.{u})
    (k' : Type u) [Field k'] (q : Y ⟶ Spec (CommRingCat.of k')) (g : Y ⟶ T.scheme) :
    Function.Injective (genIndexBack T Y k' q g) := by
  intro a b h
  apply Fin.val_injective
  rw [← genIndexBack_val T Y k' q g a, ← genIndexBack_val T Y k' q g b, h]

private theorem genIndex_strictMono (T : MarkedTriple.{u}) (Y : Scheme.{u}) (k' : Type u)
    [Field k'] (q : Y ⟶ Spec (CommRingCat.of k')) (g : Y ⟶ T.scheme) :
    StrictMono (genIndex T Y k' q g) := by
  intro a b hab
  have h : (a : ℕ) < (b : ℕ) := Fin.lt_def.mp hab
  rw [Fin.lt_def, genIndex_val, genIndex_val]
  exact h

private theorem sortedPositions_image_genIndex (T : MarkedTriple.{u}) (Y : Scheme.{u})
    (k' : Type u) [Field k'] (q : Y ⟶ Spec (CommRingCat.of k')) (g : Y ⟶ T.scheme)
    (J : Finset (Fin T.boundary.length)) :
    sortedPositions (Finset.image (genIndex T Y k' q g) J) = sortedPositions J := by
  rw [sortedPositions_image_of_strictMono (genIndex T Y k' q g)
    (genIndex_strictMono T Y k' q g) J]
  simp only [genIndex_val]
  rfl

private theorem orderAlong_pullbackGen_eq_orderAlong (T : MarkedTriple.{u}) (Y : Scheme.{u})
    (k' : Type u) [Field k'] (q : Y ⟶ Spec (CommRingCat.of k')) (g : Y ⟶ T.scheme)
    (hP : TransportPackage T Y k' q g) (J : Finset (Fin T.boundary.length))
    (C' : Set ↥Y) (C : Set ↥T.scheme)
    (hC' : C' ∈ components (T.pullbackGen Y k' q g).boundary
      (Finset.image (genIndex T Y k' q g) J))
    (hC : C ∈ components T.boundary J)
    (hgen : ∀ (ξ' : ↥Y) (ξ : ↥T.scheme), IsGenericPoint ξ' C' → IsGenericPoint ξ C → g ξ' = ξ) :
    orderAlong (T.pullbackGen Y k' q g).ideal C' = orderAlong T.ideal C := by
  have h1 := orderAlong_eq_orderAt_genericPoint (T.pullbackGen Y k' q g).ideal hC'
  have h2 := orderAlong_eq_orderAt_genericPoint T.ideal hC
  have hg := hgen (irreducible_of_mem_components hC').genericPoint
      (irreducible_of_mem_components hC).genericPoint
      (isGenericPoint_genericPoint_of_mem_components hC')
      (isGenericPoint_genericPoint_of_mem_components hC)
  have h3 := hP.orderAtComap T.ideal (irreducible_of_mem_components hC').genericPoint
  exact h1.trans (h3.trans ((congrArg (orderAt T.ideal) hg).trans h2.symm))

theorem minLevel_eq_zero_or_key_le (hGeom : MonomialGeomInputs.{u}) (T : MarkedTriple.{u})
    (Y : Scheme.{u}) (k' : Type u) [Field k'] (q : Y ⟶ Spec (CommRingCat.of k'))
    (g : Y ⟶ T.scheme) (hT : IsLocallyMonomialTriple T)
    (hT' : IsLocallyMonomialTriple (T.pullbackGen Y k' q g))
    (hP : TransportPackage T Y k' q g) :
    minLevel (T.pullbackGen Y k' q g).ideal (T.pullbackGen Y k' q g).mult
        (T.pullbackGen Y k' q g).boundary = 0 ∨
      (key T.ideal T.mult T.boundary).Le
        (key (T.pullbackGen Y k' q g).ideal (T.pullbackGen Y k' q g).mult
          (T.pullbackGen Y k' q g).boundary) := by
  by_cases h0' : minLevel (T.pullbackGen Y k' q g).ideal (T.pullbackGen Y k' q g).mult
      (T.pullbackGen Y k' q g).boundary = 0
  · exact Or.inl h0'
  refine Or.inr ?_
  obtain ⟨h0, hle⟩ := minLevel_ne_zero_and_le hGeom T Y k' q g hT hT' hP h0'
  rw [key_le_iff, key_lt_iff_lex]
  rcases lt_or_eq_of_le hle with hlt | heq
  · exact Or.inl (Or.inl hlt)
  have hmaxle := maxOrder_le_of_minLevel_eq hGeom T Y k' q g hT hT' hP heq.symm h0
  rcases lt_or_eq_of_le hmaxle with hmlt | hmeq
  · exact Or.inl (Or.inr ⟨heq, Or.inl hmlt⟩)
  have hoptT := chosenIndices_optimal hGeom hT h0
  have hoptT' := chosenIndices_optimal hGeom hT' h0'
  have hbest' : ∃ C : Set ↥Y,
      IsCandidate (T.pullbackGen Y k' q g).ideal (T.pullbackGen Y k' q g).mult
        (T.pullbackGen Y k' q g).boundary
        (minLevel (T.pullbackGen Y k' q g).ideal (T.pullbackGen Y k' q g).mult
          (T.pullbackGen Y k' q g).boundary)
        (chosenIndices (T.pullbackGen Y k' q g).ideal (T.pullbackGen Y k' q g).mult
          (T.pullbackGen Y k' q g).boundary) C ∧
        orderAlong (T.pullbackGen Y k' q g).ideal C =
          maxOrder (T.pullbackGen Y k' q g).ideal (T.pullbackGen Y k' q g).mult
            (T.pullbackGen Y k' q g).boundary := And.left hoptT'
  obtain ⟨C', hcand', hordC'⟩ := hbest'
  have hmemC' : C' ∈ components (T.pullbackGen Y k' q g).boundary
      (chosenIndices (T.pullbackGen Y k' q g).ideal (T.pullbackGen Y k' q g).mult
        (T.pullbackGen Y k' q g).boundary) := And.left (And.right hcand')
  have hmultC' : ((T.pullbackGen Y k' q g).mult : ℕ∞) ≤
      orderAlong (T.pullbackGen Y k' q g).ideal C' := And.right (And.right hcand')
  have hex : ∃ B : Finset (Fin T.boundary.length),
      Finset.image (genIndex T Y k' q g) B =
          chosenIndices (T.pullbackGen Y k' q g).ideal (T.pullbackGen Y k' q g).mult
            (T.pullbackGen Y k' q g).boundary ∧
        B.card = (chosenIndices (T.pullbackGen Y k' q g).ideal
          (T.pullbackGen Y k' q g).mult (T.pullbackGen Y k' q g).boundary).card := by
    refine ⟨Finset.image (genIndexBack T Y k' q g)
      (chosenIndices (T.pullbackGen Y k' q g).ideal (T.pullbackGen Y k' q g).mult
        (T.pullbackGen Y k' q g).boundary), ?_, ?_⟩
    · rw [Finset.image_image]
      have hcomp : (genIndex T Y k' q g) ∘ (genIndexBack T Y k' q g) = id :=
        funext (genIndex_genIndexBack T Y k' q g)
      rw [hcomp, Finset.image_id]
    · exact Finset.card_image_of_injective _ (genIndexBack_injective T Y k' q g)
  obtain ⟨B, hBim, hBcard⟩ := hex
  have hmemB : C' ∈ components (T.pullbackGen Y k' q g).boundary
      (Finset.image (genIndex T Y k' q g) B) := by
    rw [hBim]
    exact hmemC'
  obtain ⟨C, hC, -, hgenC⟩ := hP.componentsDown B C' hmemB
  have hordEq : orderAlong (T.pullbackGen Y k' q g).ideal C' = orderAlong T.ideal C :=
    orderAlong_pullbackGen_eq_orderAlong T Y k' q g hP B C' C hmemB hC hgenC
  have hcardB : B.card = minLevel T.ideal T.mult T.boundary := by
    rw [hBcard, card_chosenIndices hGeom hT' h0']
    exact heq.symm
  have hmultC : (T.mult : ℕ∞) ≤ orderAlong T.ideal C := by
    rw [← hordEq]
    exact hmultC'
  have hmaxC : orderAlong T.ideal C = maxOrder T.ideal T.mult T.boundary := by
    rw [← hordEq, hordC']
    exact hmeq
  have hbestB : IsBest T.ideal T.mult T.boundary B :=
    Exists.intro C (And.intro (And.intro hcardB (And.intro hC hmultC)) hmaxC)
  have hnotlex := And.right hoptT B hbestB
  have hsp : sortedPositions (chosenIndices (T.pullbackGen Y k' q g).ideal
      (T.pullbackGen Y k' q g).mult (T.pullbackGen Y k' q g).boundary) =
      sortedPositions B := by
    rw [← hBim]
    exact sortedPositions_image_genIndex T Y k' q g B
  rcases trichotomous_of (List.Lex (· < ·))
      (sortedPositions (chosenIndices T.ideal T.mult T.boundary))
      (sortedPositions (chosenIndices (T.pullbackGen Y k' q g).ideal
        (T.pullbackGen Y k' q g).mult (T.pullbackGen Y k' q g).boundary)) with
    hlex | hlexeq | hlex
  · exact Or.inl (Or.inr ⟨heq, Or.inr ⟨hmeq.symm, hlex⟩⟩)
  · exact Or.inr ⟨heq, hmeq.symm, hlexeq⟩
  · rw [hsp] at hlex
    exact absurd hlex hnotlex

theorem chosenIndices_pullbackGen_eq_image (T : MarkedTriple.{u}) (Y : Scheme.{u}) (k' : Type u)
    [Field k'] (q : Y ⟶ Spec (CommRingCat.of k')) (g : Y ⟶ T.scheme)
    (h : sortedPositions (chosenIndices T.ideal T.mult T.boundary) =
      sortedPositions (chosenIndices (T.pullbackGen Y k' q g).ideal
        (T.pullbackGen Y k' q g).mult (T.pullbackGen Y k' q g).boundary)) :
    chosenIndices (T.pullbackGen Y k' q g).ideal (T.pullbackGen Y k' q g).mult
        (T.pullbackGen Y k' q g).boundary =
      Finset.image (genIndex T Y k' q g) (chosenIndices T.ideal T.mult T.boundary) := by
  apply Finset.ext
  intro j'
  constructor
  · intro hj'
    have hmem : ((j' : ℕ)) ∈ sortedPositions (chosenIndices (T.pullbackGen Y k' q g).ideal
        (T.pullbackGen Y k' q g).mult (T.pullbackGen Y k' q g).boundary) :=
      (mem_sortedPositions _ _).2 ⟨j', hj', rfl⟩
    rw [← h] at hmem
    obtain ⟨j, hj, hval⟩ := (mem_sortedPositions _ _).1 hmem
    refine Finset.mem_image.2 ⟨j, hj, ?_⟩
    apply Fin.val_injective
    rw [genIndex_val]
    exact hval
  · intro hj'
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.1 hj'
    have hmem : ((j : ℕ)) ∈ sortedPositions (chosenIndices T.ideal T.mult T.boundary) :=
      (mem_sortedPositions _ _).2 ⟨j, hj, rfl⟩
    rw [h] at hmem
    obtain ⟨j2, hj2, hval⟩ := (mem_sortedPositions _ _).1 hmem
    have hj2eq : j2 = genIndex T Y k' q g j := by
      apply Fin.val_injective
      rw [genIndex_val]
      exact hval
    rwa [hj2eq] at hj2

private theorem componentsIdeal_eq_of_args_eq {Y : Scheme.{u}} (L : List Y.IdealSheafData)
    (J J' : Finset (Fin L.length)) (𝒞 𝒞' : Set (Set ↥Y)) (hJ : J = J') (h𝒞 : 𝒞 = 𝒞')
    (hop : IsOpen (⇑(interIdeal L J).subschemeι ⁻¹' ⋃₀ 𝒞))
    (hop' : IsOpen (⇑(interIdeal L J').subschemeι ⁻¹' ⋃₀ 𝒞')) :
    componentsIdeal L J 𝒞 hop = componentsIdeal L J' 𝒞' hop' := by
  subst hJ
  subst h𝒞
  rfl

theorem centerIdeal_pullbackGen_eq_comap (hGeom : MonomialGeomInputs.{u}) (T : MarkedTriple.{u})
    (Y : Scheme.{u}) (k' : Type u) [Field k'] (q : Y ⟶ Spec (CommRingCat.of k'))
    (g : Y ⟶ T.scheme) (hT : IsLocallyMonomialTriple T)
    (hT' : IsLocallyMonomialTriple (T.pullbackGen Y k' q g))
    (hP : TransportPackage T Y k' q g)
    (hmin : minLevel (T.pullbackGen Y k' q g).ideal (T.pullbackGen Y k' q g).mult
        (T.pullbackGen Y k' q g).boundary = minLevel T.ideal T.mult T.boundary)
    (hmax : maxOrder (T.pullbackGen Y k' q g).ideal (T.pullbackGen Y k' q g).mult
        (T.pullbackGen Y k' q g).boundary = maxOrder T.ideal T.mult T.boundary)
    (hch : chosenIndices (T.pullbackGen Y k' q g).ideal (T.pullbackGen Y k' q g).mult
        (T.pullbackGen Y k' q g).boundary =
      Finset.image (genIndex T Y k' q g) (chosenIndices T.ideal T.mult T.boundary)) :
    centerIdeal (T.pullbackGen Y k' q g).ideal (T.pullbackGen Y k' q g).mult
        (T.pullbackGen Y k' q g).boundary =
      (centerIdeal T.ideal T.mult T.boundary).comap g := by
  by_cases h0 : minLevel T.ideal T.mult T.boundary = 0
  · have h0' : minLevel (T.pullbackGen Y k' q g).ideal (T.pullbackGen Y k' q g).mult
        (T.pullbackGen Y k' q g).boundary = 0 := by rw [hmin]; exact h0
    rw [centerIdeal_eq_top_of_minLevel_eq_zero _ _ _ h0']
    rw [centerIdeal_eq_top_of_minLevel_eq_zero _ _ _ h0]
    exact (Scheme.IdealSheafData.comap_top g).symm
  · have h0' : minLevel (T.pullbackGen Y k' q g).ideal (T.pullbackGen Y k' q g).mult
        (T.pullbackGen Y k' q g).boundary ≠ 0 := by rw [hmin]; exact h0
    obtain ⟨hop', heq⟩ := hP.comapCenter (chosenIndices T.ideal T.mult T.boundary)
      (optimalComponents T.ideal T.mult T.boundary)
      (optimalComponents_subset_components T.ideal T.mult T.boundary)
      (isOpen_preimage_sUnion_optimalComponents hGeom hT)
    have hSet : optimalComponents (T.pullbackGen Y k' q g).ideal
          (T.pullbackGen Y k' q g).mult (T.pullbackGen Y k' q g).boundary =
        {C' | C' ∈ components (T.pullbackGen Y k' q g).boundary
            (Finset.image (genIndex T Y k' q g) (chosenIndices T.ideal T.mult T.boundary)) ∧
          ∃ C ∈ optimalComponents T.ideal T.mult T.boundary, Set.MapsTo (⇑g) C' C} := by
      ext C'
      simp only [Set.mem_ofPred_eq]
      constructor
      · intro hmem
        obtain ⟨hcand, hordC'⟩ := (mem_optimalComponents_iff _ _ _ C').1 hmem
        obtain ⟨hcardJ', hmemC', hmultC'⟩ := hcand
        rw [hch] at hmemC'
        refine ⟨hmemC', ?_⟩
        obtain ⟨C, hC, hmaps, hgen⟩ :=
          hP.componentsDown (chosenIndices T.ideal T.mult T.boundary) C' hmemC'
        have hord : orderAlong (T.pullbackGen Y k' q g).ideal C' = orderAlong T.ideal C :=
          orderAlong_pullbackGen_eq_orderAlong T Y k' q g hP
            (chosenIndices T.ideal T.mult T.boundary) C' C hmemC' hC hgen
        refine ⟨C, (mem_optimalComponents_iff _ _ _ C).2
          ⟨⟨card_chosenIndices hGeom hT h0, hC, ?_⟩, ?_⟩, hmaps⟩
        · rw [← hord]
          exact hmultC'
        · rw [← hord, hordC']
          exact hmax
      · rintro ⟨hmemC', C, hCopt, hmaps⟩
        obtain ⟨hcandC, hordC⟩ := (mem_optimalComponents_iff _ _ _ C).1 hCopt
        obtain ⟨hcardJ, hCmem, hmultC⟩ := hcandC
        obtain ⟨C₀, hC₀, hmaps₀, hgen⟩ :=
          hP.componentsDown (chosenIndices T.ideal T.mult T.boundary) C' hmemC'
        obtain ⟨x, hx⟩ := (irreducible_of_mem_components hmemC').nonempty
        have hCC₀ : C₀ = C := by
          by_contra hne
          exact Set.disjoint_left.1
            (hGeom.components_disjoint T hT.valid _ C₀ hC₀ C hCmem hne) (hmaps₀ hx) (hmaps hx)
        have hord : orderAlong (T.pullbackGen Y k' q g).ideal C' = orderAlong T.ideal C₀ :=
          orderAlong_pullbackGen_eq_orderAlong T Y k' q g hP
            (chosenIndices T.ideal T.mult T.boundary) C' C₀ hmemC' hC₀ hgen
        refine (mem_optimalComponents_iff _ _ _ C').2
          ⟨⟨card_chosenIndices hGeom hT' h0', ?_, ?_⟩, ?_⟩
        · rw [hch]
          exact hmemC'
        · rw [hord, hCC₀]
          exact hmultC
        · rw [hord, hCC₀, hordC]
          exact hmax.symm
    rw [centerIdeal_eq_componentsIdeal hGeom hT' h0',
      centerIdeal_eq_componentsIdeal hGeom hT h0, heq]
    exact componentsIdeal_eq_of_args_eq _ _ _ _ _ hch hSet _ _

theorem centerIdeal_pullbackAlong_eq_comap (hGeom : MonomialGeomInputs.{u}) (T : MarkedTriple.{u})
    (Y : Scheme.{u}) (q : Y ⟶ Spec (CommRingCat.of T.base)) (g : Y ⟶ T.scheme)
    (hT : IsLocallyMonomialTriple T)
    (hT' : IsLocallyMonomialTriple (T.pullbackAlong Y q g))
    (hP : TransportPackage T Y T.base q g)
    (hmin : minLevel (T.pullbackAlong Y q g).ideal (T.pullbackAlong Y q g).mult
        (T.pullbackAlong Y q g).boundary = minLevel T.ideal T.mult T.boundary)
    (hmax : maxOrder (T.pullbackAlong Y q g).ideal (T.pullbackAlong Y q g).mult
        (T.pullbackAlong Y q g).boundary = maxOrder T.ideal T.mult T.boundary)
    (hch : chosenIndices (T.pullbackAlong Y q g).ideal (T.pullbackAlong Y q g).mult
        (T.pullbackAlong Y q g).boundary =
      Finset.image (genIndexAlong T Y q g) (chosenIndices T.ideal T.mult T.boundary)) :
    centerIdeal (T.pullbackAlong Y q g).ideal (T.pullbackAlong Y q g).mult
        (T.pullbackAlong Y q g).boundary =
      (centerIdeal T.ideal T.mult T.boundary).comap g := by
  have hT2 : IsLocallyMonomialTriple (T.pullbackGen Y T.base q g) := by
    rw [MarkedTriple.pullbackGen_eq_pullbackAlong T Y q g]
    exact hT'
  exact centerIdeal_pullbackGen_eq_comap hGeom T Y T.base q g hT hT2 hP hmin hmax hch

theorem comap_centerIdeal_eq_top (hGeom : MonomialGeomInputs.{u}) (T : MarkedTriple.{u})
    (Y : Scheme.{u}) (k' : Type u) [Field k'] (q : Y ⟶ Spec (CommRingCat.of k'))
    (g : Y ⟶ T.scheme) (hT : IsLocallyMonomialTriple T)
    (hT' : IsLocallyMonomialTriple (T.pullbackGen Y k' q g))
    (hP : TransportPackage T Y k' q g)
    (h0 : minLevel T.ideal T.mult T.boundary ≠ 0)
    (hkey : minLevel (T.pullbackGen Y k' q g).ideal (T.pullbackGen Y k' q g).mult
          (T.pullbackGen Y k' q g).boundary = 0 ∨
        (key T.ideal T.mult T.boundary).Lt
          (key (T.pullbackGen Y k' q g).ideal (T.pullbackGen Y k' q g).mult
            (T.pullbackGen Y k' q g).boundary)) :
    (centerIdeal T.ideal T.mult T.boundary).comap g = ⊤ := by
  refine comap_eq_top_of_notMem_support g (centerIdeal T.ideal T.mult T.boundary) ?_
  intro y hy
  have hmem : g y ∈ centerSet T.ideal T.mult T.boundary := by
    rw [← support_centerIdeal hGeom hT h0]
    exact hy
  rw [centerSet_eq_sUnion_optimalComponents, Set.mem_sUnion] at hmem
  obtain ⟨C, hCopt, hgyC⟩ := hmem
  obtain ⟨hcandC, hordC⟩ :=
    (mem_optimalComponents_iff T.ideal T.mult T.boundary C).1 hCopt
  obtain ⟨-, hmemC, hmultC⟩ := hcandC
  obtain ⟨C', hC'mem, -, hgen⟩ :=
    hP.componentsUp (chosenIndices T.ideal T.mult T.boundary) C hmemC y hgyC
  have hordEq : orderAlong (T.pullbackGen Y k' q g).ideal C' = orderAlong T.ideal C :=
    orderAlong_pullbackGen_eq_orderAlong T Y k' q g hP
      (chosenIndices T.ideal T.mult T.boundary) C' C hC'mem hmemC hgen
  have hinj : Function.Injective (genIndex T Y k' q g) :=
    (genIndex_strictMono T Y k' q g).injective
  have hcard' : (Finset.image (genIndex T Y k' q g)
      (chosenIndices T.ideal T.mult T.boundary)).card
      = minLevel T.ideal T.mult T.boundary := by
    rw [Finset.card_image_of_injective _ hinj]
    exact card_chosenIndices hGeom hT h0
  have hmultC' : ((T.pullbackGen Y k' q g).mult : ℕ∞)
      ≤ orderAlong (T.pullbackGen Y k' q g).ideal C' := by
    rw [hordEq]
    exact hmultC
  have hcand' : IsCandidate (T.pullbackGen Y k' q g).ideal (T.pullbackGen Y k' q g).mult
      (T.pullbackGen Y k' q g).boundary (minLevel T.ideal T.mult T.boundary)
      (Finset.image (genIndex T Y k' q g) (chosenIndices T.ideal T.mult T.boundary)) C' :=
    ⟨hcard', hC'mem, hmultC'⟩
  have hone : 1 ≤ minLevel T.ideal T.mult T.boundary := Nat.pos_of_ne_zero h0
  have hspec := minLevel_spec (T.pullbackGen Y k' q g).ideal (T.pullbackGen Y k' q g).mult
      (T.pullbackGen Y k' q g).boundary
      ⟨minLevel T.ideal T.mult T.boundary, hone,
        Finset.image (genIndex T Y k' q g) (chosenIndices T.ideal T.mult T.boundary), C',
        hcand'⟩
  have hle : minLevel (T.pullbackGen Y k' q g).ideal (T.pullbackGen Y k' q g).mult
      (T.pullbackGen Y k' q g).boundary ≤ minLevel T.ideal T.mult T.boundary :=
    hspec.2.2 _ hone _ _ hcand'
  have hgeone := hspec.1
  rcases hkey with hzero | hlt
  · omega
  rw [key_lt_iff_lex] at hlt
  have h0' : minLevel (T.pullbackGen Y k' q g).ideal (T.pullbackGen Y k' q g).mult
      (T.pullbackGen Y k' q g).boundary ≠ 0 := by omega
  rcases hlt with hml | ⟨hmeq, hrest⟩
  · omega
  have hcand'' : IsCandidate (T.pullbackGen Y k' q g).ideal (T.pullbackGen Y k' q g).mult
      (T.pullbackGen Y k' q g).boundary
      (minLevel (T.pullbackGen Y k' q g).ideal (T.pullbackGen Y k' q g).mult
        (T.pullbackGen Y k' q g).boundary)
      (Finset.image (genIndex T Y k' q g) (chosenIndices T.ideal T.mult T.boundary)) C' := by
    rw [← hmeq]
    exact hcand'
  have hordC' : orderAlong (T.pullbackGen Y k' q g).ideal C'
      = maxOrder T.ideal T.mult T.boundary := by
    rw [hordEq]
    exact hordC
  rcases hrest with hmax | ⟨hmaxeq, hlex⟩
  · have hb := (maxOrder_spec hGeom hT' h0').2.1 _ _ hcand''
    rw [hordC'] at hb
    exact absurd hmax (not_lt.mpr hb)
  have hbest : IsBest (T.pullbackGen Y k' q g).ideal (T.pullbackGen Y k' q g).mult
      (T.pullbackGen Y k' q g).boundary
      (Finset.image (genIndex T Y k' q g) (chosenIndices T.ideal T.mult T.boundary)) :=
    ⟨C', hcand'', hordC'.trans hmaxeq⟩
  have hnot := (chosenIndices_optimal hGeom hT' h0').2 _ hbest
  rw [sortedPositions_image_genIndex T Y k' q g (chosenIndices T.ideal T.mult T.boundary)] at hnot
  exact hnot hlex

theorem key_lt_or_minLevel_eq_zero_of_comap_eq_top (hGeom : MonomialGeomInputs.{u})
    (T : MarkedTriple.{u}) (Y : Scheme.{u}) (k' : Type u) [Field k']
    (q : Y ⟶ Spec (CommRingCat.of k')) (g : Y ⟶ T.scheme) (hT : IsLocallyMonomialTriple T)
    (hT' : IsLocallyMonomialTriple (T.pullbackGen Y k' q g))
    (hP : TransportPackage T Y k' q g)
    (htop : (centerIdeal T.ideal T.mult T.boundary).comap g = ⊤) :
    (key T.ideal T.mult T.boundary).Lt
        (key (T.pullbackGen Y k' q g).ideal (T.pullbackGen Y k' q g).mult
          (T.pullbackGen Y k' q g).boundary) ∨
      minLevel (T.pullbackGen Y k' q g).ideal (T.pullbackGen Y k' q g).mult
        (T.pullbackGen Y k' q g).boundary = 0 := by
  by_cases h0' : minLevel (T.pullbackGen Y k' q g).ideal (T.pullbackGen Y k' q g).mult
      (T.pullbackGen Y k' q g).boundary = 0
  · exact Or.inr h0'
  refine Or.inl ?_
  rcases minLevel_eq_zero_or_key_le hGeom T Y k' q g hT hT' hP with h | hle
  · exact absurd h h0'
  rcases (key_le_iff T.ideal T.mult T.boundary (T.pullbackGen Y k' q g).ideal
      (T.pullbackGen Y k' q g).mult (T.pullbackGen Y k' q g).boundary).mp hle with
    hlt | ⟨hmin, hmax, hsp⟩
  · exact hlt
  exfalso
  have hch := chosenIndices_pullbackGen_eq_image T Y k' q g hsp
  have hc := centerIdeal_pullbackGen_eq_comap hGeom T Y k' q g hT hT' hP hmin.symm hmax.symm hch
  rw [htop] at hc
  exact centerIdeal_ne_top hGeom hT' h0' hc

theorem keyUnderSmoothLocal_of_transportPackages (hGeom : MonomialGeomInputs.{u})
    (H : ∀ (T : MarkedTriple.{u}), IsLocallyMonomialTriple T →
      ∀ (Y : Scheme.{u}) (q : Y ⟶ Spec (CommRingCat.of T.base)) (h : Y ⟶ T.scheme)
        [AlgebraicGeometry.Smooth h], h ≫ T.structMap = q →
        IsLocallyMonomialTriple (T.pullbackAlong Y q h) →
        TransportPackage T Y T.base q h) :
    KeyUnderSmoothLocal.{u} := by
  intro T hT Y q h hsm hq hT'
  have : AlgebraicGeometry.Smooth h := hsm
  have hT2 : IsLocallyMonomialTriple (T.pullbackGen Y T.base q h) := by
    rw [MarkedTriple.pullbackGen_eq_pullbackAlong T Y q h]
    exact hT'
  have hP : TransportPackage T Y T.base q h := H T hT Y q h hq hT'
  refine ⟨minLevel_eq_zero_or_key_le hGeom T Y T.base q h hT hT2 hP, ?_, ?_⟩
  · rintro ⟨hrank, hvalue, hsorted⟩
    have hmin : minLevel (T.pullbackGen Y T.base q h).ideal (T.pullbackGen Y T.base q h).mult
        (T.pullbackGen Y T.base q h).boundary = minLevel T.ideal T.mult T.boundary := hrank.symm
    have hmax : maxOrder (T.pullbackGen Y T.base q h).ideal (T.pullbackGen Y T.base q h).mult
        (T.pullbackGen Y T.base q h).boundary = maxOrder T.ideal T.mult T.boundary := hvalue.symm
    have hch : chosenIndices (T.pullbackGen Y T.base q h).ideal
        (T.pullbackGen Y T.base q h).mult (T.pullbackGen Y T.base q h).boundary =
        Finset.image (genIndex T Y T.base q h) (chosenIndices T.ideal T.mult T.boundary) :=
      chosenIndices_pullbackGen_eq_image T Y T.base q h hsorted
    exact centerIdeal_pullbackGen_eq_comap hGeom T Y T.base q h hT hT2 hP hmin hmax hch
  · intro htop
    exact key_lt_or_minLevel_eq_zero_of_comap_eq_top hGeom T Y T.base q h hT hT2 hP htop

end MonomialStep

end Hironaka

end
