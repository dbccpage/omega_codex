import Mathlib
import Gln.AlgebraicGeometry.Resolution.Blowup.BlowupGlobal
import Gln.AlgebraicGeometry.Resolution.Blowup.Transforms
import Gln.AlgebraicGeometry.Resolution.Coordinates.SNC
import Gln.AlgebraicGeometry.Resolution.Derivations.IdealSheafOrder
import Gln.AlgebraicGeometry.Resolution.Principalization.Seq.BlowupData
import Gln.AlgebraicGeometry.Resolution.Principalization.Seq.MarkedSeq
import Gln.AlgebraicGeometry.Resolution.Statement

universe u

open CategoryTheory AlgebraicGeometry

noncomputable section

namespace Hironaka

open Classical in
noncomputable def twist {Y : Scheme.{u}} (A F : Y.IdealSheafData) (m : ℕ) : Y.IdealSheafData :=
  if h : ∃ B : Y.IdealSheafData, F ^ m * B = A then h.choose else ⊤

theorem pow_mul_twist {Y : Scheme.{u}} (A F : Y.IdealSheafData) (m : ℕ)
    (h : ∃ B : Y.IdealSheafData, F ^ m * B = A) : F ^ m * twist A F m = A := by
  have hx : twist A F m = h.choose := dif_pos h
  rw [hx]
  exact h.choose_spec

private theorem map_comap_id {X : Scheme.{u}} (E : List X.IdealSheafData) :
    E.map (fun D => D.comap (𝟙 X)) = E := by
  induction E with
  | nil => rfl
  | cons a t ih => simp [Scheme.IdealSheafData.comap_id]

@[simp]
theorem exceptionalIdeal_id {X : Scheme.{u}} (Z : X.IdealSheafData) :
    exceptionalIdeal (𝟙 X) Z = Z := by
  rw [exceptionalIdeal_eq, Scheme.IdealSheafData.comap_id]

private def oneObj {X : Scheme.{u}} (Z : X.IdealSheafData) : ℕ → Scheme.{u}
  | 0 => X
  | (_ + 1) => blowup Z

private def oneMap {X : Scheme.{u}} (Z : X.IdealSheafData) :
    ∀ i : ℕ, oneObj Z (i + 1) ⟶ oneObj Z i
  | 0 => blowup.proj Z
  | (_ + 1) => 𝟙 (blowup Z)

private def oneCenter {X : Scheme.{u}} (Z : X.IdealSheafData) :
    ∀ i : ℕ, (oneObj Z i).IdealSheafData
  | 0 => Z
  | (_ + 1) => ⊤

private def oneProj {X : Scheme.{u}} (Z : X.IdealSheafData) : ∀ i : ℕ, oneObj Z i ⟶ X
  | 0 => 𝟙 X
  | (_ + 1) => blowup.proj Z

private def oneIdeal {X : Scheme.{u}} (I Z : X.IdealSheafData) (m : ℕ) :
    ∀ i : ℕ, (oneObj Z i).IdealSheafData
  | 0 => I.comap (𝟙 X)
  | (_ + 1) => twist (I.comap (blowup.proj Z)) (Z.comap (blowup.proj Z)) m

private def oneBoundary {X : Scheme.{u}} (Z : X.IdealSheafData) (E : List X.IdealSheafData) :
    ∀ i : ℕ, List (oneObj Z i).IdealSheafData
  | 0 => E.map (fun D => D.comap (𝟙 X))
  | (_ + 1) =>
      E.map (strictTransform (blowup.proj Z) Z) ++ [exceptionalIdeal (blowup.proj Z) Z]

private theorem oneMap_isBlowup {X : Scheme.{u}} (Z : X.IdealSheafData) (i : ℕ) (hi : i < 1) :
    IsBlowup (oneMap Z i) (oneCenter Z i) := by
  obtain rfl : i = 0 := Nat.lt_one_iff.mp hi
  show IsBlowup (blowup.proj Z) Z
  exact blowup.isBlowup_proj Z

private def oneBlowupData {X : Scheme.{u}} (Z : X.IdealSheafData) : BlowupData X where
  length := 1
  obj := oneObj Z
  map := oneMap Z
  isoZero := Iso.refl X
  center := oneCenter Z
  isBlowup := fun i hi => oneMap_isBlowup Z i hi

private theorem oneProj_succ {X : Scheme.{u}} (Z : X.IdealSheafData) (i : ℕ) :
    oneProj Z (i + 1) = oneMap Z i ≫ oneProj Z i := by
  cases i with
  | zero =>
      show blowup.proj Z = blowup.proj Z ≫ 𝟙 X
      exact (Category.comp_id _).symm
  | succ j =>
      show blowup.proj Z = 𝟙 (blowup Z) ≫ blowup.proj Z
      exact (Category.id_comp _).symm

private theorem oneCenter_order {X : Scheme.{u}} (I Z : X.IdealSheafData) (m : ℕ)
    (hord : (Z.support : Set ↥X) ⊆ coSupport I m) :
    ∀ i : ℕ, i < 1 →
      ((oneCenter Z i).support : Set ↥(oneObj Z i)) ⊆ coSupport (oneIdeal I Z m i) m := by
  intro i hi
  obtain rfl : i = 0 := Nat.lt_one_iff.mp hi
  show (Z.support : Set ↥X) ⊆ coSupport (I.comap (𝟙 X)) m
  rw [Scheme.IdealSheafData.comap_id]
  exact hord

private theorem oneCenter_smooth {k : Type u} [Field k] {X : Scheme.{u}}
    {p : X ⟶ Spec (CommRingCat.of k)} (Z : X.IdealSheafData)
    (hsm : AlgebraicGeometry.Smooth (Z.subschemeι ≫ p)) :
    ∀ i : ℕ, i < 1 →
      AlgebraicGeometry.Smooth ((oneCenter Z i).subschemeι ≫ oneProj Z i ≫ p) := by
  intro i hi
  obtain rfl : i = 0 := Nat.lt_one_iff.mp hi
  show AlgebraicGeometry.Smooth (Z.subschemeι ≫ 𝟙 X ≫ p)
  rw [Category.id_comp]
  exact hsm

private theorem seq_lemma12 {k : Type u} [Field k] {X : Scheme.{u}}
    {p : X ⟶ Spec (CommRingCat.of k)} (Z : X.IdealSheafData) (E : List X.IdealSheafData)
    (hsnc : CoordinatesDef1 p Z E) :
    ∀ i : ℕ, i < 1 →
      CoordinatesDef1 (oneProj Z i ≫ p) (oneCenter Z i) (oneBoundary Z E i) := by
  intro i hi
  obtain rfl : i = 0 := Nat.lt_one_iff.mp hi
  show CoordinatesDef1 (𝟙 X ≫ p) Z (E.map (fun D => D.comap (𝟙 X)))
  rw [map_comap_id E, Category.id_comp]
  exact hsnc

private theorem oneIdeal_succ {X : Scheme.{u}} (I Z : X.IdealSheafData) (m : ℕ)
    (hdiv : ∃ B : (blowup Z).IdealSheafData,
      (Z.comap (blowup.proj Z)) ^ m * B = I.comap (blowup.proj Z)) :
    ∀ i : ℕ, i < 1 →
      exceptionalIdeal (oneMap Z i) (oneCenter Z i) ^ m * oneIdeal I Z m (i + 1) =
        (oneIdeal I Z m i).comap (oneMap Z i) := by
  intro i hi
  obtain rfl : i = 0 := Nat.lt_one_iff.mp hi
  show exceptionalIdeal (blowup.proj Z) Z ^ m *
      twist (I.comap (blowup.proj Z)) (Z.comap (blowup.proj Z)) m =
    (I.comap (𝟙 X)).comap (blowup.proj Z)
  rw [exceptionalIdeal_eq, Scheme.IdealSheafData.comap_id]
  exact pow_mul_twist _ _ _ hdiv

private theorem oneBoundary_succ {X : Scheme.{u}} (Z : X.IdealSheafData)
    (E : List X.IdealSheafData) :
    ∀ i : ℕ, i < 1 →
      oneBoundary Z E (i + 1) =
        (oneBoundary Z E i).map (strictTransform (oneMap Z i) (oneCenter Z i)) ++
          [exceptionalIdeal (oneMap Z i) (oneCenter Z i)] := by
  intro i hi
  obtain rfl : i = 0 := Nat.lt_one_iff.mp hi
  show E.map (strictTransform (blowup.proj Z) Z) ++ [exceptionalIdeal (blowup.proj Z) Z] =
      (E.map (fun D => D.comap (𝟙 X))).map (strictTransform (blowup.proj Z) Z) ++
        [exceptionalIdeal (blowup.proj Z) Z]
  rw [map_comap_id E]

namespace MarkedBlowupData

def oneStep {k : Type u} [Field k] {X : Scheme.{u}}
    (p : X ⟶ Spec (CommRingCat.of k)) (I : X.IdealSheafData) (m : ℕ)
    (E : List X.IdealSheafData) (Z : X.IdealSheafData)
    (hsm : AlgebraicGeometry.Smooth (Z.subschemeι ≫ p))
    (hsnc : CoordinatesDef1 p Z E)
    (hord : (Z.support : Set ↥X) ⊆ coSupport I m)
    (hdiv : ∃ B : (blowup Z).IdealSheafData,
      (Z.comap (blowup.proj Z)) ^ m * B = I.comap (blowup.proj Z)) :
    MarkedBlowupData p I m E where
  toBlowupData := oneBlowupData Z
  proj := oneProj Z
  proj_zero := rfl
  proj_succ := fun i => oneProj_succ Z i
  ideal := oneIdeal I Z m
  boundary := oneBoundary Z E
  ideal_zero := rfl
  boundary_zero := rfl
  center_order := oneCenter_order I Z m hord
  center_smooth := oneCenter_smooth Z hsm
  markedOrderReductionField1 := seq_lemma12 Z E hsnc
  ideal_succ := oneIdeal_succ I Z m hdiv
  boundary_succ := oneBoundary_succ Z E

variable {k : Type u} [Field k] {X : Scheme.{u}} {p : X ⟶ Spec (CommRingCat.of k)}
  {I : X.IdealSheafData} {m : ℕ} {E : List X.IdealSheafData} {Z : X.IdealSheafData}
  (hsm : AlgebraicGeometry.Smooth (Z.subschemeι ≫ p)) (hsnc : CoordinatesDef1 p Z E)
  (hord : (Z.support : Set ↥X) ⊆ coSupport I m)
  (hdiv : ∃ B : (blowup Z).IdealSheafData,
    (Z.comap (blowup.proj Z)) ^ m * B = I.comap (blowup.proj Z))

@[simp]
theorem oneStep_length :
    (oneStep p I m E Z hsm hsnc hord hdiv).toBlowupData.length = 1 := rfl

@[simp]
theorem oneStep_obj_succ (i : ℕ) :
    (oneStep p I m E Z hsm hsnc hord hdiv).toBlowupData.obj (i + 1) = blowup Z := rfl

theorem oneStep_obj_zero :
    (oneStep p I m E Z hsm hsnc hord hdiv).toBlowupData.obj 0 = X := rfl

theorem oneStep_map_zero :
    (oneStep p I m E Z hsm hsnc hord hdiv).toBlowupData.map 0 = blowup.proj Z := rfl

theorem oneStep_proj_one :
    (oneStep p I m E Z hsm hsnc hord hdiv).proj 1 = blowup.proj Z := rfl

theorem oneStep_center_zero :
    (oneStep p I m E Z hsm hsnc hord hdiv).toBlowupData.center 0 = Z := rfl

theorem oneStep_ideal_one :
    (oneStep p I m E Z hsm hsnc hord hdiv).ideal 1 =
      twist (I.comap (blowup.proj Z)) (Z.comap (blowup.proj Z)) m := rfl

theorem oneStep_boundary_one :
    (oneStep p I m E Z hsm hsnc hord hdiv).boundary 1 =
      E.map (strictTransform (blowup.proj Z) Z) ++ [exceptionalIdeal (blowup.proj Z) Z] := rfl

end MarkedBlowupData

end Hironaka
