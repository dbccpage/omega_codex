import Mathlib
import Gln.AlgebraicGeometry.Resolution.Blowup.Transforms
import Gln.AlgebraicGeometry.Resolution.Statement

universe u

open CategoryTheory AlgebraicGeometry

noncomputable section

namespace Hironaka

def imageIdeal {S X : Scheme.{u}} (σ : S ⟶ X) (I : S.IdealSheafData) : X.IdealSheafData :=
  (I.subschemeι ≫ σ).ker

theorem map_eq_imageIdeal {S X : Scheme.{u}} (f : S ⟶ X) (I : S.IdealSheafData) :
    I.map f = imageIdeal f I := rfl

theorem imageIdeal_comp {W A B : Scheme.{u}} (g : W ⟶ A) (w : A ⟶ B) (I : W.IdealSheafData) :
    imageIdeal (g ≫ w) I = imageIdeal w (imageIdeal g I) := by
  simp only [← map_eq_imageIdeal, Scheme.IdealSheafData.map_comp]

theorem imageIdeal_eq {S X : Scheme.{u}} (σ : S ⟶ X) (I : S.IdealSheafData) :
    imageIdeal σ I = (I.subschemeι ≫ σ).ker := rfl

def BlowupSeq.Equiv {X : Scheme.{u}} (B B' : BlowupSeq X) : Prop :=
  B.length = B'.length ∧
    ∃ e : ∀ i : ℕ, i ≤ B.length → (B.obj i ≅ B'.obj i),
      ((e 0 (Nat.zero_le _)).hom ≫ B'.isoZero.hom = B.isoZero.hom) ∧
      (∀ i : ℕ, ∀ hi : i < B.length,
        (e (i + 1) hi).hom ≫ B'.blowupMap i = B.blowupMap i ≫ (e i hi.le).hom) ∧
      (∀ i : ℕ, ∀ hi : i < B.length,
        (B'.center i).comap (e i hi.le).hom = B.center i)

theorem BlowupSeq.equiv_refl {X : Scheme.{u}} (B : BlowupSeq X) : B.Equiv B := by
  refine ⟨rfl, fun i _ => Iso.refl _, ?_, ?_, ?_⟩ <;> simp

def IsRestrictionSeq {S X : Scheme.{u}} (j : S ⟶ X) [IsClosedImmersion j]
    (B : BlowupSeq X) (BS : BlowupSeq S) : Prop :=
  BS.length = B.length ∧
    ∃ σ : ∀ i : ℕ, i ≤ BS.length → (BS.obj i ⟶ B.obj i),
      (∀ i : ℕ, ∀ hi : i ≤ BS.length, IsClosedImmersion (σ i hi)) ∧
      (σ 0 (Nat.zero_le _) ≫ B.isoZero.hom = BS.isoZero.hom ≫ j) ∧
      (∀ i : ℕ, ∀ hi : i < BS.length,
        σ (i + 1) hi ≫ B.blowupMap i = BS.blowupMap i ≫ σ i hi.le) ∧
      (∀ i : ℕ, ∀ hi : i < BS.length,
        BS.center i = (B.center i).comap (σ i hi.le)) ∧
      (∀ i : ℕ, ∀ hi : i < BS.length,
        (σ (i + 1) hi).ker =
          strictTransform (B.blowupMap i) (B.center i) (σ i hi.le).ker)

def IsPushforwardSeq {S X : Scheme.{u}} (j : S ⟶ X) [IsClosedImmersion j]
    (BS : BlowupSeq S) (B : BlowupSeq X) : Prop :=
  BS.length = B.length ∧
    ∃ σ : ∀ i : ℕ, i ≤ BS.length → (BS.obj i ⟶ B.obj i),
      (∀ i : ℕ, ∀ hi : i ≤ BS.length, IsClosedImmersion (σ i hi)) ∧
      (σ 0 (Nat.zero_le _) ≫ B.isoZero.hom = BS.isoZero.hom ≫ j) ∧
      (∀ i : ℕ, ∀ hi : i < BS.length,
        σ (i + 1) hi ≫ B.blowupMap i = BS.blowupMap i ≫ σ i hi.le) ∧
      (∀ i : ℕ, ∀ hi : i < BS.length,
        B.center i = imageIdeal (σ i hi.le) (BS.center i)) ∧
      (∀ i : ℕ, ∀ hi : i < BS.length,
        (σ (i + 1) hi).ker =
          strictTransform (B.blowupMap i) (B.center i) (σ i hi.le).ker)

theorem IsPushforwardSeq.length_eq {S X : Scheme.{u}} {j : S ⟶ X} [IsClosedImmersion j]
    {BS : BlowupSeq S} {B : BlowupSeq X} (h : IsPushforwardSeq j BS B) :
    BS.length = B.length := h.1

def IsStrictPullbackSeq {X' X : Scheme.{u}} (φ : X' ⟶ X)
    (B' : BlowupSeq X') (B : BlowupSeq X) : Prop :=
  B'.length = B.length ∧
    ∃ σ : ∀ i : ℕ, i ≤ B'.length → (B'.obj i ⟶ B.obj i),
      (σ 0 (Nat.zero_le _) ≫ B.isoZero.hom = B'.isoZero.hom ≫ φ) ∧
      (∀ i : ℕ, ∀ hi : i < B'.length,
        IsPullback (σ (i + 1) hi) (B'.blowupMap i) (B.blowupMap i) (σ i hi.le)) ∧
      (∀ i : ℕ, ∀ hi : i < B'.length,
        B'.center i = (B.center i).comap (σ i hi.le))

private def zeroLengthSeqHom {X' X : Scheme.{u}} (g : X' ⟶ X) (t : BlowupSeq X') (s : BlowupSeq X)
    (i : ℕ) (hi0 : i = 0) : t.obj i ⟶ s.obj i :=
  eqToHom (congrArg t.obj hi0) ≫ t.isoZero.hom ≫ g ≫ s.isoZero.inv ≫
    eqToHom (congrArg s.obj hi0).symm

theorem IsStrictPullbackSeq.of_length_zero {X' X : Scheme.{u}} (g : X' ⟶ X) (t : BlowupSeq X')
    (s : BlowupSeq X) (ht : t.length = 0) (hs : s.length = 0) :
    IsStrictPullbackSeq g t s := by
  refine ⟨ht.trans hs.symm,
    fun i hi => zeroLengthSeqHom g t s i (Nat.eq_zero_of_le_zero (le_of_le_of_eq hi ht)),
    ?_, ?_, ?_⟩
  · simp [zeroLengthSeqHom]
  · intro i hi
    exact absurd (lt_of_lt_of_eq hi ht) (Nat.not_lt_zero i)
  · intro i hi
    exact absurd (lt_of_lt_of_eq hi ht) (Nat.not_lt_zero i)

theorem IsStrictPullbackSeq.length_eq {X' X : Scheme.{u}} {φ : X' ⟶ X}
    {B' : BlowupSeq X'} {B : BlowupSeq X} (h : IsStrictPullbackSeq φ B' B) :
    B'.length = B.length := h.1

end Hironaka
