import Mathlib
import Gln.AlgebraicGeometry.Resolution.Blowup.SeqRel
import Gln.AlgebraicGeometry.Resolution.Blowup.Sequence
import Gln.AlgebraicGeometry.Resolution.ForMathlib.IdealSheafData
import Gln.AlgebraicGeometry.Resolution.Principalization.AlgorithmSpec
import Gln.AlgebraicGeometry.Resolution.Principalization.DimRecursion
import Gln.AlgebraicGeometry.Resolution.Principalization.DivisorReduction.DivisorRedStep
import Gln.AlgebraicGeometry.Resolution.Principalization.MarkedOrderReduction.PullbackCompare
import Gln.AlgebraicGeometry.Resolution.Principalization.Seq.BlowupData
import Gln.AlgebraicGeometry.Resolution.Principalization.Seq.MarkedSeq
import Gln.AlgebraicGeometry.Resolution.Statement

universe u

open CategoryTheory AlgebraicGeometry

noncomputable section

namespace Hironaka

namespace PullbackComparison

variable {X X' : Scheme.{u}}

def prependIdx (f : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | (n + 1) => f n + 1

@[simp] theorem prependIdx_zero (f : ℕ → ℕ) : prependIdx f 0 = 0 := rfl

@[simp] theorem prependIdx_succ (f : ℕ → ℕ) (n : ℕ) : prependIdx f (n + 1) = f n + 1 := rfl

def shiftIdx (f : ℕ → ℕ) : ℕ → ℕ := fun j => f j + 1

@[simp] theorem shiftIdx_apply (f : ℕ → ℕ) (j : ℕ) : shiftIdx f j = f j + 1 := rfl

private theorem prepend_toSeq_obj_zero (Z : X.IdealSheafData) (hZ : IsBlowup (𝟙 X) Z)
    (d : BlowupData X) : (BlowupData.prepend Z hZ d).toSeq.obj 0 = X :=
  (BlowupData.toSeq_obj (BlowupData.prepend Z hZ d) 0).trans
    (BlowupData.prepend_obj_zero Z hZ d)

private theorem prepend_toSeq_obj_succ (Z : X.IdealSheafData) (hZ : IsBlowup (𝟙 X) Z)
    (d : BlowupData X) (n : ℕ) :
    (BlowupData.prepend Z hZ d).toSeq.obj (n + 1) = d.toSeq.obj n :=
  (BlowupData.toSeq_obj (BlowupData.prepend Z hZ d) (n + 1)).trans
    ((BlowupData.prepend_obj_succ Z hZ d n).trans (BlowupData.toSeq_obj d n).symm)

private theorem prepend_toSeq_length (Z : X.IdealSheafData) (hZ : IsBlowup (𝟙 X) Z)
    (d : BlowupData X) :
    (BlowupData.prepend Z hZ d).toSeq.length = d.toSeq.length + 1 := by
  rw [BlowupData.toSeq_length, BlowupData.prepend_length, BlowupData.toSeq_length]

private theorem prepend_le_of_succ_le (Z : X.IdealSheafData) (hZ : IsBlowup (𝟙 X) Z)
    (d : BlowupData X) (n : ℕ)
    (h : n + 1 ≤ (BlowupData.prepend Z hZ d).toSeq.length) : n ≤ d.toSeq.length := by
  rw [prepend_toSeq_length] at h
  omega

private def prependMapAux {φ : X' ⟶ X} {d' : BlowupData X'} {d : BlowupData X}
    (c : PullbackComparison φ d'.toSeq d.toSeq) (Z : X.IdealSheafData)
    (hZ : IsBlowup (𝟙 X) Z) (hZ' : IsBlowup (𝟙 X') (Z.comap φ)) :
    ∀ j : ℕ, j ≤ (BlowupData.prepend (Z.comap φ) hZ' d').toSeq.length →
      ((BlowupData.prepend (Z.comap φ) hZ' d').toSeq.obj j ⟶
        (BlowupData.prepend Z hZ d).toSeq.obj (prependIdx c.idx j))
  | 0, _ =>
      eqToHom (prepend_toSeq_obj_zero (Z.comap φ) hZ' d') ≫ φ ≫
        eqToHom (prepend_toSeq_obj_zero Z hZ d).symm
  | (n + 1), h =>
      eqToHom (prepend_toSeq_obj_succ (Z.comap φ) hZ' d' n) ≫
        c.map n (prepend_le_of_succ_le (Z.comap φ) hZ' d' n h) ≫
        eqToHom (prepend_toSeq_obj_succ Z hZ d (c.idx n)).symm

private theorem prepend_idx_length {φ : X' ⟶ X} {d' : BlowupData X'} {d : BlowupData X}
    (c : PullbackComparison φ d'.toSeq d.toSeq) (Z : X.IdealSheafData)
    (hZ : IsBlowup (𝟙 X) Z) (hZ' : IsBlowup (𝟙 X') (Z.comap φ)) :
    prependIdx c.idx (BlowupData.prepend (Z.comap φ) hZ' d').toSeq.length =
      (BlowupData.prepend Z hZ d).toSeq.length := by
  rw [prepend_toSeq_length, prepend_toSeq_length, prependIdx_succ, c.idx_length]

private theorem prepend_idx_lt {φ : X' ⟶ X} {d' : BlowupData X'} {d : BlowupData X}
    (c : PullbackComparison φ d'.toSeq d.toSeq) (Z : X.IdealSheafData)
    (hZ : IsBlowup (𝟙 X) Z) (hZ' : IsBlowup (𝟙 X') (Z.comap φ)) (j : ℕ)
    (hj : j < (BlowupData.prepend (Z.comap φ) hZ' d').toSeq.length) :
    prependIdx c.idx j < (BlowupData.prepend Z hZ d).toSeq.length := by
  have hlen' := prepend_toSeq_length (Z.comap φ) hZ' d'
  have hlen := prepend_toSeq_length Z hZ d
  rw [hlen'] at hj
  rw [hlen]
  cases j with
  | zero =>
      simp only [prependIdx_zero]
      omega
  | succ n =>
      have hn : n < d'.toSeq.length := by omega
      have hc := c.idx_lt n hn
      simp only [prependIdx_succ]
      omega

private theorem prepend_idx_strictMono {φ : X' ⟶ X} {d' : BlowupData X'} {d : BlowupData X}
    (c : PullbackComparison φ d'.toSeq d.toSeq) (Z : X.IdealSheafData)
    (_hZ : IsBlowup (𝟙 X) Z) (hZ' : IsBlowup (𝟙 X') (Z.comap φ)) (j : ℕ)
    (hj : j < (BlowupData.prepend (Z.comap φ) hZ' d').toSeq.length) :
    prependIdx c.idx j < prependIdx c.idx (j + 1) := by
  cases j with
  | zero =>
      simp only [prependIdx_zero, prependIdx_succ]
      omega
  | succ n =>
      have hn : n < d'.toSeq.length := by
        rw [prepend_toSeq_length] at hj
        omega
      have hstep : c.idx n < c.idx (n + 1) := c.idx_strictMono n hn
      simp only [prependIdx_succ]
      omega

private theorem prepend_proj_succ {Y : Scheme.{u}} (Z : Y.IdealSheafData)
    (hZ : IsBlowup (𝟙 Y) Z) (d : BlowupData Y) (n : ℕ) :
    (BlowupData.prepend Z hZ d).proj (n + 1) = d.proj n := by
  induction n with
  | zero =>
      rw [BlowupData.proj_succ (BlowupData.prepend Z hZ d) 0,
        BlowupData.prepend_map_zero Z hZ d,
        BlowupData.proj_zero (BlowupData.prepend Z hZ d)]
      exact (Category.comp_id _).trans (BlowupData.proj_zero d).symm
  | succ m ih =>
      rw [BlowupData.proj_succ (BlowupData.prepend Z hZ d) (m + 1),
        BlowupData.prepend_map_succ Z hZ d m, ih]
      exact (BlowupData.proj_succ d m).symm

private theorem prepend_structMap_zero {Y : Scheme.{u}} (Z : Y.IdealSheafData)
    (hZ : IsBlowup (𝟙 Y) Z) (d : BlowupData Y) :
    (BlowupData.prepend Z hZ d).toSeq.structMap 0 = 𝟙 Y :=
  (BlowupData.toSeq_structMap (BlowupData.prepend Z hZ d) 0).trans
    ((BlowupData.proj_zero (BlowupData.prepend Z hZ d)).trans rfl)

private theorem prepend_structMap_succ {Y : Scheme.{u}} (Z : Y.IdealSheafData)
    (hZ : IsBlowup (𝟙 Y) Z) (d : BlowupData Y) (n : ℕ) :
    (BlowupData.prepend Z hZ d).toSeq.structMap (n + 1) = d.toSeq.structMap n :=
  (BlowupData.toSeq_structMap (BlowupData.prepend Z hZ d) (n + 1)).trans
    ((prepend_proj_succ Z hZ d n).trans (BlowupData.toSeq_structMap d n).symm)

private theorem eqToHom_comp_comp_eqToHom {A B : Scheme.{u}} (f : A ⟶ B) (h1 : A = A)
    (h2 : B = B) : eqToHom h1 ≫ f ≫ eqToHom h2 = f := by
  rw [eqToHom_refl, eqToHom_refl, Category.id_comp, Category.comp_id]

private theorem prependMapAux_zero_eq {φ : X' ⟶ X} {d' : BlowupData X'} {d : BlowupData X}
    (c : PullbackComparison φ d'.toSeq d.toSeq) (Z : X.IdealSheafData)
    (hZ : IsBlowup (𝟙 X) Z) (hZ' : IsBlowup (𝟙 X') (Z.comap φ))
    (hj : 0 ≤ (BlowupData.prepend (Z.comap φ) hZ' d').toSeq.length) :
    prependMapAux c Z hZ hZ' 0 hj = φ := by
  show 𝟙 X' ≫ φ ≫ 𝟙 X = φ
  simp

private theorem prependMapAux_succ_eq {φ : X' ⟶ X} {d' : BlowupData X'} {d : BlowupData X}
    (c : PullbackComparison φ d'.toSeq d.toSeq) (Z : X.IdealSheafData)
    (hZ : IsBlowup (𝟙 X) Z) (hZ' : IsBlowup (𝟙 X') (Z.comap φ)) (n : ℕ)
    (h : n + 1 ≤ (BlowupData.prepend (Z.comap φ) hZ' d').toSeq.length)
    (hn : n ≤ d'.toSeq.length) :
    prependMapAux c Z hZ hZ' (n + 1) h = c.map n hn := by
  show eqToHom (prepend_toSeq_obj_succ (Z.comap φ) hZ' d' n) ≫
      c.map n (prepend_le_of_succ_le (Z.comap φ) hZ' d' n h) ≫
      eqToHom (prepend_toSeq_obj_succ Z hZ d (c.idx n)).symm = c.map n hn
  exact eqToHom_comp_comp_eqToHom (c.map n hn) (prepend_toSeq_obj_succ (Z.comap φ) hZ' d' n)
    (prepend_toSeq_obj_succ Z hZ d (c.idx n)).symm

private theorem prepend_isPullback_zero {φ : X' ⟶ X} {d' : BlowupData X'} {d : BlowupData X}
    (c : PullbackComparison φ d'.toSeq d.toSeq) (Z : X.IdealSheafData)
    (hZ : IsBlowup (𝟙 X) Z) (hZ' : IsBlowup (𝟙 X') (Z.comap φ))
    (hj : 0 ≤ (BlowupData.prepend (Z.comap φ) hZ' d').toSeq.length) :
    IsPullback (prependMapAux c Z hZ hZ' 0 hj)
      ((BlowupData.prepend (Z.comap φ) hZ' d').toSeq.structMap 0)
      ((BlowupData.prepend Z hZ d).toSeq.structMap (prependIdx c.idx 0)) φ := by
  have key : IsPullback φ (𝟙 X') (𝟙 X) φ := (IsPullback.of_horiz_isIso ⟨by simp⟩).flip
  have h1 : prependMapAux c Z hZ hZ' 0 hj = φ := prependMapAux_zero_eq c Z hZ hZ' hj
  have h2 : (BlowupData.prepend (Z.comap φ) hZ' d').toSeq.structMap 0 = 𝟙 X' :=
    prepend_structMap_zero (Z.comap φ) hZ' d'
  have h3 : (BlowupData.prepend Z hZ d).toSeq.structMap (prependIdx c.idx 0) = 𝟙 X :=
    prepend_structMap_zero Z hZ d
  rw [h1, h2, h3]
  exact key

private theorem prepend_isPullback_succ {φ : X' ⟶ X} {d' : BlowupData X'} {d : BlowupData X}
    (c : PullbackComparison φ d'.toSeq d.toSeq) (Z : X.IdealSheafData)
    (hZ : IsBlowup (𝟙 X) Z) (hZ' : IsBlowup (𝟙 X') (Z.comap φ)) (n : ℕ)
    (hj : n + 1 ≤ (BlowupData.prepend (Z.comap φ) hZ' d').toSeq.length) :
    IsPullback (prependMapAux c Z hZ hZ' (n + 1) hj)
      ((BlowupData.prepend (Z.comap φ) hZ' d').toSeq.structMap (n + 1))
      ((BlowupData.prepend Z hZ d).toSeq.structMap (prependIdx c.idx (n + 1))) φ := by
  have h1 : prependMapAux c Z hZ hZ' (n + 1) hj =
      c.map n (prepend_le_of_succ_le (Z.comap φ) hZ' d' n hj) :=
    prependMapAux_succ_eq c Z hZ hZ' n hj (prepend_le_of_succ_le (Z.comap φ) hZ' d' n hj)
  have h2 : (BlowupData.prepend (Z.comap φ) hZ' d').toSeq.structMap (n + 1) =
      d'.toSeq.structMap n := prepend_structMap_succ (Z.comap φ) hZ' d' n
  have h3 : (BlowupData.prepend Z hZ d).toSeq.structMap (prependIdx c.idx (n + 1)) =
      d.toSeq.structMap (c.idx n) := prepend_structMap_succ Z hZ d (c.idx n)
  rw [h1, h2, h3]
  exact c.isPullback n (prepend_le_of_succ_le (Z.comap φ) hZ' d' n hj)

private theorem prepend_isPullback {φ : X' ⟶ X} {d' : BlowupData X'} {d : BlowupData X}
    (c : PullbackComparison φ d'.toSeq d.toSeq) (Z : X.IdealSheafData)
    (hZ : IsBlowup (𝟙 X) Z) (hZ' : IsBlowup (𝟙 X') (Z.comap φ)) (j : ℕ)
    (hj : j ≤ (BlowupData.prepend (Z.comap φ) hZ' d').toSeq.length) :
    IsPullback (prependMapAux c Z hZ hZ' j hj)
      ((BlowupData.prepend (Z.comap φ) hZ' d').toSeq.structMap j)
      ((BlowupData.prepend Z hZ d).toSeq.structMap (prependIdx c.idx j)) φ := by
  cases j with
  | zero => exact prepend_isPullback_zero c Z hZ hZ' _
  | succ n => exact prepend_isPullback_succ c Z hZ hZ' n _

private theorem comp_eq_comp_of_heq {A' B' A B Y' Y V' V : Scheme.{u}}
    (e0' : A' = Y') (e1' : B' = V') (e0 : A = Y) (e1 : B = V)
    {s' : V' ⟶ Y'} {ψ : Y' ⟶ Y} {m : V' ⟶ V} {s : V ⟶ Y}
    (hw : m ≫ s = s' ≫ ψ)
    {L1 : B' ⟶ A'} {L2 : A' ⟶ A} {R1 : B' ⟶ B} {R2 : B ⟶ A}
    (hL1 : HEq L1 s') (hL2 : HEq L2 ψ) (hR1 : HEq R1 m) (hR2 : HEq R2 s) :
    L1 ≫ L2 = R1 ≫ R2 := by
  subst e0'
  subst e1'
  subst e0
  subst e1
  have h1 : L1 = s' := eq_of_heq hL1
  have h2 : L2 = ψ := eq_of_heq hL2
  have h3 : R1 = m := eq_of_heq hR1
  have h4 : R2 = s := eq_of_heq hR2
  rw [h1, h2, h3, h4, hw]

private theorem prepend_blowupMap_succ {Y : Scheme.{u}} (Z : Y.IdealSheafData)
    (hZ : IsBlowup (𝟙 Y) Z) (d : BlowupData Y) (n : ℕ) :
    (BlowupData.prepend Z hZ d).toSeq.blowupMap (n + 1) = d.toSeq.blowupMap n := by
  rw [BlowupData.toSeq_blowupMap, BlowupData.toSeq_blowupMap, BlowupData.prepend_map_succ]

private theorem prepend_blowupMap_zero_eq_structMap {Y : Scheme.{u}} (Z : Y.IdealSheafData)
    (hZ : IsBlowup (𝟙 Y) Z) (d : BlowupData Y) :
    (BlowupData.prepend Z hZ d).toSeq.blowupMap 0 = d.toSeq.structMap 0 := by
  rw [BlowupData.toSeq_blowupMap, BlowupData.prepend_map_zero, BlowupSeq.structMap_zero,
    BlowupData.toSeq_isoZero]

private theorem prepend_down_zero {Y : Scheme.{u}} (Z : Y.IdealSheafData)
    (hZ : IsBlowup (𝟙 Y) Z) (d : BlowupData Y) (m : ℕ) (h : 0 ≤ m) :
    (BlowupData.prepend Z hZ d).toSeq.down h =
      (BlowupData.prepend Z hZ d).toSeq.structMap m := by
  rw [BlowupSeq.structMap_def, BlowupData.toSeq_isoZero, BlowupData.prepend_isoZero,
    Iso.refl_hom]
  exact (Category.comp_id _).symm

private theorem prepend_down_one {Y : Scheme.{u}} (Z : Y.IdealSheafData)
    (hZ : IsBlowup (𝟙 Y) Z) (d : BlowupData Y) (n : ℕ) (h : n + 1 ≤ n + 1 + 1)
    (h' : n ≤ n + 1) :
    (BlowupData.prepend Z hZ d).toSeq.down h = d.toSeq.down h' :=
  ((BlowupSeq.blowupMap_eq_down (BlowupData.prepend Z hZ d).toSeq (n + 1)).symm.trans
      (prepend_blowupMap_succ Z hZ d n)).trans
    (BlowupSeq.blowupMap_eq_down d.toSeq n)

private theorem prepend_down_shift {Y : Scheme.{u}} (Z : Y.IdealSheafData)
    (hZ : IsBlowup (𝟙 Y) Z) (d : BlowupData Y) {a b : ℕ} (hab : a ≤ b)
    (h : a + 1 ≤ b + 1) :
    (BlowupData.prepend Z hZ d).toSeq.down h = d.toSeq.down hab := by
  revert h
  induction b, hab using Nat.le_induction with
  | base =>
      intro h
      exact (BlowupSeq.down_self (BlowupData.prepend Z hZ d).toSeq h).trans
        (BlowupSeq.down_self d.toSeq (le_refl a)).symm
  | succ m hm ih =>
      intro h
      have e1 : (BlowupData.prepend Z hZ d).toSeq.down (Nat.add_le_add_right hm 1) =
          d.toSeq.down hm := ih (Nat.add_le_add_right hm 1)
      have e2 : (BlowupData.prepend Z hZ d).toSeq.down (Nat.le_succ (m + 1)) =
          d.toSeq.down (Nat.le_succ m) :=
        prepend_down_one Z hZ d m (Nat.le_succ (m + 1)) (Nat.le_succ m)
      have e3 : (BlowupData.prepend Z hZ d).toSeq.down h =
          (BlowupData.prepend Z hZ d).toSeq.down (Nat.le_succ (m + 1)) ≫
            (BlowupData.prepend Z hZ d).toSeq.down (Nat.add_le_add_right hm 1) :=
        (BlowupSeq.down_trans (BlowupData.prepend Z hZ d).toSeq
          (Nat.add_le_add_right hm 1) (Nat.le_succ (m + 1))).symm
      rw [e3, e1, e2]
      exact BlowupSeq.down_trans d.toSeq hm (Nat.le_succ m)

private theorem prepend_step {φ : X' ⟶ X} {d' : BlowupData X'} {d : BlowupData X}
    (c : PullbackComparison φ d'.toSeq d.toSeq) (Z : X.IdealSheafData)
    (hZ : IsBlowup (𝟙 X) Z) (hZ' : IsBlowup (𝟙 X') (Z.comap φ)) (j : ℕ)
    (hj : j < (BlowupData.prepend (Z.comap φ) hZ' d').toSeq.length) :
    (BlowupData.prepend (Z.comap φ) hZ' d').toSeq.blowupMap j ≫
        prependMapAux c Z hZ hZ' j (le_of_lt hj) =
      prependMapAux c Z hZ hZ' (j + 1) hj ≫
        (BlowupData.prepend Z hZ d).toSeq.down
          (le_of_lt (prepend_idx_strictMono c Z hZ hZ' j hj)) := by
  cases j with
  | zero =>
      have hlen : 0 ≤ d'.toSeq.length := Nat.zero_le _
      refine comp_eq_comp_of_heq (prepend_toSeq_obj_zero (Z.comap φ) hZ' d')
        (prepend_toSeq_obj_succ (Z.comap φ) hZ' d' 0)
        (prepend_toSeq_obj_zero Z hZ d)
        (prepend_toSeq_obj_succ Z hZ d (c.idx 0))
        ((c.isPullback 0 hlen).w) ?_ ?_ ?_ ?_
      · exact heq_of_eq (prepend_blowupMap_zero_eq_structMap (Z.comap φ) hZ' d')
      · exact heq_of_eq (prependMapAux_zero_eq c Z hZ hZ' (le_of_lt hj))
      · exact heq_of_eq (prependMapAux_succ_eq c Z hZ hZ' 0 hj hlen)
      · exact heq_of_eq ((prepend_down_zero Z hZ d (c.idx 0 + 1) (Nat.zero_le _)).trans
          (prepend_structMap_succ Z hZ d (c.idx 0)))
  | succ n =>
      have hn : n < d'.toSeq.length := by
        have hlen := prepend_toSeq_length (Z.comap φ) hZ' d'
        omega
      refine comp_eq_comp_of_heq (prepend_toSeq_obj_succ (Z.comap φ) hZ' d' n)
        (prepend_toSeq_obj_succ (Z.comap φ) hZ' d' (n + 1))
        (prepend_toSeq_obj_succ Z hZ d (c.idx n))
        (prepend_toSeq_obj_succ Z hZ d (c.idx (n + 1)))
        ((c.step n hn).symm) ?_ ?_ ?_ ?_
      · exact heq_of_eq (prepend_blowupMap_succ (Z.comap φ) hZ' d' n)
      · exact heq_of_eq (prependMapAux_succ_eq c Z hZ hZ' n (le_of_lt hj) (le_of_lt hn))
      · exact heq_of_eq (prependMapAux_succ_eq c Z hZ hZ' (n + 1) hj hn)
      · exact heq_of_eq (prepend_down_shift Z hZ d (le_of_lt (c.idx_strictMono n hn))
          (Nat.add_le_add_right (le_of_lt (c.idx_strictMono n hn)) 1))

private theorem comap_transport {A A' B B' : Scheme.{u}} (hA : A' = A) (hB : B = B')
    (g : A ⟶ B) (J : B.IdealSheafData) (K : A.IdealSheafData) (hK : K = J.comap g)
    (J' : A'.IdealSheafData) (Jb : B'.IdealSheafData)
    (hJb : HEq Jb J) (hJ' : HEq J' K) :
    J' = Jb.comap (eqToHom hA ≫ g ≫ eqToHom hB) := by
  subst hA
  subst hB
  have e1 : Jb = J := eq_of_heq hJb
  have e2 : J' = K := eq_of_heq hJ'
  rw [e1, e2, hK]
  simp

private theorem prepend_center_comap {φ : X' ⟶ X} {d' : BlowupData X'} {d : BlowupData X}
    (c : PullbackComparison φ d'.toSeq d.toSeq) (Z : X.IdealSheafData)
    (hZ : IsBlowup (𝟙 X) Z) (hZ' : IsBlowup (𝟙 X') (Z.comap φ)) (j : ℕ)
    (hj : j < (BlowupData.prepend (Z.comap φ) hZ' d').toSeq.length) :
    (BlowupData.prepend (Z.comap φ) hZ' d').toSeq.center j =
      ((BlowupData.prepend Z hZ d).toSeq.center (prependIdx c.idx j)).comap
        (prependMapAux c Z hZ hZ' j (le_of_lt hj)) := by
  cases j with
  | zero =>
      refine comap_transport (prepend_toSeq_obj_zero (Z.comap φ) hZ' d')
        (prepend_toSeq_obj_zero Z hZ d).symm φ Z (Z.comap φ) rfl
        ((BlowupData.prepend (Z.comap φ) hZ' d').toSeq.center 0)
        ((BlowupData.prepend Z hZ d).toSeq.center 0) ?_ ?_
      · exact heq_of_eq ((BlowupData.toSeq_center (BlowupData.prepend Z hZ d) 0).trans
          (BlowupData.prepend_center_zero Z hZ d))
      · exact heq_of_eq
          ((BlowupData.toSeq_center (BlowupData.prepend (Z.comap φ) hZ' d') 0).trans
            (BlowupData.prepend_center_zero (Z.comap φ) hZ' d'))
  | succ n =>
      have hlen : (BlowupData.prepend (Z.comap φ) hZ' d').toSeq.length
          = d'.toSeq.length + 1 := prepend_toSeq_length (Z.comap φ) hZ' d'
      have hn' : n < d'.toSeq.length := by omega
      refine comap_transport (prepend_toSeq_obj_succ (Z.comap φ) hZ' d' n)
        (prepend_toSeq_obj_succ Z hZ d (c.idx n)).symm (c.map n (le_of_lt hn'))
        (d.toSeq.center (c.idx n)) (d'.toSeq.center n) (c.center_comap n hn')
        ((BlowupData.prepend (Z.comap φ) hZ' d').toSeq.center (n + 1))
        ((BlowupData.prepend Z hZ d).toSeq.center (c.idx n + 1)) ?_ ?_
      · exact heq_of_eq
          ((BlowupData.toSeq_center (BlowupData.prepend Z hZ d) (c.idx n + 1)).trans
            ((BlowupData.prepend_center_succ Z hZ d (c.idx n)).trans
              (BlowupData.toSeq_center d (c.idx n)).symm))
      · exact heq_of_eq
          ((BlowupData.toSeq_center (BlowupData.prepend (Z.comap φ) hZ' d') (n + 1)).trans
            ((BlowupData.prepend_center_succ (Z.comap φ) hZ' d' n).trans
              (BlowupData.toSeq_center d' n).symm))

private theorem prepend_center_ne_top {φ : X' ⟶ X} {d' : BlowupData X'} {d : BlowupData X}
    (c : PullbackComparison φ d'.toSeq d.toSeq) (Z : X.IdealSheafData)
    (_hZ : IsBlowup (𝟙 X) Z) (hZ' : IsBlowup (𝟙 X') (Z.comap φ)) (hne : Z.comap φ ≠ ⊤) (j : ℕ)
    (hj : j < (BlowupData.prepend (Z.comap φ) hZ' d').toSeq.length) :
    (BlowupData.prepend (Z.comap φ) hZ' d').toSeq.center j ≠ ⊤ := by
  have hlen : (BlowupData.prepend (Z.comap φ) hZ' d').toSeq.length = d'.toSeq.length + 1 :=
    prepend_toSeq_length (Z.comap φ) hZ' d'
  cases j with
  | zero =>
      have h0 : (BlowupData.prepend (Z.comap φ) hZ' d').toSeq.center 0 = Z.comap φ :=
        (BlowupData.toSeq_center (BlowupData.prepend (Z.comap φ) hZ' d') 0).trans
          (BlowupData.prepend_center_zero (Z.comap φ) hZ' d')
      intro htop
      exact hne (h0.symm.trans htop)
  | succ n =>
      have hn : n < d'.toSeq.length := by omega
      have h1 : (BlowupData.prepend (Z.comap φ) hZ' d').toSeq.center (n + 1) =
          d'.toSeq.center n :=
        (BlowupData.toSeq_center (BlowupData.prepend (Z.comap φ) hZ' d') (n + 1)).trans
          ((BlowupData.prepend_center_succ (Z.comap φ) hZ' d' n).trans
            (BlowupData.toSeq_center d' n).symm)
      intro htop
      exact c.center_ne_top n hn (h1.symm.trans htop)

private theorem prepend_seq_center_succ {Y : Scheme.{u}} (Z : Y.IdealSheafData)
    (hZ : IsBlowup (𝟙 Y) Z) (d : BlowupData Y) (n : ℕ) :
    (BlowupData.prepend Z hZ d).toSeq.center (n + 1) = d.toSeq.center n :=
  (BlowupData.toSeq_center (BlowupData.prepend Z hZ d) (n + 1)).trans
    ((BlowupData.prepend_center_succ Z hZ d n).trans (BlowupData.toSeq_center d n).symm)

private theorem prepend_omitted {φ : X' ⟶ X} {d' : BlowupData X'} {d : BlowupData X}
    (c : PullbackComparison φ d'.toSeq d.toSeq) (Z : X.IdealSheafData)
    (hZ : IsBlowup (𝟙 X) Z) (hZ' : IsBlowup (𝟙 X') (Z.comap φ)) (i : ℕ)
    (hi : i < (BlowupData.prepend Z hZ d).toSeq.length)
    (hmiss : ∀ j : ℕ, j < (BlowupData.prepend (Z.comap φ) hZ' d').toSeq.length →
      prependIdx c.idx j ≠ i)
    (z : ↥((BlowupData.prepend Z hZ d).toSeq.obj i))
    (hz : z ∈ ((BlowupData.prepend Z hZ d).toSeq.center i).support) (x' : ↥X') :
    φ.base x' ≠ ((BlowupData.prepend Z hZ d).toSeq.structMap i).base z := by
  have hlen' : (BlowupData.prepend (Z.comap φ) hZ' d').toSeq.length = d'.toSeq.length + 1 :=
    prepend_toSeq_length (Z.comap φ) hZ' d'
  have hlen : (BlowupData.prepend Z hZ d).toSeq.length = d.toSeq.length + 1 :=
    prepend_toSeq_length Z hZ d
  have h0 : prependIdx c.idx 0 ≠ i := hmiss 0 (by omega)
  rw [prependIdx_zero] at h0
  obtain ⟨n, rfl⟩ : ∃ n : ℕ, i = n + 1 := ⟨i - 1, by omega⟩
  have hn : n < d.toSeq.length := by omega
  have hmiss' : ∀ m : ℕ, m < d'.toSeq.length → c.idx m ≠ n := by
    intro m hm hmn
    exact hmiss (m + 1) (by omega) (by rw [prependIdx_succ, hmn])
  have hzc : z ∈ (d.toSeq.center n).support := by
    have hz2 := hz
    rw [prepend_seq_center_succ Z hZ d n] at hz2
    exact hz2
  intro heq
  refine c.omitted n hn hmiss' z hzc x' ?_
  rw [← prepend_structMap_succ Z hZ d n]
  exact heq

def prepend {φ : X' ⟶ X} {d' : BlowupData X'} {d : BlowupData X}
    (c : PullbackComparison φ d'.toSeq d.toSeq) (Z : X.IdealSheafData)
    (hZ : IsBlowup (𝟙 X) Z) (hZ' : IsBlowup (𝟙 X') (Z.comap φ)) (hne : Z.comap φ ≠ ⊤) :
    PullbackComparison φ (BlowupData.prepend (Z.comap φ) hZ' d').toSeq
      (BlowupData.prepend Z hZ d).toSeq where
  idx := prependIdx c.idx
  map := prependMapAux c Z hZ hZ'
  idx_length := prepend_idx_length c Z hZ hZ'
  idx_lt := prepend_idx_lt c Z hZ hZ'
  idx_strictMono := prepend_idx_strictMono c Z hZ hZ'
  isPullback := prepend_isPullback c Z hZ hZ'
  step := prepend_step c Z hZ hZ'
  center_comap := prepend_center_comap c Z hZ hZ'
  center_ne_top := prepend_center_ne_top c Z hZ hZ' hne
  omitted := prepend_omitted c Z hZ hZ'

private def prependSkipMapAux {φ : X' ⟶ X} {d' : BlowupData X'} {d : BlowupData X}
    (c : PullbackComparison φ d'.toSeq d.toSeq) (Z : X.IdealSheafData)
    (hZ : IsBlowup (𝟙 X) Z) (j : ℕ) (hj : j ≤ d'.toSeq.length) :
    d'.toSeq.obj j ⟶ (BlowupData.prepend Z hZ d).toSeq.obj (shiftIdx c.idx j) :=
  c.map j hj ≫ eqToHom (prepend_toSeq_obj_succ Z hZ d (c.idx j)).symm

private theorem prependSkip_idx_length {φ : X' ⟶ X} {d' : BlowupData X'} {d : BlowupData X}
    (c : PullbackComparison φ d'.toSeq d.toSeq) (Z : X.IdealSheafData)
    (hZ : IsBlowup (𝟙 X) Z) :
    shiftIdx c.idx d'.toSeq.length = (BlowupData.prepend Z hZ d).toSeq.length := by
  rw [shiftIdx_apply, prepend_toSeq_length, c.idx_length]

private theorem prependSkip_idx_lt {φ : X' ⟶ X} {d' : BlowupData X'} {d : BlowupData X}
    (c : PullbackComparison φ d'.toSeq d.toSeq) (Z : X.IdealSheafData)
    (hZ : IsBlowup (𝟙 X) Z) (j : ℕ) (hj : j < d'.toSeq.length) :
    shiftIdx c.idx j < (BlowupData.prepend Z hZ d).toSeq.length := by
  have hlen : (BlowupData.prepend Z hZ d).toSeq.length = d.toSeq.length + 1 :=
    prepend_toSeq_length Z hZ d
  have hc : c.idx j < d.toSeq.length := c.idx_lt j hj
  rw [hlen, shiftIdx_apply]
  omega

private theorem prependSkip_idx_strictMono {φ : X' ⟶ X} {d' : BlowupData X'} {d : BlowupData X}
    (c : PullbackComparison φ d'.toSeq d.toSeq) (Z : X.IdealSheafData)
    (_hZ : IsBlowup (𝟙 X) Z) (j : ℕ) (hj : j < d'.toSeq.length) :
    shiftIdx c.idx j < shiftIdx c.idx (j + 1) := by
  have h : c.idx j < c.idx (j + 1) := c.idx_strictMono j hj
  simp only [shiftIdx_apply]
  omega

private theorem prependSkip_isPullback {φ : X' ⟶ X} {d' : BlowupData X'} {d : BlowupData X}
    (c : PullbackComparison φ d'.toSeq d.toSeq) (Z : X.IdealSheafData)
    (hZ : IsBlowup (𝟙 X) Z) (j : ℕ) (hj : j ≤ d'.toSeq.length) :
    IsPullback (prependSkipMapAux c Z hZ j hj) (d'.toSeq.structMap j)
      ((BlowupData.prepend Z hZ d).toSeq.structMap (shiftIdx c.idx j)) φ := by
  have h1 : prependSkipMapAux c Z hZ j hj = c.map j hj := by
    show c.map j hj ≫ 𝟙 (d.toSeq.obj (c.idx j)) = c.map j hj
    simp
  have h2 : (BlowupData.prepend Z hZ d).toSeq.structMap (shiftIdx c.idx j) =
      d.toSeq.structMap (c.idx j) := prepend_structMap_succ Z hZ d (c.idx j)
  rw [h1, h2]
  exact c.isPullback j hj

private theorem comp_eqToHom_refl {A B : Scheme.{u}} (f : A ⟶ B) (h : B = B) :
    f ≫ eqToHom h = f := by
  rw [eqToHom_refl, Category.comp_id]

private theorem prependSkipMapAux_eq {φ : X' ⟶ X} {d' : BlowupData X'} {d : BlowupData X}
    (c : PullbackComparison φ d'.toSeq d.toSeq) (Z : X.IdealSheafData)
    (hZ : IsBlowup (𝟙 X) Z) (j : ℕ) (hj : j ≤ d'.toSeq.length) :
    prependSkipMapAux c Z hZ j hj = c.map j hj :=
  comp_eqToHom_refl (c.map j hj) (prepend_toSeq_obj_succ Z hZ d (c.idx j)).symm

private theorem prependSkip_step {φ : X' ⟶ X} {d' : BlowupData X'} {d : BlowupData X}
    (c : PullbackComparison φ d'.toSeq d.toSeq) (Z : X.IdealSheafData)
    (hZ : IsBlowup (𝟙 X) Z) (j : ℕ) (hj : j < d'.toSeq.length) :
    d'.toSeq.blowupMap j ≫ prependSkipMapAux c Z hZ j (le_of_lt hj) =
      prependSkipMapAux c Z hZ (j + 1) hj ≫
        (BlowupData.prepend Z hZ d).toSeq.down
          (le_of_lt (prependSkip_idx_strictMono c Z hZ j hj)) := by
  have h1 : prependSkipMapAux c Z hZ j (le_of_lt hj) = c.map j (le_of_lt hj) :=
    prependSkipMapAux_eq c Z hZ j (le_of_lt hj)
  have h2 : prependSkipMapAux c Z hZ (j + 1) hj = c.map (j + 1) hj :=
    prependSkipMapAux_eq c Z hZ (j + 1) hj
  have hdown : (BlowupData.prepend Z hZ d).toSeq.down
        (le_of_lt (prependSkip_idx_strictMono c Z hZ j hj)) =
      d.toSeq.down (le_of_lt (c.idx_strictMono j hj)) :=
    prepend_down_shift Z hZ d (le_of_lt (c.idx_strictMono j hj))
      (le_of_lt (prependSkip_idx_strictMono c Z hZ j hj))
  rw [h1, h2, hdown]
  exact c.step j hj

private theorem comap_transport_right {A B B' : Scheme.{u}} (hB : B = B') (g : A ⟶ B)
    (J : B.IdealSheafData) (J' : B'.IdealSheafData) (K : A.IdealSheafData)
    (hK : K = J.comap g) (hJ : HEq J' J) :
    K = J'.comap (g ≫ eqToHom hB) := by
  subst hB
  have h1 : J' = J := eq_of_heq hJ
  subst h1
  rw [hK]
  simp

private theorem prependSkip_center_comap {φ : X' ⟶ X} {d' : BlowupData X'} {d : BlowupData X}
    (c : PullbackComparison φ d'.toSeq d.toSeq) (Z : X.IdealSheafData)
    (hZ : IsBlowup (𝟙 X) Z) (j : ℕ) (hj : j < d'.toSeq.length) :
    d'.toSeq.center j =
      ((BlowupData.prepend Z hZ d).toSeq.center (shiftIdx c.idx j)).comap
        (prependSkipMapAux c Z hZ j (le_of_lt hj)) := by
  have hc : d'.toSeq.center j =
      (d.toSeq.center (c.idx j)).comap (c.map j (le_of_lt hj)) := c.center_comap j hj
  have hJ : (BlowupData.prepend Z hZ d).toSeq.center (c.idx j + 1) =
      d.toSeq.center (c.idx j) :=
    (BlowupData.toSeq_center (BlowupData.prepend Z hZ d) (c.idx j + 1)).trans
      ((BlowupData.prepend_center_succ Z hZ d (c.idx j)).trans
        (BlowupData.toSeq_center d (c.idx j)).symm)
  show d'.toSeq.center j =
      ((BlowupData.prepend Z hZ d).toSeq.center (c.idx j + 1)).comap
        (c.map j (le_of_lt hj) ≫ eqToHom (prepend_toSeq_obj_succ Z hZ d (c.idx j)).symm)
  exact comap_transport_right (prepend_toSeq_obj_succ Z hZ d (c.idx j)).symm
    (c.map j (le_of_lt hj)) (d.toSeq.center (c.idx j))
    ((BlowupData.prepend Z hZ d).toSeq.center (c.idx j + 1))
    (d'.toSeq.center j) hc (heq_of_eq hJ)

private theorem prependSkip_center_ne_top {φ : X' ⟶ X} {d' : BlowupData X'} {d : BlowupData X}
    (c : PullbackComparison φ d'.toSeq d.toSeq) (_Z : X.IdealSheafData)
    (_hZ : IsBlowup (𝟙 X) _Z) (j : ℕ) (hj : j < d'.toSeq.length) :
    d'.toSeq.center j ≠ ⊤ := c.center_ne_top j hj

private theorem prependSkip_omitted {φ : X' ⟶ X} {d' : BlowupData X'} {d : BlowupData X}
    (c : PullbackComparison φ d'.toSeq d.toSeq) (Z : X.IdealSheafData)
    (hZ : IsBlowup (𝟙 X) Z) (htop : Z.comap φ = ⊤) (i : ℕ)
    (hi : i < (BlowupData.prepend Z hZ d).toSeq.length)
    (hmiss : ∀ j : ℕ, j < d'.toSeq.length → shiftIdx c.idx j ≠ i)
    (z : ↥((BlowupData.prepend Z hZ d).toSeq.obj i))
    (hz : z ∈ ((BlowupData.prepend Z hZ d).toSeq.center i).support) (x' : ↥X') :
    φ.base x' ≠ ((BlowupData.prepend Z hZ d).toSeq.structMap i).base z := by
  have hlen : (BlowupData.prepend Z hZ d).toSeq.length = d.toSeq.length + 1 :=
    prepend_toSeq_length Z hZ d
  cases i with
  | zero =>
      intro heq
      have hc0 : (BlowupData.prepend Z hZ d).toSeq.center 0 = Z :=
        (BlowupData.toSeq_center (BlowupData.prepend Z hZ d) 0).trans
          (BlowupData.prepend_center_zero Z hZ d)
      have hzZ : z ∈ Z.support := by
        rw [hc0] at hz
        exact hz
      have hst : (BlowupData.prepend Z hZ d).toSeq.structMap 0 = 𝟙 X :=
        prepend_structMap_zero Z hZ d
      have hb : φ.base x' ∈ Z.support := by
        rw [heq, hst]
        exact hzZ
      have hmem : x' ∈ (Z.comap φ).support :=
        AlgebraicGeometry.Scheme.IdealSheafData.mem_support_comap.mpr hb
      exact AlgebraicGeometry.Scheme.IdealSheafData.ne_top_of_mem_support
        (Z.comap φ) x' hmem htop
  | succ n =>
      have hn : n < d.toSeq.length := by omega
      have hmiss' : ∀ m : ℕ, m < d'.toSeq.length → c.idx m ≠ n := by
        intro m hm hmn
        exact hmiss m hm (by rw [shiftIdx_apply, hmn])
      have hzc : z ∈ (d.toSeq.center n).support := by
        have hz2 := hz
        rw [prepend_seq_center_succ Z hZ d n] at hz2
        exact hz2
      intro heq
      refine c.omitted n hn hmiss' z hzc x' ?_
      rw [← prepend_structMap_succ Z hZ d n]
      exact heq

def prependSkip {φ : X' ⟶ X} {d' : BlowupData X'} {d : BlowupData X}
    (c : PullbackComparison φ d'.toSeq d.toSeq) (Z : X.IdealSheafData)
    (hZ : IsBlowup (𝟙 X) Z) (htop : Z.comap φ = ⊤) :
    PullbackComparison φ d'.toSeq (BlowupData.prepend Z hZ d).toSeq where
  idx := shiftIdx c.idx
  map := prependSkipMapAux c Z hZ
  idx_length := prependSkip_idx_length c Z hZ
  idx_lt := prependSkip_idx_lt c Z hZ
  idx_strictMono := prependSkip_idx_strictMono c Z hZ
  isPullback := prependSkip_isPullback c Z hZ
  step := prependSkip_step c Z hZ
  center_comap := prependSkip_center_comap c Z hZ
  center_ne_top := prependSkip_center_ne_top c Z hZ
  omitted := prependSkip_omitted c Z hZ htop

end PullbackComparison

theorem IsPullbackSeq.prepend {X X' : Scheme.{u}} {φ : X' ⟶ X} {d' : BlowupData X'}
    {d : BlowupData X} (h : IsPullbackSeq φ d'.toSeq d.toSeq) (Z : X.IdealSheafData)
    (hZ : IsBlowup (𝟙 X) Z) (hZ' : IsBlowup (𝟙 X') (Z.comap φ)) (hne : Z.comap φ ≠ ⊤) :
    IsPullbackSeq φ (BlowupData.prepend (Z.comap φ) hZ' d').toSeq
      (BlowupData.prepend Z hZ d).toSeq := by
  obtain ⟨c⟩ := h.nonemptyPullbackComparison
  exact (c.prepend Z hZ hZ' hne).isPullbackSeq

theorem IsPullbackSeq.prependSkip {X X' : Scheme.{u}} {φ : X' ⟶ X} {d' : BlowupData X'}
    {d : BlowupData X} (h : IsPullbackSeq φ d'.toSeq d.toSeq) (Z : X.IdealSheafData)
    (hZ : IsBlowup (𝟙 X) Z) (htop : Z.comap φ = ⊤) :
    IsPullbackSeq φ d'.toSeq (BlowupData.prepend Z hZ d).toSeq := by
  obtain ⟨c⟩ := h.nonemptyPullbackComparison
  exact (c.prependSkip Z hZ htop).isPullbackSeq

private def strictPrependMap {X X' : Scheme.{u}} (φ : X' ⟶ X) {d' : BlowupData X'}
    {d : BlowupData X} (Z : X.IdealSheafData) (hZ : IsBlowup (𝟙 X) Z)
    (hZ' : IsBlowup (𝟙 X') (Z.comap φ))
    (σ : ∀ i : ℕ, i ≤ d'.toSeq.length → (d'.toSeq.obj i ⟶ d.toSeq.obj i)) :
    ∀ i : ℕ, i ≤ (BlowupData.prepend (Z.comap φ) hZ' d').toSeq.length →
      ((BlowupData.prepend (Z.comap φ) hZ' d').toSeq.obj i ⟶
        (BlowupData.prepend Z hZ d).toSeq.obj i)
  | 0, _ =>
      eqToHom (PullbackComparison.prepend_toSeq_obj_zero (Z.comap φ) hZ' d') ≫ φ ≫
        eqToHom (PullbackComparison.prepend_toSeq_obj_zero Z hZ d).symm
  | (n + 1), h =>
      eqToHom (PullbackComparison.prepend_toSeq_obj_succ (Z.comap φ) hZ' d' n) ≫
        σ n (PullbackComparison.prepend_le_of_succ_le (Z.comap φ) hZ' d' n h) ≫
        eqToHom (PullbackComparison.prepend_toSeq_obj_succ Z hZ d n).symm

private theorem strictPrependMap_zero {X X' : Scheme.{u}} (φ : X' ⟶ X) {d' : BlowupData X'}
    {d : BlowupData X} (Z : X.IdealSheafData) (hZ : IsBlowup (𝟙 X) Z)
    (hZ' : IsBlowup (𝟙 X') (Z.comap φ))
    (σ : ∀ i : ℕ, i ≤ d'.toSeq.length → (d'.toSeq.obj i ⟶ d.toSeq.obj i))
    (h : 0 ≤ (BlowupData.prepend (Z.comap φ) hZ' d').toSeq.length) :
    strictPrependMap φ Z hZ hZ' σ 0 h = φ := by
  show 𝟙 X' ≫ φ ≫ 𝟙 X = φ
  simp

private theorem strictPrependMap_succ {X X' : Scheme.{u}} (φ : X' ⟶ X) {d' : BlowupData X'}
    {d : BlowupData X} (Z : X.IdealSheafData) (hZ : IsBlowup (𝟙 X) Z)
    (hZ' : IsBlowup (𝟙 X') (Z.comap φ))
    (σ : ∀ i : ℕ, i ≤ d'.toSeq.length → (d'.toSeq.obj i ⟶ d.toSeq.obj i)) (n : ℕ)
    (h : n + 1 ≤ (BlowupData.prepend (Z.comap φ) hZ' d').toSeq.length)
    (hn : n ≤ d'.toSeq.length) :
    strictPrependMap φ Z hZ hZ' σ (n + 1) h = σ n hn := by
  show 𝟙 (d'.toSeq.obj n) ≫ σ n hn ≫ 𝟙 (d.toSeq.obj n) = σ n hn
  simp

private theorem prepend_isoZero_hom {Y : Scheme.{u}} (Z : Y.IdealSheafData)
    (hZ : IsBlowup (𝟙 Y) Z) (d : BlowupData Y) :
    (BlowupData.prepend Z hZ d).toSeq.isoZero.hom = 𝟙 Y := by
  rw [BlowupData.toSeq_isoZero, BlowupData.prepend_isoZero, Iso.refl_hom]

private theorem strictPrepend_zero_square {A B P Q : Scheme.{u}} (eP : P = A) (eQ : Q = B)
    (ψ : A ⟶ B) (I : Q ⟶ B) (J : P ⟶ A) (hI : HEq I (𝟙 B)) (hJ : HEq J (𝟙 A)) :
    (eqToHom eP ≫ ψ ≫ eqToHom eQ.symm) ≫ I = J ≫ ψ := by
  subst eP
  subst eQ
  have h1 := eq_of_heq hI
  have h2 := eq_of_heq hJ
  rw [h1, h2]
  simp

private theorem prepend_blowupMap_zero {Y : Scheme.{u}} (Z : Y.IdealSheafData)
    (hZ : IsBlowup (𝟙 Y) Z) (d : BlowupData Y) :
    (BlowupData.prepend Z hZ d).toSeq.blowupMap 0 = d.toSeq.isoZero.hom := by
  rw [BlowupData.toSeq_blowupMap, BlowupData.prepend_map_zero, BlowupData.toSeq_isoZero]

private theorem prepend_center_zero {Y : Scheme.{u}} (Z : Y.IdealSheafData)
    (hZ : IsBlowup (𝟙 Y) Z) (d : BlowupData Y) :
    (BlowupData.prepend Z hZ d).toSeq.center 0 = Z :=
  (BlowupData.toSeq_center (BlowupData.prepend Z hZ d) 0).trans
    (BlowupData.prepend_center_zero Z hZ d)

private theorem isPullback_congr {P Q R S : Scheme.{u}} {f f' : P ⟶ Q} {g g' : P ⟶ R}
    {h h' : Q ⟶ S} {k k' : R ⟶ S} (hf : f = f') (hg : g = g') (hh : h = h') (hk : k = k')
    (H : IsPullback f' g' h' k') : IsPullback f g h k := by
  rw [hf, hg, hh, hk]
  exact H

theorem IsStrictPullbackSeq.prepend {X X' : Scheme.{u}} {φ : X' ⟶ X} {d' : BlowupData X'}
    {d : BlowupData X} (h : IsStrictPullbackSeq φ d'.toSeq d.toSeq) (Z : X.IdealSheafData)
    (hZ : IsBlowup (𝟙 X) Z) (hZ' : IsBlowup (𝟙 X') (Z.comap φ)) :
    IsStrictPullbackSeq φ (BlowupData.prepend (Z.comap φ) hZ' d').toSeq
      (BlowupData.prepend Z hZ d).toSeq := by
  obtain ⟨hlen, σ, h0, hpb, descentField1⟩ := h
  refine ⟨?_, strictPrependMap φ Z hZ hZ' σ, ?_, ?_, ?_⟩
  · rw [PullbackComparison.prepend_toSeq_length (Z.comap φ) hZ' d',
      PullbackComparison.prepend_toSeq_length Z hZ d, hlen]
  · exact strictPrepend_zero_square
      (PullbackComparison.prepend_toSeq_obj_zero (Z.comap φ) hZ' d')
      (PullbackComparison.prepend_toSeq_obj_zero Z hZ d) φ
      ((BlowupData.prepend Z hZ d).toSeq.isoZero.hom)
      ((BlowupData.prepend (Z.comap φ) hZ' d').toSeq.isoZero.hom)
      (heq_of_eq (prepend_isoZero_hom Z hZ d))
      (heq_of_eq (prepend_isoZero_hom (Z.comap φ) hZ' d'))
  · intro i hi
    cases i with
    | zero =>
        have hz : (0 : ℕ) ≤ d'.toSeq.length := Nat.zero_le _
        have hsq : IsPullback (σ 0 hz) d'.toSeq.isoZero.hom d.toSeq.isoZero.hom φ :=
          (IsPullback.of_horiz_isIso ⟨h0.symm⟩).flip
        exact isPullback_congr (strictPrependMap_succ φ Z hZ hZ' σ 0 hi hz)
          (prepend_blowupMap_zero (Z.comap φ) hZ' d') (prepend_blowupMap_zero Z hZ d)
          (strictPrependMap_zero φ Z hZ hZ' σ hi.le) hsq
    | succ n =>
        have hlen' : (BlowupData.prepend (Z.comap φ) hZ' d').toSeq.length
            = d'.toSeq.length + 1 := PullbackComparison.prepend_toSeq_length (Z.comap φ) hZ' d'
        have hn : n < d'.toSeq.length := by omega
        exact isPullback_congr (strictPrependMap_succ φ Z hZ hZ' σ (n + 1) hi hn)
          (PullbackComparison.prepend_blowupMap_succ (Z.comap φ) hZ' d' n)
          (PullbackComparison.prepend_blowupMap_succ Z hZ d n)
          (strictPrependMap_succ φ Z hZ hZ' σ n hi.le hn.le) (hpb n hn)
  · intro i hi
    cases i with
    | zero =>
        exact PullbackComparison.comap_transport
          (PullbackComparison.prepend_toSeq_obj_zero (Z.comap φ) hZ' d')
          (PullbackComparison.prepend_toSeq_obj_zero Z hZ d).symm φ Z (Z.comap φ) rfl
          ((BlowupData.prepend (Z.comap φ) hZ' d').toSeq.center 0)
          ((BlowupData.prepend Z hZ d).toSeq.center 0)
          (heq_of_eq (prepend_center_zero Z hZ d))
          (heq_of_eq (prepend_center_zero (Z.comap φ) hZ' d'))
    | succ n =>
        have hlen' : (BlowupData.prepend (Z.comap φ) hZ' d').toSeq.length
            = d'.toSeq.length + 1 := PullbackComparison.prepend_toSeq_length (Z.comap φ) hZ' d'
        have hn : n < d'.toSeq.length := by omega
        exact PullbackComparison.comap_transport
          (PullbackComparison.prepend_toSeq_obj_succ (Z.comap φ) hZ' d' n)
          (PullbackComparison.prepend_toSeq_obj_succ Z hZ d n).symm (σ n hn.le)
          (d.toSeq.center n) (d'.toSeq.center n) (descentField1 n hn)
          ((BlowupData.prepend (Z.comap φ) hZ' d').toSeq.center (n + 1))
          ((BlowupData.prepend Z hZ d).toSeq.center (n + 1))
          (heq_of_eq (PullbackComparison.prepend_seq_center_succ Z hZ d n))
          (heq_of_eq (PullbackComparison.prepend_seq_center_succ (Z.comap φ) hZ' d' n))

end Hironaka

end
