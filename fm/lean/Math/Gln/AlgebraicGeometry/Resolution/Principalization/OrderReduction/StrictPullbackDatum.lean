import Mathlib
import Gln.AlgebraicGeometry.Resolution.Blowup.SeqRel
import Gln.AlgebraicGeometry.Resolution.Blowup.Transforms
import Gln.AlgebraicGeometry.Resolution.Charts.ControlledTransform
import Gln.AlgebraicGeometry.Resolution.Charts.StrictTransformFlatBaseChange
import Gln.AlgebraicGeometry.Resolution.Descent.FlatDescentSeq
import Gln.AlgebraicGeometry.Resolution.ForMathlib.IdealSheafData
import Gln.AlgebraicGeometry.Resolution.Principalization.Seq.BlowupData
import Gln.AlgebraicGeometry.Resolution.Principalization.Seq.ControlledFamily
import Gln.AlgebraicGeometry.Resolution.Principalization.Seq.MarkedSeq
import Gln.AlgebraicGeometry.Resolution.Principalization.Seq.MarkedTriple
import Gln.AlgebraicGeometry.Resolution.Statement

universe u

open CategoryTheory AlgebraicGeometry

noncomputable section

namespace Hironaka

structure StrictPullbackSeq {X' X : Scheme.{u}} (g : X' ⟶ X)
    (t : BlowupSeq X') (s : BlowupSeq X) where
  comp : ∀ i : ℕ, i ≤ t.length → (t.obj i ⟶ s.obj i)
  comp_zero : comp 0 (Nat.zero_le _) ≫ s.isoZero.hom = t.isoZero.hom ≫ g
  pullback : ∀ i : ℕ, ∀ hi : i < t.length,
    IsPullback (comp (i + 1) hi) (t.blowupMap i) (s.blowupMap i) (comp i hi.le)
  length_eq : t.length = s.length
  center_eq : ∀ i : ℕ, ∀ hi : i < t.length,
    t.center i = (s.center i).comap (comp i hi.le)

namespace StrictPullbackSeq

variable {X' X : Scheme.{u}} {g : X' ⟶ X} {t : BlowupSeq X'} {s : BlowupSeq X}

theorem isStrictPullbackSeq (D : StrictPullbackSeq g t s) : IsStrictPullbackSeq g t s :=
  ⟨D.length_eq, D.comp, D.comp_zero, D.pullback, D.center_eq⟩

theorem comp_zero_eq (D : StrictPullbackSeq g t s) :
    D.comp 0 (Nat.zero_le _) = t.isoZero.hom ≫ g ≫ s.isoZero.inv := by
  rw [← Category.assoc, ← D.comp_zero, Category.assoc, Iso.hom_inv_id, Category.comp_id]

private theorem flat_of_isPullback_snd {W₁ W₂ W₃ W₄ : Scheme.{u}}
    {fst : W₁ ⟶ W₂} {snd : W₁ ⟶ W₃} {f : W₂ ⟶ W₄} {gg : W₃ ⟶ W₄}
    (sq : IsPullback fst snd f gg) (hf : AlgebraicGeometry.Flat f) :
    AlgebraicGeometry.Flat snd :=
  MorphismProperty.IsStableUnderBaseChange.of_isPullback
    (P := @AlgebraicGeometry.Flat) sq hf

theorem flat_comp [AlgebraicGeometry.Flat g] (D : StrictPullbackSeq g t s)
    (i : ℕ) (hi : i ≤ t.length) : AlgebraicGeometry.Flat (D.comp i hi) := by
  revert hi
  induction i with
  | zero =>
      intro hi
      have sq : IsPullback t.isoZero.hom (D.comp 0 hi) g s.isoZero.hom :=
        IsPullback.of_horiz_isIso ⟨D.comp_zero.symm⟩
      exact flat_of_isPullback_snd sq inferInstance
  | succ j ih =>
      intro hi
      have hjl : j < t.length := hi
      exact flat_of_isPullback_snd (D.pullback j hjl).flip (ih hjl.le)

theorem surjective_comp [AlgebraicGeometry.Flat g] [AlgebraicGeometry.Surjective g]
    (D : StrictPullbackSeq g t s) (i : ℕ) (hi : i ≤ t.length) :
    AlgebraicGeometry.Surjective (D.comp i hi) :=
  (flat_and_surjective_of_pullbackSquares g t s t.length D.comp D.comp_zero D.pullback i hi).2

end StrictPullbackSeq

noncomputable def IsStrictPullbackSeq.toStrictPullbackSeq {X' X : Scheme.{u}} {g : X' ⟶ X}
    {t : BlowupSeq X'} {s : BlowupSeq X} (h : IsStrictPullbackSeq g t s) :
    StrictPullbackSeq g t s where
  comp := h.2.choose
  comp_zero := h.2.choose_spec.1
  pullback := h.2.choose_spec.2.1
  length_eq := h.length_eq
  center_eq := h.2.choose_spec.2.2

theorem MarkedBlowupData.le_toBlowupSeq_length {k : Type u} [Field k] {X : Scheme.{u}}
    {p : X ⟶ Spec (CommRingCat.of k)} {I : X.IdealSheafData} {m : ℕ}
    {E : List X.IdealSheafData} (t : MarkedBlowupData p I m E) {i : ℕ} (hi : i ≤ t.length) :
    i ≤ t.toMarkedSeq.toBlowupSeq.length := by
  rw [MarkedBlowupData.toMarkedSeq_toBlowupSeq, BlowupData.toSeq_length]
  exact hi

theorem MarkedBlowupData.lt_toBlowupSeq_length {k : Type u} [Field k] {X : Scheme.{u}}
    {p : X ⟶ Spec (CommRingCat.of k)} {I : X.IdealSheafData} {m : ℕ}
    {E : List X.IdealSheafData} (t : MarkedBlowupData p I m E) {i : ℕ} (hi : i < t.length) :
    i < t.toMarkedSeq.toBlowupSeq.length := by
  rw [MarkedBlowupData.toMarkedSeq_toBlowupSeq, BlowupData.toSeq_length]
  exact hi

section Data

variable {k : Type u} [Field k] {X' X : Scheme.{u}} {q : X' ⟶ Spec (CommRingCat.of k)}
  {g : X' ⟶ X} {I : X.IdealSheafData} {m : ℕ} {E : List X.IdealSheafData} {d : BlowupData X}

def MarkedBlowupData.pbMap
    (t : MarkedBlowupData q (I.comap g) m (E.map fun A => A.comap g))
    (D : StrictPullbackSeq g t.toMarkedSeq.toBlowupSeq d.toSeq)
    (i : ℕ) (hi : i ≤ t.length) : t.obj i ⟶ d.obj i :=
  D.comp i (t.le_toBlowupSeq_length hi)

theorem MarkedBlowupData.pbMap_eq
    (t : MarkedBlowupData q (I.comap g) m (E.map fun A => A.comap g))
    (D : StrictPullbackSeq g t.toMarkedSeq.toBlowupSeq d.toSeq)
    (i : ℕ) (hi : i ≤ t.length) :
    t.pbMap D i hi = D.comp i (t.le_toBlowupSeq_length hi) := rfl

theorem MarkedBlowupData.pbMap_zero
    (t : MarkedBlowupData q (I.comap g) m (E.map fun A => A.comap g))
    (D : StrictPullbackSeq g t.toMarkedSeq.toBlowupSeq d.toSeq) :
    t.pbMap D 0 (Nat.zero_le _) ≫ d.isoZero.hom = t.isoZero.hom ≫ g :=
  D.comp_zero

theorem MarkedBlowupData.flat_pbMap [AlgebraicGeometry.Flat g]
    (t : MarkedBlowupData q (I.comap g) m (E.map fun A => A.comap g))
    (D : StrictPullbackSeq g t.toMarkedSeq.toBlowupSeq d.toSeq)
    (i : ℕ) (hi : i ≤ t.length) : AlgebraicGeometry.Flat (t.pbMap D i hi) := by
  rw [MarkedBlowupData.pbMap_eq]
  exact D.flat_comp i (t.le_toBlowupSeq_length hi)

theorem MarkedBlowupData.surjective_pbMap [AlgebraicGeometry.Flat g]
    [AlgebraicGeometry.Surjective g]
    (t : MarkedBlowupData q (I.comap g) m (E.map fun A => A.comap g))
    (D : StrictPullbackSeq g t.toMarkedSeq.toBlowupSeq d.toSeq)
    (i : ℕ) (hi : i ≤ t.length) : AlgebraicGeometry.Surjective (t.pbMap D i hi) := by
  rw [MarkedBlowupData.pbMap_eq]
  exact D.surjective_comp i (t.le_toBlowupSeq_length hi)

theorem MarkedBlowupData.length_eq_of_pbData
    (t : MarkedBlowupData q (I.comap g) m (E.map fun A => A.comap g))
    (D : StrictPullbackSeq g t.toMarkedSeq.toBlowupSeq d.toSeq) :
    t.length = d.length := by
  have h := D.length_eq
  rw [MarkedBlowupData.toMarkedSeq_toBlowupSeq] at h
  simpa only [BlowupData.toSeq_length] using h

theorem MarkedBlowupData.pbMap_isPullback
    (t : MarkedBlowupData q (I.comap g) m (E.map fun A => A.comap g))
    (D : StrictPullbackSeq g t.toMarkedSeq.toBlowupSeq d.toSeq)
    (i : ℕ) (hi : i < t.length) :
    IsPullback (t.pbMap D (i + 1) (show i + 1 ≤ t.length from hi)) (t.map i) (d.map i)
      (t.pbMap D i hi.le) := by
  have h := D.pullback i (t.lt_toBlowupSeq_length hi)
  rw [MarkedBlowupData.toMarkedSeq_blowupMap, BlowupData.toSeq_blowupMap] at h
  exact h

theorem MarkedBlowupData.pbMap_comp_map
    (t : MarkedBlowupData q (I.comap g) m (E.map fun A => A.comap g))
    (D : StrictPullbackSeq g t.toMarkedSeq.toBlowupSeq d.toSeq)
    (i : ℕ) (hi : i < t.length) :
    t.pbMap D (i + 1) (show i + 1 ≤ t.length from hi) ≫ d.map i =
      t.map i ≫ t.pbMap D i hi.le :=
  (t.pbMap_isPullback D i hi).w

theorem MarkedBlowupData.pbMap_center
    (t : MarkedBlowupData q (I.comap g) m (E.map fun A => A.comap g))
    (D : StrictPullbackSeq g t.toMarkedSeq.toBlowupSeq d.toSeq)
    (i : ℕ) (hi : i < t.length) :
    t.center i = (d.center i).comap (t.pbMap D i hi.le) :=
  D.center_eq i (t.lt_toBlowupSeq_length hi)

theorem MarkedBlowupData.pbMap_exceptionalIdeal
    (t : MarkedBlowupData q (I.comap g) m (E.map fun A => A.comap g))
    (D : StrictPullbackSeq g t.toMarkedSeq.toBlowupSeq d.toSeq)
    (i : ℕ) (hi : i < t.length) :
    exceptionalIdeal (t.map i) (t.center i) =
      (exceptionalIdeal (d.map i) (d.center i)).comap
        (t.pbMap D (i + 1) (show i + 1 ≤ t.length from hi)) := by
  have hc : t.center i = (d.center i).comap (t.pbMap D i hi.le) := t.pbMap_center D i hi
  have hsq : t.pbMap D (i + 1) (show i + 1 ≤ t.length from hi) ≫ d.map i =
      t.map i ≫ t.pbMap D i hi.le := t.pbMap_comp_map D i hi
  rw [exceptionalIdeal_eq, exceptionalIdeal_eq, hc, ← Scheme.IdealSheafData.comap_comp,
    ← Scheme.IdealSheafData.comap_comp, hsq]

theorem MarkedBlowupData.pbMap_ideal
    (t : MarkedBlowupData q (I.comap g) m (E.map fun A => A.comap g))
    (D : StrictPullbackSeq g t.toMarkedSeq.toBlowupSeq d.toSeq)
    (hdiv : ∀ i < d.length, ∃ B : (d.obj (i + 1)).IdealSheafData,
      exceptionalIdeal (d.map i) (d.center i) ^ m * B =
        (d.ctrlIdeal I m i).comap (d.map i))
    (i : ℕ) (hi : i ≤ t.length) :
    t.ideal i = (d.ctrlIdeal I m i).comap (t.pbMap D i hi) := by
  revert hi
  induction i with
  | zero =>
      intro hi
      have h0 : t.pbMap D 0 hi ≫ d.isoZero.hom = t.isoZero.hom ≫ g := t.pbMap_zero D
      rw [t.ideal_zero, d.ctrlIdeal_zero I m, ← Scheme.IdealSheafData.comap_comp,
        ← Scheme.IdealSheafData.comap_comp, h0]
  | succ j ih =>
      intro hi
      have hj : j < t.length := hi
      have hjd : j < d.length := by
        have hlen := t.length_eq_of_pbData D
        omega
      have hct : exceptionalIdeal (d.map j) (d.center j) ^ m * d.ctrlIdeal I m (j + 1) =
          (d.ctrlIdeal I m j).comap (d.map j) :=
        d.pow_mul_ctrlIdeal_succ I m j (hdiv j hjd)
      have hexc : exceptionalIdeal (t.map j) (t.center j) =
          (exceptionalIdeal (d.map j) (d.center j)).comap (t.pbMap D (j + 1) hi) :=
        t.pbMap_exceptionalIdeal D j hj
      have hcomp : t.pbMap D (j + 1) hi ≫ d.map j = t.map j ≫ t.pbMap D j hj.le :=
        t.pbMap_comp_map D j hj
      have hih : t.ideal j = (d.ctrlIdeal I m j).comap (t.pbMap D j hj.le) := ih hj.le
      have hsucc : exceptionalIdeal (t.map j) (t.center j) ^ m * t.ideal (j + 1) =
          (t.ideal j).comap (t.map j) := t.ideal_succ j hj
      have main : exceptionalIdeal (t.map j) (t.center j) ^ m *
          (d.ctrlIdeal I m (j + 1)).comap (t.pbMap D (j + 1) hi) =
          exceptionalIdeal (t.map j) (t.center j) ^ m * t.ideal (j + 1) := by
        rw [hsucc, hih, hexc, ← Scheme.IdealSheafData.comap_pow,
          ← Scheme.IdealSheafData.comap_mul_res, hct, ← Scheme.IdealSheafData.comap_comp,
          ← Scheme.IdealSheafData.comap_comp, hcomp]
      exact (((isEffectiveCartier_exceptionalIdeal
        (t.isBlowup j hj)).pow m).eq_of_mul_eq_mul main).symm

theorem MarkedBlowupData.pbMap_boundary [AlgebraicGeometry.Flat g]
    (t : MarkedBlowupData q (I.comap g) m (E.map fun A => A.comap g))
    (D : StrictPullbackSeq g t.toMarkedSeq.toBlowupSeq d.toSeq)
    (hNd : ∀ i ≤ d.length, IsLocallyNoetherian (d.obj i))
    (hNt : ∀ i ≤ t.length, IsLocallyNoetherian (t.obj i))
    (i : ℕ) (hi : i ≤ t.length) :
    t.boundary i = (d.bdry E i).map (fun A => A.comap (t.pbMap D i hi)) := by
  revert hi
  induction i with
  | zero =>
      intro hi
      have h0 : t.pbMap D 0 hi ≫ d.isoZero.hom = t.isoZero.hom ≫ g := t.pbMap_zero D
      have key : ∀ A : X.IdealSheafData,
          (A.comap g).comap t.isoZero.hom =
            (A.comap d.isoZero.hom).comap (t.pbMap D 0 hi) := by
        intro A
        rw [← Scheme.IdealSheafData.comap_comp, ← Scheme.IdealSheafData.comap_comp, h0]
      rw [MarkedBlowupData.boundary_zero, BlowupData.bdry_zero]
      simp only [List.map_map, Function.comp_def, key]
  | succ j ih =>
      intro hi
      have hj : j < t.length := hi
      have hlen : t.length = d.length := t.length_eq_of_pbData D
      have hjd : j < d.length := by omega
      have : IsLocallyNoetherian (d.obj (j + 1)) := hNd (j + 1) hjd
      have : IsLocallyNoetherian (t.obj (j + 1)) := hNt (j + 1) hi
      have : AlgebraicGeometry.Flat (t.pbMap D j hj.le) := t.flat_pbMap D j hj.le
      have hst : ∀ A : (d.obj j).IdealSheafData,
          strictTransform (t.map j) (t.center j) (A.comap (t.pbMap D j hj.le)) =
            (strictTransform (d.map j) (d.center j) A).comap (t.pbMap D (j + 1) hi) := by
        intro A
        have h := comap_strictTransform_of_flat_of_isLocallyNoetherian (d.map j)
          (t.pbMap D j hj.le) (t.map j) (t.pbMap D (j + 1) hi)
          (t.pbMap_isPullback D j hj) (d.center j) A (d.isBlowup j hjd)
        rw [h, t.pbMap_center D j hj]
      have hexc : exceptionalIdeal (t.map j) (t.center j) =
          (exceptionalIdeal (d.map j) (d.center j)).comap (t.pbMap D (j + 1) hi) :=
        t.pbMap_exceptionalIdeal D j hj
      rw [t.boundary_succ j hj, ih hj.le, d.bdry_succ E j]
      simp only [List.map_append, List.map_map, List.map_cons, List.map_nil,
        Function.comp_def, hst, hexc]

end Data

end Hironaka

end
