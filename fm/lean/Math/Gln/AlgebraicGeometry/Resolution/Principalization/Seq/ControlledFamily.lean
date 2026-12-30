import Mathlib
import Gln.AlgebraicGeometry.Resolution.Blowup.BlowupBasic
import Gln.AlgebraicGeometry.Resolution.Blowup.Transforms
import Gln.AlgebraicGeometry.Resolution.Coordinates.SNC
import Gln.AlgebraicGeometry.Resolution.Derivations.IdealSheafOrder
import Gln.AlgebraicGeometry.Resolution.ForMathlib.Ideal
import Gln.AlgebraicGeometry.Resolution.ForMathlib.IdealSheafData
import Gln.AlgebraicGeometry.Resolution.Principalization.Seq.BlowupData
import Gln.AlgebraicGeometry.Resolution.Principalization.Seq.MarkedSeq
import Gln.AlgebraicGeometry.Resolution.Principalization.Seq.MarkedTriple
import Gln.AlgebraicGeometry.Resolution.Principalization.Seq.OneStep
import Gln.AlgebraicGeometry.Resolution.Statement

universe u

open CategoryTheory AlgebraicGeometry

noncomputable section

namespace Hironaka

noncomputable def BlowupData.ctrlIdeal {X : Scheme.{u}} (d : BlowupData X)
    (I : X.IdealSheafData) (m : ℕ) : ∀ i : ℕ, (d.obj i).IdealSheafData
  | 0 => I.comap d.isoZero.hom
  | (i + 1) =>
      twist ((d.ctrlIdeal I m i).comap (d.map i))
        (exceptionalIdeal (d.map i) (d.center i)) m

@[simp]
theorem BlowupData.ctrlIdeal_zero {X : Scheme.{u}} (d : BlowupData X)
    (I : X.IdealSheafData) (m : ℕ) :
    d.ctrlIdeal I m 0 = I.comap d.isoZero.hom := rfl

@[simp]
theorem BlowupData.ctrlIdeal_succ {X : Scheme.{u}} (d : BlowupData X)
    (I : X.IdealSheafData) (m : ℕ) (i : ℕ) :
    d.ctrlIdeal I m (i + 1) =
      twist ((d.ctrlIdeal I m i).comap (d.map i))
        (exceptionalIdeal (d.map i) (d.center i)) m := rfl

theorem BlowupData.pow_mul_ctrlIdeal_succ {X : Scheme.{u}} (d : BlowupData X)
    (I : X.IdealSheafData) (m : ℕ) (i : ℕ)
    (h : ∃ B : (d.obj (i + 1)).IdealSheafData,
      exceptionalIdeal (d.map i) (d.center i) ^ m * B =
        (d.ctrlIdeal I m i).comap (d.map i)) :
    exceptionalIdeal (d.map i) (d.center i) ^ m * d.ctrlIdeal I m (i + 1) =
      (d.ctrlIdeal I m i).comap (d.map i) := by
  rw [d.ctrlIdeal_succ I m i]
  exact pow_mul_twist _ _ m h

noncomputable def BlowupData.bdry {X : Scheme.{u}} (d : BlowupData X)
    (E : List X.IdealSheafData) : ∀ i : ℕ, List (d.obj i).IdealSheafData
  | 0 => E.map (fun D => D.comap d.isoZero.hom)
  | (i + 1) =>
      (d.bdry E i).map (strictTransform (d.map i) (d.center i)) ++
        [exceptionalIdeal (d.map i) (d.center i)]

@[simp]
theorem BlowupData.bdry_zero {X : Scheme.{u}} (d : BlowupData X)
    (E : List X.IdealSheafData) :
    d.bdry E 0 = E.map (fun D => D.comap d.isoZero.hom) := rfl

@[simp]
theorem BlowupData.bdry_succ {X : Scheme.{u}} (d : BlowupData X)
    (E : List X.IdealSheafData) (i : ℕ) :
    d.bdry E (i + 1) =
      (d.bdry E i).map (strictTransform (d.map i) (d.center i)) ++
        [exceptionalIdeal (d.map i) (d.center i)] := rfl

theorem BlowupData.bdry_length {X : Scheme.{u}} (d : BlowupData X)
    (E : List X.IdealSheafData) (i : ℕ) :
    (d.bdry E i).length = E.length + i := by
  induction i with
  | zero =>
      rw [d.bdry_zero E, List.length_map]
      omega
  | succ j ih =>
      rw [d.bdry_succ E j, List.length_append, List.length_map, ih,
        List.length_cons, List.length_nil]
      omega

structure BlowupData.IsMarked {k : Type u} [Field k] {X : Scheme.{u}} (d : BlowupData X)
    (p : X ⟶ Spec (CommRingCat.of k)) (I : X.IdealSheafData) (m : ℕ)
    (E : List X.IdealSheafData) : Prop where
  divisible : ∀ i < d.length, ∃ B : (d.obj (i + 1)).IdealSheafData,
    exceptionalIdeal (d.map i) (d.center i) ^ m * B =
      (d.ctrlIdeal I m i).comap (d.map i)
  center_order : ∀ i < d.length,
    ((d.center i).support : Set ↥(d.obj i)) ⊆ coSupport (d.ctrlIdeal I m i) m
  center_smooth : ∀ i < d.length,
    AlgebraicGeometry.Smooth ((d.center i).subschemeι ≫ d.proj i ≫ p)
  markedOrderReductionField1 : ∀ i < d.length,
    CoordinatesDef1 (d.proj i ≫ p) (d.center i) (d.bdry E i)

noncomputable def BlowupData.toMarkedData {k : Type u} [Field k] {X : Scheme.{u}}
    (d : BlowupData X) (p : X ⟶ Spec (CommRingCat.of k)) (I : X.IdealSheafData) (m : ℕ)
    (E : List X.IdealSheafData) (h : d.IsMarked p I m E) : MarkedBlowupData p I m E where
  toBlowupData := d
  proj := d.proj
  proj_zero := d.proj_zero
  proj_succ := d.proj_succ
  ideal := d.ctrlIdeal I m
  boundary := d.bdry E
  ideal_zero := rfl
  boundary_zero := rfl
  center_order := h.center_order
  center_smooth := h.center_smooth
  markedOrderReductionField1 := h.markedOrderReductionField1
  ideal_succ := fun i hi => d.pow_mul_ctrlIdeal_succ I m i (h.divisible i hi)
  boundary_succ := fun i _ => d.bdry_succ E i

section ToMarkedData

variable {k : Type u} [Field k] {X : Scheme.{u}} (d : BlowupData X)
  (p : X ⟶ Spec (CommRingCat.of k)) (I : X.IdealSheafData) (m : ℕ)
  (E : List X.IdealSheafData) (h : d.IsMarked p I m E)

@[simp]
theorem BlowupData.toMarkedData_toBlowupData :
    (d.toMarkedData p I m E h).toBlowupData = d := rfl

@[simp]
theorem BlowupData.toMarkedData_length :
    (d.toMarkedData p I m E h).length = d.length := rfl

theorem BlowupData.toMarkedData_obj (i : ℕ) :
    (d.toMarkedData p I m E h).obj i = d.obj i := rfl

@[simp]
theorem BlowupData.toMarkedData_center (i : ℕ) :
    (d.toMarkedData p I m E h).center i = d.center i := rfl

@[simp]
theorem BlowupData.toMarkedData_map (i : ℕ) :
    (d.toMarkedData p I m E h).map i = d.map i := rfl

@[simp]
theorem BlowupData.toMarkedData_proj (i : ℕ) :
    (d.toMarkedData p I m E h).proj i = d.proj i := rfl

@[simp]
theorem BlowupData.toMarkedData_ideal (i : ℕ) :
    (d.toMarkedData p I m E h).ideal i = d.ctrlIdeal I m i := rfl

@[simp]
theorem BlowupData.toMarkedData_boundary (i : ℕ) :
    (d.toMarkedData p I m E h).boundary i = d.bdry E i := rfl

@[simp]
theorem BlowupData.toMarkedData_toMarkedSeq_toBlowupSeq :
    (d.toMarkedData p I m E h).toMarkedSeq.toBlowupSeq = d.toSeq :=
  MarkedBlowupData.toMarkedSeq_toBlowupSeq _

end ToMarkedData

private theorem ideal_le_of_span_mul_eq {R : Type u} [CommRing R] {f : R}
    (hf : f ∈ nonZeroDivisors R) {I J : Ideal R}
    (h : Ideal.span ({f} : Set R) * I = Ideal.span ({f} : Set R) * J) : I ≤ J := by
  intro a ha
  have h1 : f * a ∈ Ideal.span ({f} : Set R) * J := by
    rw [← h]
    exact Ideal.mul_mem_mul (Ideal.mem_span_singleton_self f) ha
  obtain ⟨z, hz, hfz⟩ := Ideal.mem_span_singleton_mul.mp h1
  have hza : a = z := ((mul_cancel_left_mem_nonZeroDivisors hf).mp hfz).symm
  rw [hza]
  exact hz

private theorem ideal_span_singleton_mul_cancel {R : Type u} [CommRing R] {f : R}
    (hf : f ∈ nonZeroDivisors R) {I J : Ideal R}
    (h : Ideal.span ({f} : Set R) * I = Ideal.span ({f} : Set R) * J) : I = J :=
  le_antisymm (ideal_le_of_span_mul_eq hf h) (ideal_le_of_span_mul_eq hf h.symm)

private theorem stalkIdeal_eq_of_mul_eq_mul {Y : Scheme.{u}} {F A B : Y.IdealSheafData}
    (hF : IsEffectiveCartier F) (h : F * A = F * B) (x : ↥Y) :
    stalkIdeal A x = stalkIdeal B x := by
  obtain ⟨U, f, hxU, hf, hFU⟩ := hF x
  let _ : Algebra ↑(Y.presheaf.obj (Opposite.op (U : Y.Opens))) ↑(Y.presheaf.stalk x) :=
    TopCat.Presheaf.algebra_section_stalk Y.presheaf (⟨x, hxU⟩ : ↥(U : Y.Opens))
  have : IsLocalization
      (IsAffineOpen.primeIdealOf U.2 (⟨x, hxU⟩ : ↥(U : Y.Opens))).asIdeal.primeCompl
      ↑(Y.presheaf.stalk x) :=
    IsAffineOpen.isLocalization_stalk U.2 (⟨x, hxU⟩ : ↥(U : Y.Opens))
  have hnzd : (CommRingCat.Hom.hom (Y.presheaf.germ (U : Y.Opens) x hxU)) f ∈
      nonZeroDivisors ↑(Y.presheaf.stalk x) :=
    IsLocalization.map_nonZeroDivisors_le
      (IsAffineOpen.primeIdealOf U.2 (⟨x, hxU⟩ : ↥(U : Y.Opens))).asIdeal.primeCompl
      ↑(Y.presheaf.stalk x) ⟨f, hf, rfl⟩
  have hFx : stalkIdeal F x =
      Ideal.span ({(CommRingCat.Hom.hom (Y.presheaf.germ (U : Y.Opens) x hxU)) f} :
        Set ↑(Y.presheaf.stalk x)) := by
    rw [stalkIdeal_eq_map_germ F x U hxU, hFU, Ideal.map_span, Set.image_singleton]
  have hmul : stalkIdeal F x * stalkIdeal A x = stalkIdeal F x * stalkIdeal B x := by
    rw [← stalkIdeal_mul, ← stalkIdeal_mul, h]
  rw [hFx] at hmul
  exact ideal_span_singleton_mul_cancel hnzd hmul

private theorem eq_of_stalkIdeal_eq {Y : Scheme.{u}} {A B : Y.IdealSheafData}
    (h : ∀ x : ↥Y, stalkIdeal A x = stalkIdeal B x) : A = B := by
  apply Scheme.IdealSheafData.ext
  funext V
  apply Ideal.eq_of_localization_maximal
  intro P hP
  have : P.IsPrime := hP.isPrime
  have hx : IsAffineOpen.fromSpec V.2 (⟨P, hP.isPrime⟩ : PrimeSpectrum _) ∈ (V : Y.Opens) := by
    have hr : IsAffineOpen.fromSpec V.2 (⟨P, hP.isPrime⟩ : PrimeSpectrum _) ∈
        Set.range (IsAffineOpen.fromSpec V.2) := Set.mem_range_self _
    rw [IsAffineOpen.range_fromSpec V.2] at hr
    exact hr
  let _ : Algebra ↑(Y.presheaf.obj (Opposite.op (V : Y.Opens)))
      ↑(Y.presheaf.stalk (IsAffineOpen.fromSpec V.2 (⟨P, hP.isPrime⟩ : PrimeSpectrum _))) :=
    TopCat.Presheaf.algebra_section_stalk Y.presheaf
      (⟨IsAffineOpen.fromSpec V.2 (⟨P, hP.isPrime⟩ : PrimeSpectrum _), hx⟩ : ↥(V : Y.Opens))
  have : IsLocalization P.primeCompl
      ↑(Y.presheaf.stalk (IsAffineOpen.fromSpec V.2 (⟨P, hP.isPrime⟩ : PrimeSpectrum _))) :=
    IsAffineOpen.isLocalization_stalk' V.2 (⟨P, hP.isPrime⟩ : PrimeSpectrum _) hx
  have key := h (IsAffineOpen.fromSpec V.2 (⟨P, hP.isPrime⟩ : PrimeSpectrum _))
  rw [stalkIdeal_eq_map_germ A _ V hx, stalkIdeal_eq_map_germ B _ V hx] at key
  exact IsLocalization.map_eq_map_of_map_eq_map P.primeCompl key

theorem isEffectiveCartier_exceptionalIdeal {X' X : Scheme.{u}} {f : X' ⟶ X}
    {Z : X.IdealSheafData} (h : IsBlowup f Z) :
    IsEffectiveCartier (exceptionalIdeal f Z) := by
  rw [exceptionalIdeal_eq]
  exact IsBlowup.isEffectiveCartier_comap h

theorem isEffectiveCartier_pow {Y : Scheme.{u}} {F : Y.IdealSheafData}
    (hF : IsEffectiveCartier F) (m : ℕ) : IsEffectiveCartier (F ^ m) := by
  intro x
  obtain ⟨U, f, hxU, hf, hFU⟩ := hF x
  refine ⟨U, f ^ m, hxU, pow_mem hf m, ?_⟩
  rw [Scheme.IdealSheafData.ideal_pow]
  show F.ideal U ^ m = _
  rw [hFU, Ideal.span_singleton_pow]

theorem eq_of_isEffectiveCartier_mul_eq_mul {Y : Scheme.{u}} {F A B : Y.IdealSheafData}
    (hF : IsEffectiveCartier F) (h : F * A = F * B) : A = B :=
  eq_of_stalkIdeal_eq (stalkIdeal_eq_of_mul_eq_mul hF h)

theorem eq_of_isEffectiveCartier_pow_mul_eq_mul {Y : Scheme.{u}} {F A B : Y.IdealSheafData}
    (hF : IsEffectiveCartier F) (m : ℕ) (h : F ^ m * A = F ^ m * B) : A = B :=
  eq_of_isEffectiveCartier_mul_eq_mul (isEffectiveCartier_pow hF m) h

theorem BlowupData.eq_of_pow_exceptionalIdeal_mul_eq_mul {X : Scheme.{u}} (d : BlowupData X)
    {i : ℕ} (hi : i < d.length) (m : ℕ) (A B : (d.obj (i + 1)).IdealSheafData)
    (h : exceptionalIdeal (d.map i) (d.center i) ^ m * A =
      exceptionalIdeal (d.map i) (d.center i) ^ m * B) : A = B :=
  eq_of_isEffectiveCartier_pow_mul_eq_mul
    (isEffectiveCartier_exceptionalIdeal (d.isBlowup i hi)) m h

theorem exists_pow_mul_eq_mul_pow {Y : Scheme.{u}} (F M N : Y.IdealSheafData) (m s e : ℕ)
    (hme : m ≤ e + s) (h : F ^ e * M = N) :
    ∃ C : Y.IdealSheafData, F ^ m * C = N * F ^ s := by
  refine ⟨M * F ^ (e + s - m), ?_⟩
  have hexp : m + (e + s - m) = e + s := by omega
  rw [← mul_assoc, mul_comm (F ^ m) M, mul_assoc, ← pow_add, hexp, pow_add, ← mul_assoc,
    mul_comm M (F ^ e), h]

theorem exists_pow_mul_eq_comap_mul_pow {X' X : Scheme.{u}} (π : X' ⟶ X)
    (Z Mon : X.IdealSheafData) (M : X'.IdealSheafData) (m s e : ℕ) (hme : m ≤ e + s)
    (h : exceptionalIdeal π Z ^ e * M = Mon.comap π) :
    ∃ C : X'.IdealSheafData,
      exceptionalIdeal π Z ^ m * C = Mon.comap π * exceptionalIdeal π Z ^ s :=
  exists_pow_mul_eq_mul_pow (exceptionalIdeal π Z) M (Mon.comap π) m s e hme h

theorem eq_mul_of_pow_mul_eq_of_pow_mul_eq {X' X : Scheme.{u}} (π : X' ⟶ X)
    (Z Mon A B : X.IdealSheafData) (m s : ℕ) (A' B' C : X'.IdealSheafData)
    (hF : IsEffectiveCartier (exceptionalIdeal π Z))
    (hB : B = Mon * A)
    (hB' : exceptionalIdeal π Z ^ m * B' = B.comap π)
    (hA' : exceptionalIdeal π Z ^ s * A' = A.comap π)
    (hC : exceptionalIdeal π Z ^ m * C = Mon.comap π * exceptionalIdeal π Z ^ s) :
    B' = C * A' := by
  refine eq_of_isEffectiveCartier_pow_mul_eq_mul hF m ?_
  rw [hB', hB, Scheme.IdealSheafData.comap_mul_res, ← mul_assoc, hC, mul_assoc, hA']

namespace MarkedBlowupData

theorem proj_eq_toBlowupData_proj {k : Type u} [Field k] {X : Scheme.{u}}
    {p : X ⟶ Spec (CommRingCat.of k)} {I : X.IdealSheafData} {m : ℕ}
    {E : List X.IdealSheafData} (s : MarkedBlowupData p I m E) (i : ℕ) :
    s.proj i = s.toBlowupData.proj i := by
  induction i with
  | zero => rw [s.proj_zero, s.toBlowupData.proj_zero]
  | succ j ih => rw [s.proj_succ j, s.toBlowupData.proj_succ j, ih]

theorem ctrlIdeal_bdry_eq {k : Type u} [Field k] {X : Scheme.{u}}
    {p : X ⟶ Spec (CommRingCat.of k)} {I : X.IdealSheafData} {m : ℕ}
    {E : List X.IdealSheafData} (s : MarkedBlowupData p I m E)
    (huniq : ∀ i < s.length, ∀ A B : (s.obj (i + 1)).IdealSheafData,
      exceptionalIdeal (s.map i) (s.center i) ^ m * A = (s.ideal i).comap (s.map i) →
      exceptionalIdeal (s.map i) (s.center i) ^ m * B = (s.ideal i).comap (s.map i) →
      A = B)
    (i : ℕ) (hi : i ≤ s.length) :
    s.toBlowupData.ctrlIdeal I m i = s.ideal i ∧
      s.toBlowupData.bdry E i = s.boundary i := by
  revert hi
  induction i with
  | zero =>
      intro _
      refine ⟨?_, ?_⟩
      · rw [BlowupData.ctrlIdeal_zero]
        exact s.ideal_zero.symm
      · rw [BlowupData.bdry_zero]
        exact s.boundary_zero.symm
  | succ j ih =>
      intro hi
      have hj : j < s.length := hi
      obtain ⟨ih1, ih2⟩ := ih (le_of_lt hj)
      refine ⟨?_, ?_⟩
      · rw [BlowupData.ctrlIdeal_succ, ih1]
        have hex : ∃ B : (s.obj (j + 1)).IdealSheafData,
            exceptionalIdeal (s.map j) (s.center j) ^ m * B =
              (s.ideal j).comap (s.map j) :=
          ⟨s.ideal (j + 1), s.ideal_succ j hj⟩
        exact huniq j hj _ _ (pow_mul_twist _ _ m hex) (s.ideal_succ j hj)
      · rw [BlowupData.bdry_succ, ih2]
        exact (s.boundary_succ j hj).symm

theorem ctrlIdeal_bdry_eq' {k : Type u} [Field k] {X : Scheme.{u}}
    {p : X ⟶ Spec (CommRingCat.of k)} {I : X.IdealSheafData} {m : ℕ}
    {E : List X.IdealSheafData} (s : MarkedBlowupData p I m E)
    (i : ℕ) (hi : i ≤ s.length) :
    s.toBlowupData.ctrlIdeal I m i = s.ideal i ∧
      s.toBlowupData.bdry E i = s.boundary i :=
  s.ctrlIdeal_bdry_eq
    (fun _j hj A B hA hB =>
      s.toBlowupData.eq_of_pow_exceptionalIdeal_mul_eq_mul hj m A B (hA.trans hB.symm))
    i hi

theorem ctrlIdeal_eq_ideal {k : Type u} [Field k] {X : Scheme.{u}}
    {p : X ⟶ Spec (CommRingCat.of k)} {I : X.IdealSheafData} {m : ℕ}
    {E : List X.IdealSheafData} (s : MarkedBlowupData p I m E)
    (i : ℕ) (hi : i ≤ s.length) :
    s.toBlowupData.ctrlIdeal I m i = s.ideal i :=
  (s.ctrlIdeal_bdry_eq' i hi).1

theorem bdry_eq_boundary {k : Type u} [Field k] {X : Scheme.{u}}
    {p : X ⟶ Spec (CommRingCat.of k)} {I : X.IdealSheafData} {m : ℕ}
    {E : List X.IdealSheafData} (s : MarkedBlowupData p I m E)
    (i : ℕ) (hi : i ≤ s.length) :
    s.toBlowupData.bdry E i = s.boundary i :=
  (s.ctrlIdeal_bdry_eq' i hi).2

theorem isMarked_self {k : Type u} [Field k] {X : Scheme.{u}}
    {p : X ⟶ Spec (CommRingCat.of k)} {I : X.IdealSheafData} {m : ℕ}
    {E : List X.IdealSheafData} (s : MarkedBlowupData p I m E) :
    s.toBlowupData.IsMarked p I m E := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro i hi
    refine ⟨s.ideal (i + 1), ?_⟩
    rw [s.ctrlIdeal_eq_ideal i (le_of_lt hi)]
    exact s.ideal_succ i hi
  · intro i hi
    rw [s.ctrlIdeal_eq_ideal i (le_of_lt hi)]
    exact s.center_order i hi
  · intro i hi
    have h := s.center_smooth i hi
    rw [s.proj_eq_toBlowupData_proj i] at h
    exact h
  · intro i hi
    have h := s.markedOrderReductionField1 i hi
    rw [s.proj_eq_toBlowupData_proj i] at h
    rw [s.bdry_eq_boundary i (le_of_lt hi)]
    exact h

theorem ofMarkedSeq_ctrlIdeal {k : Type u} [Field k] {X : Scheme.{u}}
    {p : X ⟶ Spec (CommRingCat.of k)} {I : X.IdealSheafData} {m : ℕ}
    {E : List X.IdealSheafData} (s : MarkedBlowupSeq p I m E)
    (i : ℕ) (hi : i ≤ s.toBlowupSeq.length) :
    (MarkedBlowupData.ofMarkedSeq s).toBlowupData.ctrlIdeal I m i = s.ideal i :=
  (MarkedBlowupData.ofMarkedSeq s).ctrlIdeal_eq_ideal i hi

theorem ofMarkedSeq_bdry {k : Type u} [Field k] {X : Scheme.{u}}
    {p : X ⟶ Spec (CommRingCat.of k)} {I : X.IdealSheafData} {m : ℕ}
    {E : List X.IdealSheafData} (s : MarkedBlowupSeq p I m E)
    (i : ℕ) (hi : i ≤ s.toBlowupSeq.length) :
    (MarkedBlowupData.ofMarkedSeq s).toBlowupData.bdry E i = s.boundary i :=
  (MarkedBlowupData.ofMarkedSeq s).bdry_eq_boundary i hi

theorem ofMarkedSeq_isMarked {k : Type u} [Field k] {X : Scheme.{u}}
    {p : X ⟶ Spec (CommRingCat.of k)} {I : X.IdealSheafData} {m : ℕ}
    {E : List X.IdealSheafData} (s : MarkedBlowupSeq p I m E) :
    (MarkedBlowupData.ofMarkedSeq s).toBlowupData.IsMarked p I m E :=
  (MarkedBlowupData.ofMarkedSeq s).isMarked_self

end MarkedBlowupData

end Hironaka
