import Mathlib
import Gln.AlgebraicGeometry.Resolution.Principalization.Seq.BlowupData
import Gln.AlgebraicGeometry.Resolution.Principalization.Seq.Concat
import Gln.AlgebraicGeometry.Resolution.Principalization.Seq.MarkedSeq
import Gln.AlgebraicGeometry.Resolution.Statement

universe u

open CategoryTheory AlgebraicGeometry

noncomputable section

namespace Hironaka

structure StageData (k : Type u) [Field k] where
  amb : Scheme.{u}
  ideal : amb.IdealSheafData
  boundary : List amb.IdealSheafData
  structMap : amb ⟶ Spec (CommRingCat.of k)
  center : amb.IdealSheafData

private theorem comap_inv_comap {X Y : Scheme.{u}} (e : X ≅ Y) (I : Y.IdealSheafData) :
    (I.comap e.hom).comap e.inv = I := by
  rw [← Scheme.IdealSheafData.comap_comp, e.inv_hom_id]
  simp

namespace StageData

variable {k : Type u} [Field k]

def transport (D : StageData k) {A : Scheme.{u}} (e : A ≅ D.amb) : StageData k where
  amb := A
  ideal := D.ideal.comap e.hom
  boundary := D.boundary.map (fun J => J.comap e.hom)
  structMap := e.hom ≫ D.structMap
  center := D.center.comap e.hom

@[simp]
theorem markedOrderReduction_lemma25 (D : StageData k) {A : Scheme.{u}} (e : A ≅ D.amb) :
    (D.transport e).amb = A := rfl

@[simp]
theorem transport_ideal (D : StageData k) {A : Scheme.{u}} (e : A ≅ D.amb) :
    (D.transport e).ideal = D.ideal.comap e.hom := rfl

@[simp]
theorem transport_boundary (D : StageData k) {A : Scheme.{u}} (e : A ≅ D.amb) :
    (D.transport e).boundary = D.boundary.map (fun J => J.comap e.hom) := rfl

@[simp]
theorem transport_structMap (D : StageData k) {A : Scheme.{u}} (e : A ≅ D.amb) :
    (D.transport e).structMap = e.hom ≫ D.structMap := rfl

@[simp]
theorem transport_center (D : StageData k) {A : Scheme.{u}} (e : A ≅ D.amb) :
    (D.transport e).center = D.center.comap e.hom := rfl

private theorem mk_congr {K : Type u} [Field K] (A : Scheme.{u})
    (I I' : A.IdealSheafData) (B B' : List A.IdealSheafData)
    (f f' : A ⟶ Spec (CommRingCat.of K)) (C C' : A.IdealSheafData)
    (h1 : I = I') (h2 : B = B') (h3 : f = f') (h4 : C = C') :
    (StageData.mk A I B f C : StageData K) = StageData.mk A I' B' f' C' := by
  subst h1
  subst h2
  subst h3
  subst h4
  rfl

theorem transport_refl (D : StageData k) : D.transport (Iso.refl D.amb) = D := by
  obtain ⟨A, I, B, f, C⟩ := D
  have h1 : I.comap (𝟙 A) = I := by simp
  have h2 : B.map (fun J => J.comap (𝟙 A)) = B := by simp
  have h3 : 𝟙 A ≫ f = f := Category.id_comp f
  have h4 : C.comap (𝟙 A) = C := by simp
  exact mk_congr _ _ _ _ _ _ _ _ _ h1 h2 h3 h4

end StageData

def IsoInvariantStage {k : Type u} [Field k] (P : StageData.{u} k → Prop) : Prop :=
  ∀ (D : StageData.{u} k) (A : Scheme.{u}) (e : A ≅ D.amb), P D → P (D.transport e)

namespace MarkedBlowupData

variable {k : Type u} [Field k] {X : Scheme.{u}} {p : X ⟶ Spec (CommRingCat.of k)}
  {I : X.IdealSheafData} {m : ℕ} {E : List X.IdealSheafData}

def stage (s : MarkedBlowupData p I m E) (i : ℕ) : StageData.{u} k where
  amb := s.toBlowupData.obj i
  ideal := s.ideal i
  boundary := s.boundary i
  structMap := s.proj i ≫ p
  center := s.toBlowupData.center i

@[simp]
theorem markedOrderReduction_lemma24 (s : MarkedBlowupData p I m E) (i : ℕ) :
    (s.stage i).amb = s.toBlowupData.obj i := rfl

@[simp]
theorem stage_ideal (s : MarkedBlowupData p I m E) (i : ℕ) :
    (s.stage i).ideal = s.ideal i := rfl

@[simp]
theorem stage_boundary (s : MarkedBlowupData p I m E) (i : ℕ) :
    (s.stage i).boundary = s.boundary i := rfl

@[simp]
theorem stage_structMap (s : MarkedBlowupData p I m E) (i : ℕ) :
    (s.stage i).structMap = s.proj i ≫ p := rfl

@[simp]
theorem stage_center (s : MarkedBlowupData p I m E) (i : ℕ) :
    (s.stage i).center = s.toBlowupData.center i := rfl

private theorem transport_stage_congr {K : Type u} [Field K] {Y : Scheme.{u}}
    {q : Y ⟶ Spec (CommRingCat.of K)} {J : Y.IdealSheafData} {n : ℕ}
    {F : List Y.IdealSheafData} (d : MarkedBlowupData q J n F) {a b : ℕ} (hab : a = b)
    {Z : Scheme.{u}} (h1 : Z = d.toBlowupData.obj a) (h2 : Z = d.toBlowupData.obj b) :
    (d.stage a).transport (eqToIso h1) = (d.stage b).transport (eqToIso h2) := by
  subst hab
  rfl

variable (s : MarkedBlowupData p I m E)
  (t : MarkedBlowupData (s.proj s.toBlowupData.length ≫ p) (s.ideal s.toBlowupData.length) m
    (s.boundary s.toBlowupData.length))

theorem concat_stage_lt (hinv : IsoInvariance.{u}) {i : ℕ} (h : i < s.toBlowupData.length) :
    (s.concat t hinv).stage i =
      (s.stage i).transport (eqToIso (concatData_obj_le s t (le_of_lt h))) := by
  have hle : i ≤ s.toBlowupData.length := le_of_lt h
  have h1 : s.concatIdeal t i =
      (s.ideal i).comap (eqToHom (concatData_obj_le s t hle)) :=
    concatIdeal_le s t hle
  have h2 : s.concatBoundary t i =
      (s.boundary i).map (fun J => J.comap (eqToHom (concatData_obj_le s t hle))) :=
    concatBoundary_le s t hle
  have h3 : s.concatProj t i ≫ p =
      eqToHom (concatData_obj_le s t hle) ≫ (s.proj i ≫ p) := by
    rw [concatProj_le s t hle, Category.assoc]
  have h4 : (s.concatData t).center i =
      (s.toBlowupData.center i).comap (eqToHom (concatData_obj_le s t hle)) :=
    concatData_center_lt s t h
  exact StageData.mk_congr _ _ _ _ _ _ _ _ _ h1 h2 h3 h4

theorem concat_stage_junction (hinv : IsoInvariance.{u}) :
    (s.concat t hinv).stage s.toBlowupData.length =
      ((t.stage 0).transport t.toBlowupData.isoZero.symm).transport
        (eqToIso (concatData_obj_le s t (le_refl s.toBlowupData.length))) := by
  have h1 : s.concatIdeal t s.toBlowupData.length =
      ((t.ideal 0).comap t.toBlowupData.isoZero.inv).comap
        (eqToHom (concatData_obj_le s t (le_refl s.toBlowupData.length))) := by
    rw [concatIdeal_le s t (le_refl s.toBlowupData.length), t.ideal_zero, comap_inv_comap]
  have h2 : s.concatBoundary t s.toBlowupData.length =
      ((t.boundary 0).map (fun J => J.comap t.toBlowupData.isoZero.inv)).map
        (fun J => J.comap (eqToHom (concatData_obj_le s t (le_refl s.toBlowupData.length)))) := by
    rw [concatBoundary_le s t (le_refl s.toBlowupData.length), t.boundary_zero]
    simp only [List.map_map, Function.comp_def, comap_inv_comap]
  have h3 : s.concatProj t s.toBlowupData.length ≫ p =
      eqToHom (concatData_obj_le s t (le_refl s.toBlowupData.length)) ≫
        (t.toBlowupData.isoZero.inv ≫
          (t.proj 0 ≫ (s.proj s.toBlowupData.length ≫ p))) := by
    rw [concatProj_le s t (le_refl s.toBlowupData.length), t.proj_zero]
    simp
  have h4 : (s.concatData t).center s.toBlowupData.length =
      ((t.toBlowupData.center 0).comap t.toBlowupData.isoZero.inv).comap
        (eqToHom (concatData_obj_le s t (le_refl s.toBlowupData.length))) :=
    concatData_center_junction s t
  exact StageData.mk_congr _ _ _ _ _ _ _ _ _ h1 h2 h3 h4

theorem concat_stage_gt (hinv : IsoInvariance.{u}) {i : ℕ} (h : s.toBlowupData.length < i) :
    (s.concat t hinv).stage i =
      (t.stage (i - s.toBlowupData.length)).transport
        (eqToIso (concatData_obj_gt s t h)) := by
  have h1 : s.concatIdeal t i =
      (t.ideal (i - s.toBlowupData.length)).comap (eqToHom (concatData_obj_gt s t h)) :=
    concatIdeal_gt s t h
  have h2 : s.concatBoundary t i =
      (t.boundary (i - s.toBlowupData.length)).map
        (fun J => J.comap (eqToHom (concatData_obj_gt s t h))) :=
    concatBoundary_gt s t h
  have h3 : s.concatProj t i ≫ p =
      eqToHom (concatData_obj_gt s t h) ≫
        (t.proj (i - s.toBlowupData.length) ≫ (s.proj s.toBlowupData.length ≫ p)) := by
    rw [concatProj_gt s t h]
    simp only [Category.assoc]
  have h4 : (s.concatData t).center i =
      (t.toBlowupData.center (i - s.toBlowupData.length)).comap
        (eqToHom (concatData_obj_gt s t h)) :=
    concatData_center_gt s t h
  exact StageData.mk_congr _ _ _ _ _ _ _ _ _ h1 h2 h3 h4

theorem concat_stage_top (hinv : IsoInvariance.{u}) (h : 0 < t.toBlowupData.length) :
    (s.concat t hinv).stage ((s.concat t hinv).toBlowupData.length) =
      (t.stage t.toBlowupData.length).transport
        (eqToIso (concatData_obj_top s t h)) := by
  have hgt : s.toBlowupData.length < s.toBlowupData.length + t.toBlowupData.length := by omega
  have key : (s.concat t hinv).stage (s.toBlowupData.length + t.toBlowupData.length) =
      (t.stage t.toBlowupData.length).transport
        (eqToIso (concatData_obj_top s t h)) := by
    rw [concat_stage_gt s t hinv hgt]
    exact transport_stage_congr t (by omega) _ _
  exact key

theorem concat_stage_of_forall (hinv : IsoInvariance.{u}) (P : StageData.{u} k → Prop)
    (hP : IsoInvariantStage P)
    (hs : ∀ i < s.toBlowupData.length, P (s.stage i))
    (ht : ∀ i < t.toBlowupData.length, P (t.stage i))
    (i : ℕ) (hi : i < (s.concat t hinv).toBlowupData.length) :
    P ((s.concat t hinv).stage i) := by
  have hN : i < s.toBlowupData.length + t.toBlowupData.length := hi
  rcases lt_trichotomy i s.toBlowupData.length with hlt | heq | hgt
  · rw [concat_stage_lt s t hinv hlt]
    exact hP (s.stage i) _ _ (hs i hlt)
  · subst heq
    rw [concat_stage_junction s t hinv]
    exact hP _ _ _ (hP (t.stage 0) _ _ (ht 0 (by omega)))
  · rw [concat_stage_gt s t hinv hgt]
    exact hP (t.stage (i - s.toBlowupData.length)) _ _
      (ht (i - s.toBlowupData.length) (by omega))

end MarkedBlowupData

end Hironaka

end
