import Mathlib
import Gln.AlgebraicGeometry.Resolution.Blowup.BlowupGlobal
import Gln.AlgebraicGeometry.Resolution.Blowup.Transforms
import Gln.AlgebraicGeometry.Resolution.Coordinates.SNC
import Gln.AlgebraicGeometry.Resolution.Derivations.IdealSheafOrder
import Gln.AlgebraicGeometry.Resolution.Principalization.Seq.BlowupData
import Gln.AlgebraicGeometry.Resolution.Principalization.Seq.MarkedSeq
import Gln.AlgebraicGeometry.Resolution.Principalization.Seq.MarkedTriple
import Gln.AlgebraicGeometry.Resolution.Statement

universe u

open CategoryTheory AlgebraicGeometry

noncomputable section

namespace Hironaka

theorem IsBlowup.of_eq {A A' B B' : Scheme.{u}} {π : A ⟶ B} {J : B.IdealSheafData}
    (h : IsBlowup π J) (hA : A = A') (hB : B = B') :
    IsBlowup (eqToHom hA.symm ≫ π ≫ eqToHom hB) (J.comap (eqToHom hB.symm)) := by
  subst hA
  subst hB
  simpa only [eqToHom_refl, Category.id_comp, Category.comp_id,
    AlgebraicGeometry.Scheme.IdealSheafData.comap_id] using h

namespace BlowupData

variable {X : Scheme.{u}}

theorem proj_congr (d : BlowupData X) {n n' : ℕ} (h : n = n') :
    proj d n = eqToHom (congrArg d.obj h) ≫ proj d n' := by
  subst h
  rw [eqToHom_refl, Category.id_comp]

variable (s : BlowupData X) (t : BlowupData (s.obj s.length))

def concatObj (i : ℕ) : Scheme.{u} :=
  if i ≤ s.length then s.obj i else t.obj (i - s.length)

theorem concatObj_le {i : ℕ} (h : i ≤ s.length) : concatObj s t i = s.obj i := if_pos h

theorem concatObj_gt {i : ℕ} (h : s.length < i) :
    concatObj s t i = t.obj (i - s.length) := if_neg (not_le.2 h)

theorem concatObj_zero : concatObj s t 0 = s.obj 0 := concatObj_le s t (Nat.zero_le _)

theorem concatObj_succ_of_lt {i : ℕ} (h : i < s.length) :
    concatObj s t (i + 1) = s.obj (i + 1) :=
  concatObj_le s t (by omega)

theorem concatObj_junction {i : ℕ} (h : i = s.length) : concatObj s t i = s.obj s.length := by
  subst h
  exact concatObj_le s t le_rfl

theorem concatObj_junction_succ {i : ℕ} (h : i = s.length) :
    concatObj s t (i + 1) = t.obj 1 := by
  subst h
  have h2 : s.length + 1 - s.length = 1 := by omega
  rw [concatObj_gt s t (by omega), h2]

theorem concatObj_succ_of_gt {i : ℕ} (h : s.length < i) :
    concatObj s t (i + 1) = t.obj (i - s.length + 1) := by
  have h2 : i + 1 - s.length = i - s.length + 1 := by omega
  rw [concatObj_gt s t (by omega), h2]

def concatMap (i : ℕ) : concatObj s t (i + 1) ⟶ concatObj s t i :=
  if h : i < s.length then
    eqToHom (concatObj_succ_of_lt s t h) ≫ s.map i ≫ eqToHom (concatObj_le s t (le_of_lt h)).symm
  else if h2 : s.length < i then
    eqToHom (concatObj_succ_of_gt s t h2) ≫ t.map (i - s.length) ≫
      eqToHom (concatObj_gt s t h2).symm
  else
    eqToHom (concatObj_junction_succ s t (by omega)) ≫ t.map 0 ≫ t.isoZero.hom ≫
      eqToHom (concatObj_junction s t (by omega)).symm

def concatCenter (i : ℕ) : (concatObj s t i).IdealSheafData :=
  if h : i < s.length then (s.center i).comap (eqToHom (concatObj_le s t (le_of_lt h)))
  else if h2 : s.length < i then (t.center (i - s.length)).comap (eqToHom (concatObj_gt s t h2))
  else ((t.center 0).comap t.isoZero.inv).comap (eqToHom (concatObj_junction s t (by omega)))

theorem concatMap_isBlowup (i : ℕ) (hi : i < s.length + t.length) :
    IsBlowup (concatMap s t i) (concatCenter s t i) := by
  rcases lt_trichotomy i s.length with h | h | h
  · have hmap : concatMap s t i =
        eqToHom (concatObj_succ_of_lt s t h) ≫ s.map i ≫
          eqToHom (concatObj_le s t (le_of_lt h)).symm := dif_pos h
    have descentField1 : concatCenter s t i =
        (s.center i).comap (eqToHom (concatObj_le s t (le_of_lt h))) := dif_pos h
    rw [hmap, descentField1]
    exact IsBlowup.of_eq (s.isBlowup i h) (concatObj_succ_of_lt s t h).symm
      (concatObj_le s t (le_of_lt h)).symm
  · subst h
    have ht : 0 < t.length := by omega
    have hmap : concatMap s t s.length =
        eqToHom (concatObj_junction_succ s t (rfl : s.length = s.length)) ≫ t.map 0 ≫
          t.isoZero.hom ≫
            eqToHom (concatObj_junction s t (rfl : s.length = s.length)).symm :=
      (dif_neg (lt_irrefl s.length)).trans (dif_neg (lt_irrefl s.length))
    have descentField1 : concatCenter s t s.length =
        ((t.center 0).comap t.isoZero.inv).comap
          (eqToHom (concatObj_junction s t (rfl : s.length = s.length))) :=
      (dif_neg (lt_irrefl s.length)).trans (dif_neg (lt_irrefl s.length))
    rw [hmap, descentField1, ← Category.assoc (t.map 0) t.isoZero.hom]
    exact IsBlowup.of_eq (IsBlowup.of_isoBase (t.isBlowup 0 ht) t.isoZero)
      (concatObj_junction_succ s t (rfl : s.length = s.length)).symm
      (concatObj_junction s t (rfl : s.length = s.length)).symm
  · have hlt : i - s.length < t.length := by omega
    have hmap : concatMap s t i =
        eqToHom (concatObj_succ_of_gt s t h) ≫ t.map (i - s.length) ≫
          eqToHom (concatObj_gt s t h).symm :=
      (dif_neg (not_lt.2 (le_of_lt h))).trans (dif_pos h)
    have descentField1 : concatCenter s t i =
        (t.center (i - s.length)).comap (eqToHom (concatObj_gt s t h)) :=
      (dif_neg (not_lt.2 (le_of_lt h))).trans (dif_pos h)
    rw [hmap, descentField1]
    exact IsBlowup.of_eq (t.isBlowup (i - s.length) hlt)
      (concatObj_succ_of_gt s t h).symm (concatObj_gt s t h).symm

def concat : BlowupData X where
  length := s.length + t.length
  obj := concatObj s t
  map := concatMap s t
  isoZero := eqToIso (concatObj_zero s t) ≪≫ s.isoZero
  center := concatCenter s t
  isBlowup := fun i hi => concatMap_isBlowup s t i hi

@[simp]
theorem concat_length : (s.concat t).length = s.length + t.length := rfl

theorem concat_obj_le {i : ℕ} (h : i ≤ s.length) : (s.concat t).obj i = s.obj i :=
  concatObj_le s t h

theorem concat_obj_gt {i : ℕ} (h : s.length < i) :
    (s.concat t).obj i = t.obj (i - s.length) :=
  concatObj_gt s t h

theorem concat_obj_zero : (s.concat t).obj 0 = s.obj 0 := concatObj_zero s t

theorem concat_obj_succ_of_lt {i : ℕ} (h : i < s.length) :
    (s.concat t).obj (i + 1) = s.obj (i + 1) :=
  concatObj_succ_of_lt s t h

theorem concat_obj_succ_of_gt {i : ℕ} (h : s.length < i) :
    (s.concat t).obj (i + 1) = t.obj (i - s.length + 1) :=
  concatObj_succ_of_gt s t h

theorem concat_obj_succ_junction : (s.concat t).obj (s.length + 1) = t.obj 1 :=
  concatObj_junction_succ s t rfl

theorem concat_obj_top (h : 0 < t.length) :
    (s.concat t).obj (s.length + t.length) = t.obj t.length := by
  have h2 : s.length + t.length - s.length = t.length := by omega
  show concatObj s t (s.length + t.length) = t.obj t.length
  rw [concatObj_gt s t (by omega), h2]

theorem concat_isoZero_hom :
    (s.concat t).isoZero.hom = eqToHom (concat_obj_zero s t) ≫ s.isoZero.hom := rfl

theorem concat_map_lt {i : ℕ} (h : i < s.length) :
    (s.concat t).map i =
      eqToHom (concat_obj_succ_of_lt s t h) ≫ s.map i ≫
        eqToHom (concat_obj_le s t (le_of_lt h)).symm := by
  exact dif_pos h

theorem concat_map_gt {i : ℕ} (h : s.length < i) :
    (s.concat t).map i =
      eqToHom (concat_obj_succ_of_gt s t h) ≫ t.map (i - s.length) ≫
        eqToHom (concat_obj_gt s t h).symm := by
  exact (dif_neg (not_lt.2 (le_of_lt h))).trans (dif_pos h)

theorem concat_map_junction :
    (s.concat t).map s.length =
      eqToHom (concat_obj_succ_junction s t) ≫ t.map 0 ≫ t.isoZero.hom ≫
        eqToHom (concat_obj_le s t (le_refl s.length)).symm := by
  exact (dif_neg (lt_irrefl s.length)).trans (dif_neg (lt_irrefl s.length))

theorem concat_center_lt {i : ℕ} (h : i < s.length) :
    (s.concat t).center i = (s.center i).comap (eqToHom (concat_obj_le s t (le_of_lt h))) := by
  exact dif_pos h

theorem concat_center_gt {i : ℕ} (h : s.length < i) :
    (s.concat t).center i =
      (t.center (i - s.length)).comap (eqToHom (concat_obj_gt s t h)) := by
  exact (dif_neg (not_lt.2 (le_of_lt h))).trans (dif_pos h)

theorem concat_center_junction :
    (s.concat t).center s.length =
      ((t.center 0).comap t.isoZero.inv).comap
        (eqToHom (concat_obj_le s t (le_refl s.length))) := by
  exact (dif_neg (lt_irrefl s.length)).trans (dif_neg (lt_irrefl s.length))

theorem concat_proj_le {i : ℕ} (h : i ≤ s.length) :
    proj (s.concat t) i = eqToHom (concat_obj_le s t h) ≫ proj s i := by
  revert h
  induction i with
  | zero =>
    intro _
    rfl
  | succ n ih =>
    intro h
    have hn : n < s.length := h
    rw [proj_succ, ih (le_of_lt hn), concat_map_lt s t hn, proj_succ]
    simp

private theorem map_index_congr {Y : Scheme.{u}} (d : BlowupData Y) {n n' : ℕ} (h : n = n')
    (e1 : d.obj (n + 1) = d.obj (n' + 1)) (e2 : d.obj n' = d.obj n) :
    d.map n = eqToHom e1 ≫ d.map n' ≫ eqToHom e2 := by
  subst h
  simp

private theorem concat_obj_shift {Y : Scheme.{u}} (a : BlowupData Y)
    (b : BlowupData (a.obj a.length)) (i j : ℕ) (h : i = a.length + j + 1) :
    (a.concat b).obj i = b.obj (j + 1) := by
  subst h
  have hgt : a.length < a.length + j + 1 := by omega
  have hsub : a.length + j + 1 - a.length = j + 1 := by omega
  rw [concat_obj_gt a b hgt, hsub]

private theorem concat_map_shift {Y : Scheme.{u}} (a : BlowupData Y)
    (b : BlowupData (a.obj a.length)) (i j : ℕ) (h : i = a.length + j + 1)
    (e1 : (a.concat b).obj (i + 1) = b.obj (j + 1 + 1))
    (e2 : b.obj (j + 1) = (a.concat b).obj i) :
    (a.concat b).map i = eqToHom e1 ≫ b.map (j + 1) ≫ eqToHom e2 := by
  subst h
  have hgt : a.length < a.length + j + 1 := by omega
  have hsub : a.length + j + 1 - a.length = j + 1 := by omega
  rw [concat_map_gt a b hgt, map_index_congr b hsub (by rw [hsub]) (by rw [hsub])]
  simp

private theorem concat_proj_shift {Y : Scheme.{u}} (a : BlowupData Y)
    (b : BlowupData (a.obj a.length)) :
    ∀ (j i : ℕ), i = a.length + j + 1 → ∀ (e : (a.concat b).obj i = b.obj (j + 1)),
      proj (a.concat b) i = eqToHom e ≫ proj b (j + 1) ≫ proj a a.length := by
  intro j
  induction j with
  | zero =>
      intro i hi e
      have hi' : i = a.length + 1 := by omega
      subst hi'
      rw [proj_succ (a.concat b) a.length, concat_map_junction a b,
        concat_proj_le a b le_rfl, proj_succ b 0, proj_zero b]
      simp
  | succ n ih =>
      intro i hi e
      have hi' : i = a.length + n + 1 + 1 := by omega
      subst hi'
      rw [proj_succ (a.concat b) (a.length + n + 1),
        concat_map_shift a b (a.length + n + 1) n rfl
          (concat_obj_shift a b (a.length + n + 1 + 1) (n + 1) (by omega))
          (concat_obj_shift a b (a.length + n + 1) n rfl).symm,
        ih (a.length + n + 1) rfl (concat_obj_shift a b (a.length + n + 1) n rfl),
        proj_succ b (n + 1)]
      simp

theorem concat_proj_gt {i : ℕ} (h : s.length < i) :
    proj (s.concat t) i =
      eqToHom (concat_obj_gt s t h) ≫ proj t (i - s.length) ≫ proj s s.length := by
  obtain ⟨j, rfl⟩ : ∃ j, i = s.length + j + 1 := ⟨i - s.length - 1, by omega⟩
  have hsub : s.length + j + 1 - s.length = j + 1 := by omega
  rw [proj_congr t hsub,
    concat_proj_shift s t j (s.length + j + 1) rfl
      (concat_obj_shift s t (s.length + j + 1) j rfl)]
  simp

end BlowupData

structure IsoInvariance : Prop where
  coSupport_comap : ∀ {X Y : Scheme.{u}} (e : X ≅ Y) (J : Y.IdealSheafData) (n : ℕ),
    coSupport (J.comap e.hom) n = ⇑e.hom.base ⁻¹' coSupport J n
  coordinates_lemma4 : ∀ {k : Type u} [Field k] {X Y : Scheme.{u}}
    (q : Y ⟶ Spec (CommRingCat.of k)) (e : X ≅ Y) (Z : Y.IdealSheafData)
    (F : List Y.IdealSheafData), CoordinatesDef1 q Z F →
      CoordinatesDef1 (e.hom ≫ q) (Z.comap e.hom) (F.map (fun D => D.comap e.hom))
  smooth_comap : ∀ {k : Type u} [Field k] {X Y : Scheme.{u}}
    (q : Y ⟶ Spec (CommRingCat.of k)) (e : X ≅ Y) (Z : Y.IdealSheafData),
    AlgebraicGeometry.Smooth (Z.subschemeι ≫ q) →
      AlgebraicGeometry.Smooth ((Z.comap e.hom).subschemeι ≫ e.hom ≫ q)
  strictTransform_comap : ∀ {X X₁ Y : Scheme.{u}} (π : X₁ ⟶ X) (e : X ≅ Y)
    (Z D : Y.IdealSheafData),
    strictTransform (π ≫ e.hom) Z D = strictTransform π (Z.comap e.hom) (D.comap e.hom)

namespace MarkedBlowupData

variable {k : Type u} [Field k] {X : Scheme.{u}} {p : X ⟶ Spec (CommRingCat.of k)}
  {I : X.IdealSheafData} {m : ℕ} {E : List X.IdealSheafData}

variable (s : MarkedBlowupData p I m E)
  (t : MarkedBlowupData (s.proj s.toBlowupData.length ≫ p) (s.ideal s.toBlowupData.length) m
    (s.boundary s.toBlowupData.length))

def concatData : BlowupData X := s.toBlowupData.concat t.toBlowupData

@[simp]
theorem concatData_length :
    (s.concatData t).length = s.toBlowupData.length + t.toBlowupData.length := rfl

theorem concatData_obj_le {i : ℕ} (h : i ≤ s.toBlowupData.length) :
    (s.concatData t).obj i = s.toBlowupData.obj i :=
  BlowupData.concat_obj_le s.toBlowupData t.toBlowupData h

theorem concatData_obj_gt {i : ℕ} (h : s.toBlowupData.length < i) :
    (s.concatData t).obj i = t.toBlowupData.obj (i - s.toBlowupData.length) :=
  BlowupData.concat_obj_gt s.toBlowupData t.toBlowupData h

theorem concatData_obj_zero : (s.concatData t).obj 0 = s.toBlowupData.obj 0 :=
  BlowupData.concat_obj_zero s.toBlowupData t.toBlowupData

theorem concatData_obj_succ_of_lt {i : ℕ} (h : i < s.toBlowupData.length) :
    (s.concatData t).obj (i + 1) = s.toBlowupData.obj (i + 1) :=
  BlowupData.concat_obj_succ_of_lt s.toBlowupData t.toBlowupData h

theorem concatData_obj_succ_of_gt {i : ℕ} (h : s.toBlowupData.length < i) :
    (s.concatData t).obj (i + 1) =
      t.toBlowupData.obj (i - s.toBlowupData.length + 1) :=
  BlowupData.concat_obj_succ_of_gt s.toBlowupData t.toBlowupData h

theorem concatData_obj_succ_junction :
    (s.concatData t).obj (s.toBlowupData.length + 1) = t.toBlowupData.obj 1 :=
  BlowupData.concat_obj_succ_junction s.toBlowupData t.toBlowupData

theorem concatData_obj_top (h : 0 < t.toBlowupData.length) :
    (s.concatData t).obj (s.toBlowupData.length + t.toBlowupData.length) =
      t.toBlowupData.obj t.toBlowupData.length :=
  BlowupData.concat_obj_top s.toBlowupData t.toBlowupData h

theorem concatData_isoZero_hom :
    (s.concatData t).isoZero.hom =
      eqToHom (concatData_obj_zero s t) ≫ s.toBlowupData.isoZero.hom := rfl

theorem concatData_map_lt {i : ℕ} (h : i < s.toBlowupData.length) :
    (s.concatData t).map i =
      eqToHom (concatData_obj_succ_of_lt s t h) ≫ s.toBlowupData.map i ≫
        eqToHom (concatData_obj_le s t (le_of_lt h)).symm :=
  BlowupData.concat_map_lt s.toBlowupData t.toBlowupData h

theorem concatData_map_gt {i : ℕ} (h : s.toBlowupData.length < i) :
    (s.concatData t).map i =
      eqToHom (concatData_obj_succ_of_gt s t h) ≫
        t.toBlowupData.map (i - s.toBlowupData.length) ≫
        eqToHom (concatData_obj_gt s t h).symm :=
  BlowupData.concat_map_gt s.toBlowupData t.toBlowupData h

theorem concatData_map_junction :
    (s.concatData t).map s.toBlowupData.length =
      eqToHom (concatData_obj_succ_junction s t) ≫ t.toBlowupData.map 0 ≫
        t.toBlowupData.isoZero.hom ≫
        eqToHom (concatData_obj_le s t (le_refl s.toBlowupData.length)).symm :=
  BlowupData.concat_map_junction s.toBlowupData t.toBlowupData

theorem concatData_center_lt {i : ℕ} (h : i < s.toBlowupData.length) :
    (s.concatData t).center i =
      (s.toBlowupData.center i).comap (eqToHom (concatData_obj_le s t (le_of_lt h))) :=
  BlowupData.concat_center_lt s.toBlowupData t.toBlowupData h

theorem concatData_center_gt {i : ℕ} (h : s.toBlowupData.length < i) :
    (s.concatData t).center i =
      (t.toBlowupData.center (i - s.toBlowupData.length)).comap
        (eqToHom (concatData_obj_gt s t h)) :=
  BlowupData.concat_center_gt s.toBlowupData t.toBlowupData h

theorem concatData_center_junction :
    (s.concatData t).center s.toBlowupData.length =
      ((t.toBlowupData.center 0).comap t.toBlowupData.isoZero.inv).comap
        (eqToHom (concatData_obj_le s t (le_refl s.toBlowupData.length))) :=
  BlowupData.concat_center_junction s.toBlowupData t.toBlowupData

def concatProj (i : ℕ) : (s.concatData t).obj i ⟶ X :=
  if h : i ≤ s.toBlowupData.length then
    eqToHom (concatData_obj_le s t h) ≫ s.proj i
  else
    eqToHom (concatData_obj_gt s t (not_le.1 h)) ≫ t.proj (i - s.toBlowupData.length) ≫
      s.proj s.toBlowupData.length

theorem concatProj_le {i : ℕ} (h : i ≤ s.toBlowupData.length) :
    s.concatProj t i = eqToHom (concatData_obj_le s t h) ≫ s.proj i :=
  dif_pos h

theorem concatProj_gt {i : ℕ} (h : s.toBlowupData.length < i) :
    s.concatProj t i =
      eqToHom (concatData_obj_gt s t h) ≫ t.proj (i - s.toBlowupData.length) ≫
        s.proj s.toBlowupData.length :=
  dif_neg (not_le.2 h)

def concatIdeal (i : ℕ) : ((s.concatData t).obj i).IdealSheafData :=
  if h : i ≤ s.toBlowupData.length then
    (s.ideal i).comap (eqToHom (concatData_obj_le s t h))
  else
    (t.ideal (i - s.toBlowupData.length)).comap (eqToHom (concatData_obj_gt s t (not_le.1 h)))

theorem concatIdeal_le {i : ℕ} (h : i ≤ s.toBlowupData.length) :
    s.concatIdeal t i = (s.ideal i).comap (eqToHom (concatData_obj_le s t h)) :=
  dif_pos h

theorem concatIdeal_gt {i : ℕ} (h : s.toBlowupData.length < i) :
    s.concatIdeal t i =
      (t.ideal (i - s.toBlowupData.length)).comap (eqToHom (concatData_obj_gt s t h)) :=
  dif_neg (not_le.2 h)

private theorem comap_eqToHom_congr {A : Scheme.{u}} (F : ℕ → Scheme.{u})
    (G : ∀ n : ℕ, (F n).IdealSheafData) {i j : ℕ} (hij : i = j)
    (hi : A = F i) (hj : A = F j) :
    (G i).comap (eqToHom hi) = (G j).comap (eqToHom hj) := by
  subst hij
  rfl

theorem concatIdeal_succ_junction :
    s.concatIdeal t (s.toBlowupData.length + 1) =
      (t.ideal 1).comap (eqToHom (concatData_obj_succ_junction s t)) := by
  have hlt : s.toBlowupData.length < s.toBlowupData.length + 1 := Nat.lt_succ_self _
  refine (concatIdeal_gt s t hlt).trans ?_
  exact comap_eqToHom_congr (fun n => t.toBlowupData.obj n)
    (fun n => t.ideal n) (by omega) (concatData_obj_gt s t hlt)
    (concatData_obj_succ_junction s t)

def concatBoundary (i : ℕ) : List ((s.concatData t).obj i).IdealSheafData :=
  if h : i ≤ s.toBlowupData.length then
    (s.boundary i).map (fun D => D.comap (eqToHom (concatData_obj_le s t h)))
  else
    (t.boundary (i - s.toBlowupData.length)).map
      (fun D => D.comap (eqToHom (concatData_obj_gt s t (not_le.1 h))))

theorem concatBoundary_le {i : ℕ} (h : i ≤ s.toBlowupData.length) :
    s.concatBoundary t i =
      (s.boundary i).map (fun D => D.comap (eqToHom (concatData_obj_le s t h))) :=
  dif_pos h

theorem concatBoundary_gt {i : ℕ} (h : s.toBlowupData.length < i) :
    s.concatBoundary t i =
      (t.boundary (i - s.toBlowupData.length)).map
        (fun D => D.comap (eqToHom (concatData_obj_gt s t h))) :=
  dif_neg (not_le.2 h)

private theorem map_comap_eqToHom_congr {A : Scheme.{u}}
    {F : ℕ → Scheme.{u}} (B : ∀ n : ℕ, List (F n).IdealSheafData) (i j : ℕ) (hij : i = j)
    (e : A = F i) (e' : A = F j) :
    (B i).map (fun D => D.comap (eqToHom e)) = (B j).map (fun D => D.comap (eqToHom e')) := by
  subst hij
  rfl

theorem concatBoundary_succ_junction :
    s.concatBoundary t (s.toBlowupData.length + 1) =
      (t.boundary 1).map (fun D => D.comap (eqToHom (concatData_obj_succ_junction s t))) := by
  have hlt : s.toBlowupData.length < s.toBlowupData.length + 1 := Nat.lt_succ_self _
  refine (concatBoundary_gt s t hlt).trans ?_
  exact map_comap_eqToHom_congr
    (A := (s.concatData t).obj (s.toBlowupData.length + 1))
    (F := fun n => t.toBlowupData.obj n) (fun n => t.boundary n)
    (s.toBlowupData.length + 1 - s.toBlowupData.length) 1 (by omega)
    (concatData_obj_gt s t hlt) (concatData_obj_succ_junction s t)

theorem concatProj_zero : s.concatProj t 0 = (s.concatData t).isoZero.hom := by
  rw [concatProj_le s t (Nat.zero_le _), concatData_isoZero_hom, s.proj_zero]

private theorem proj_index_congr (d : MarkedBlowupData p I m E) {i j : ℕ} (h : i = j) :
    d.proj i = eqToHom (congrArg d.toBlowupData.obj h) ≫ d.proj j := by
  subst h
  simp

theorem concatProj_succ (i : ℕ) :
    s.concatProj t (i + 1) = (s.concatData t).map i ≫ s.concatProj t i := by
  rcases lt_trichotomy i s.toBlowupData.length with h | h | h
  · have h1 : i + 1 ≤ s.toBlowupData.length := by omega
    rw [concatProj_le s t h1, concatData_map_lt s t h, concatProj_le s t (le_of_lt h),
      s.proj_succ i]
    simp
  · subst h
    have hlt : s.toBlowupData.length < s.toBlowupData.length + 1 := by omega
    have hsub : s.toBlowupData.length + 1 - s.toBlowupData.length = 1 := by omega
    have hp1 : t.proj 1 = t.toBlowupData.map 0 ≫ t.proj 0 := t.proj_succ 0
    rw [concatProj_gt s t hlt, concatData_map_junction s t,
      concatProj_le s t (le_refl s.toBlowupData.length),
      proj_index_congr t hsub, hp1, t.proj_zero]
    simp
  · have h1 : s.toBlowupData.length < i + 1 := by omega
    have hsub : i + 1 - s.toBlowupData.length = (i - s.toBlowupData.length) + 1 := by omega
    have hp1 : t.proj (i - s.toBlowupData.length + 1) =
        t.toBlowupData.map (i - s.toBlowupData.length) ≫ t.proj (i - s.toBlowupData.length) :=
      t.proj_succ _
    rw [concatProj_gt s t h1, concatData_map_gt s t h, concatProj_gt s t h,
      proj_index_congr t hsub, hp1]
    simp

theorem concatIdeal_zero : s.concatIdeal t 0 = I.comap (s.concatData t).isoZero.hom := by
  rw [concatIdeal_le s t (Nat.zero_le _), s.ideal_zero, concatData_isoZero_hom]
  exact (AlgebraicGeometry.Scheme.IdealSheafData.comap_comp ..).symm

private theorem map_comap_eqToHom_comp {A B C : Scheme.{u}} (h : A = B) (g : B ⟶ C)
    (L : List C.IdealSheafData) :
    (L.map (fun D => D.comap g)).map (fun D => D.comap (eqToHom h)) =
      L.map (fun D => D.comap (eqToHom h ≫ g)) := by
  subst h
  simp [AlgebraicGeometry.Scheme.IdealSheafData.comap_id]

theorem concatBoundary_zero :
    s.concatBoundary t 0 = E.map (fun D => D.comap (s.concatData t).isoZero.hom) := by
  rw [concatBoundary_le s t (Nat.zero_le _), concatData_isoZero_hom, s.boundary_zero]
  exact map_comap_eqToHom_comp (concatData_obj_le s t (Nat.zero_le _))
    s.toBlowupData.isoZero.hom E

theorem concat_center_order_aux (hinv : IsoInvariance.{u}) (i : ℕ)
    (hi : i < (s.concatData t).length) :
    (((s.concatData t).center i).support : Set ↥((s.concatData t).obj i)) ⊆
      coSupport (s.concatIdeal t i) m := by
  have hi' : i < s.toBlowupData.length + t.toBlowupData.length := hi
  have hcomp : ∀ (V W T : Scheme.{u}) (f : V ⟶ W) (g : W ⟶ T) (J : T.IdealSheafData),
      J.comap (f ≫ g) = (J.comap g).comap f := by
    intro V W T f g J
    simp only [AlgebraicGeometry.Scheme.IdealSheafData.comap_comp]
  have key : ∀ (A B : Scheme.{u}) (hAB : A = B) (C K : B.IdealSheafData),
      ((C.support : Set ↥B) ⊆ coSupport K m) →
      (((C.comap (eqToHom hAB)).support : Set ↥A) ⊆ coSupport (K.comap (eqToHom hAB)) m) := by
    intro A B hAB C K h
    subst hAB
    simpa only [eqToHom_refl, AlgebraicGeometry.Scheme.IdealSheafData.comap_id] using h
  have keyIso : ∀ (A B : Scheme.{u}) (e : A ≅ B) (C : A.IdealSheafData) (K : B.IdealSheafData),
      ((C.support : Set ↥A) ⊆ coSupport (K.comap e.hom) m) →
      (((C.comap e.inv).support : Set ↥B) ⊆ coSupport K m) := by
    intro A B e C K h
    have hK : (K.comap e.hom).comap e.inv = K := by
      rw [← hcomp, e.inv_hom_id, AlgebraicGeometry.Scheme.IdealSheafData.comap_id]
    have h2 : coSupport ((K.comap e.hom).comap e.inv) m
        = ⇑e.inv.base ⁻¹' coSupport (K.comap e.hom) m :=
      hinv.coSupport_comap e.symm (K.comap e.hom) m
    rw [hK] at h2
    have hsupp : ((C.comap e.inv).support : Set ↥B) = ⇑e.inv.base ⁻¹' (C.support : Set ↥A) := by
      simp [AlgebraicGeometry.Scheme.IdealSheafData.support_comap]
    rw [hsupp, h2]
    exact Set.preimage_mono h
  rcases lt_trichotomy i s.toBlowupData.length with h | h | h
  · rw [concatData_center_lt s t h, concatIdeal_le s t (le_of_lt h)]
    exact key _ _ (concatData_obj_le s t (le_of_lt h)) (s.toBlowupData.center i) (s.ideal i)
      (s.center_order i h)
  · subst h
    have ht0 : 0 < t.toBlowupData.length := by omega
    have hb := t.center_order 0 ht0
    rw [t.ideal_zero] at hb
    have hbase := keyIso _ _ t.toBlowupData.isoZero (t.toBlowupData.center 0)
      (s.ideal s.toBlowupData.length) hb
    rw [concatData_center_junction s t,
      concatIdeal_le s t (le_refl s.toBlowupData.length)]
    exact key _ _ (concatData_obj_le s t (le_refl s.toBlowupData.length))
      ((t.toBlowupData.center 0).comap t.toBlowupData.isoZero.inv)
      (s.ideal s.toBlowupData.length) hbase
  · have hsub : i - s.toBlowupData.length < t.toBlowupData.length := by omega
    rw [concatData_center_gt s t h, concatIdeal_gt s t h]
    exact key _ _ (concatData_obj_gt s t h)
      (t.toBlowupData.center (i - s.toBlowupData.length))
      (t.ideal (i - s.toBlowupData.length))
      (t.center_order (i - s.toBlowupData.length) hsub)

private theorem concat_center_smooth_aux (hinv : IsoInvariance.{u}) (i : ℕ)
    (hi : i < (s.concatData t).length) :
    AlgebraicGeometry.Smooth
      (((s.concatData t).center i).subschemeι ≫ s.concatProj t i ≫ p) := by
  have hi' : i < s.toBlowupData.length + t.toBlowupData.length := hi
  rcases lt_trichotomy i s.toBlowupData.length with h | h | h
  · rw [concatProj_le s t (le_of_lt h), concatData_center_lt s t h]
    have hA := hinv.smooth_comap (s.proj i ≫ p)
      (eqToIso (concatData_obj_le s t (le_of_lt h))) (s.toBlowupData.center i)
      (s.center_smooth i h)
    simpa only [eqToIso.hom, Category.assoc] using hA
  · subst h
    have ht0 : 0 < t.toBlowupData.length := by omega
    have hsm := t.center_smooth 0 ht0
    rw [t.proj_zero] at hsm
    have hT := hinv.smooth_comap
      (t.toBlowupData.isoZero.hom ≫ s.proj s.toBlowupData.length ≫ p)
      t.toBlowupData.isoZero.symm (t.toBlowupData.center 0) hsm
    simp only [Iso.symm_hom, Iso.inv_hom_id_assoc] at hT
    rw [concatProj_le s t (le_refl s.toBlowupData.length), concatData_center_junction s t]
    have hB := hinv.smooth_comap (s.proj s.toBlowupData.length ≫ p)
      (eqToIso (concatData_obj_le s t (le_refl s.toBlowupData.length)))
      ((t.toBlowupData.center 0).comap t.toBlowupData.isoZero.inv) hT
    simpa only [eqToIso.hom, Category.assoc] using hB
  · rw [concatProj_gt s t h, concatData_center_gt s t h]
    have hC := hinv.smooth_comap
      (t.proj (i - s.toBlowupData.length) ≫ s.proj s.toBlowupData.length ≫ p)
      (eqToIso (concatData_obj_gt s t h))
      (t.toBlowupData.center (i - s.toBlowupData.length))
      (t.center_smooth (i - s.toBlowupData.length) (by omega))
    simpa only [eqToIso.hom, Category.assoc] using hC

private theorem comap_comap_hom_inv {A B : Scheme.{u}} (e : A ≅ B)
    (D : B.IdealSheafData) : (D.comap e.hom).comap e.inv = D := by
  rw [← AlgebraicGeometry.Scheme.IdealSheafData.comap_comp, e.inv_hom_id,
    AlgebraicGeometry.Scheme.IdealSheafData.comap_id]

private theorem map_comap_comap_hom_inv {A B : Scheme.{u}} (e : A ≅ B)
    (F : List B.IdealSheafData) :
    ((F.map fun D => D.comap e.hom).map fun D => D.comap e.inv) = F := by
  induction F with
  | nil => rfl
  | cons D L ih => simp only [List.map_cons, ih, comap_comap_hom_inv]

private theorem seq_lemma3 {K : Type u} [Field K] {A B : Scheme.{u}}
    (h : A = B) (q : B ⟶ Spec (CommRingCat.of K)) (Z : B.IdealSheafData)
    (F : List B.IdealSheafData) (hZ : CoordinatesDef1 q Z F) :
    CoordinatesDef1 (eqToHom h ≫ q) (Z.comap (eqToHom h))
      (F.map fun D => D.comap (eqToHom h)) := by
  subst h
  simpa [AlgebraicGeometry.Scheme.IdealSheafData.comap_id] using hZ

private theorem seq_lemma4 {K : Type u} [Field K] {A B : Scheme.{u}}
    (hinv : IsoInvariance.{u}) (e : A ≅ B) (q : B ⟶ Spec (CommRingCat.of K))
    (Z : A.IdealSheafData) (F : List B.IdealSheafData)
    (hZ : CoordinatesDef1 (e.hom ≫ q) Z (F.map fun D => D.comap e.hom)) :
    CoordinatesDef1 q (Z.comap e.inv) F := by
  have h2 := hinv.coordinates_lemma4 (e.hom ≫ q) e.symm Z (F.map fun D => D.comap e.hom) hZ
  rw [Iso.symm_hom, Iso.inv_hom_id_assoc, map_comap_comap_hom_inv e F] at h2
  exact h2

private theorem seq_lemma1 (hinv : IsoInvariance.{u}) (i : ℕ)
    (hi : i < (s.concatData t).length) :
    CoordinatesDef1 (s.concatProj t i ≫ p) ((s.concatData t).center i)
      (s.concatBoundary t i) := by
  have hlen : i < s.toBlowupData.length + t.toBlowupData.length := hi
  rcases lt_trichotomy i s.toBlowupData.length with h | h | h
  · rw [concatProj_le s t (le_of_lt h), concatData_center_lt s t h,
      concatBoundary_le s t (le_of_lt h)]
    simp only [Category.assoc]
    exact seq_lemma3 (concatData_obj_le s t (le_of_lt h)) (s.proj i ≫ p)
      (s.toBlowupData.center i) (s.boundary i) (s.markedOrderReductionField1 i h)
  · subst h
    have ht : 0 < t.toBlowupData.length := by omega
    have H0 := t.markedOrderReductionField1 0 ht
    rw [t.proj_zero, t.boundary_zero] at H0
    have H1 := seq_lemma4 hinv t.toBlowupData.isoZero
      (s.proj s.toBlowupData.length ≫ p) (t.toBlowupData.center 0)
      (s.boundary s.toBlowupData.length) H0
    rw [concatProj_le s t (le_refl s.toBlowupData.length), concatData_center_junction s t,
      concatBoundary_le s t (le_refl s.toBlowupData.length)]
    simp only [Category.assoc]
    exact seq_lemma3
      (concatData_obj_le s t (le_refl s.toBlowupData.length))
      (s.proj s.toBlowupData.length ≫ p)
      ((t.toBlowupData.center 0).comap t.toBlowupData.isoZero.inv)
      (s.boundary s.toBlowupData.length) H1
  · have hsub : i - s.toBlowupData.length < t.toBlowupData.length := by omega
    rw [concatProj_gt s t h, concatData_center_gt s t h, concatBoundary_gt s t h]
    simp only [Category.assoc]
    exact seq_lemma3 (concatData_obj_gt s t h)
      (t.proj (i - s.toBlowupData.length) ≫ s.proj s.toBlowupData.length ≫ p)
      (t.toBlowupData.center (i - s.toBlowupData.length))
      (t.boundary (i - s.toBlowupData.length))
      (t.markedOrderReductionField1 (i - s.toBlowupData.length) hsub)

private theorem comap_comap_inv_hom {A B : Scheme.{u}} (e : A ≅ B) (D : A.IdealSheafData) :
    (D.comap e.inv).comap e.hom = D := by
  rw [← AlgebraicGeometry.Scheme.IdealSheafData.comap_comp, e.hom_inv_id,
    AlgebraicGeometry.Scheme.IdealSheafData.comap_id]

private theorem exceptionalIdeal_pow_mul_comap_eqToHom {A A' B B' : Scheme.{u}} (eA : A = A')
    (eB : B = B') (g : A' ⟶ B') (Z J : B'.IdealSheafData) (J' : A'.IdealSheafData) (n : ℕ)
    (h : exceptionalIdeal g Z ^ n * J' = J.comap g) :
    exceptionalIdeal (eqToHom eA ≫ g ≫ eqToHom eB.symm) (Z.comap (eqToHom eB)) ^ n *
        J'.comap (eqToHom eA) =
      (J.comap (eqToHom eB)).comap (eqToHom eA ≫ g ≫ eqToHom eB.symm) := by
  subst eA
  subst eB
  simp only [eqToHom_refl, Category.id_comp, Category.comp_id,
    AlgebraicGeometry.Scheme.IdealSheafData.comap_id]
  exact h

theorem concat_ideal_succ_aux (_hinv : IsoInvariance.{u}) (i : ℕ)
    (hi : i < (s.concatData t).length) :
    exceptionalIdeal ((s.concatData t).map i) ((s.concatData t).center i) ^ m *
        s.concatIdeal t (i + 1) =
      (s.concatIdeal t i).comap ((s.concatData t).map i) := by
  have hi' : i < s.toBlowupData.length + t.toBlowupData.length := hi
  rcases lt_trichotomy i s.toBlowupData.length with h | h | h
  · have h1 : i + 1 ≤ s.toBlowupData.length := h
    rw [concatData_map_lt s t h, concatData_center_lt s t h, concatIdeal_le s t h1,
      concatIdeal_le s t (le_of_lt h)]
    exact exceptionalIdeal_pow_mul_comap_eqToHom (concatData_obj_succ_of_lt s t h)
      (concatData_obj_le s t (le_of_lt h)) (s.toBlowupData.map i) (s.toBlowupData.center i)
      (s.ideal i) (s.ideal (i + 1)) m (s.ideal_succ i h)
  · subst h
    have ht0 : 0 < t.toBlowupData.length := by omega
    have hcore : exceptionalIdeal (t.toBlowupData.map 0 ≫ t.toBlowupData.isoZero.hom)
        ((t.toBlowupData.center 0).comap t.toBlowupData.isoZero.inv) ^ m * t.ideal 1 =
        (s.ideal s.toBlowupData.length).comap
          (t.toBlowupData.map 0 ≫ t.toBlowupData.isoZero.hom) := by
      rw [exceptionalIdeal_eq,
        AlgebraicGeometry.Scheme.IdealSheafData.comap_comp,
        AlgebraicGeometry.Scheme.IdealSheafData.comap_comp,
        comap_comap_inv_hom t.toBlowupData.isoZero (t.toBlowupData.center 0),
        ← t.ideal_zero]
      simpa only [exceptionalIdeal_eq, zero_add] using t.ideal_succ 0 ht0
    rw [concatData_map_junction s t, concatData_center_junction s t,
      concatIdeal_succ_junction s t, concatIdeal_le s t (le_refl s.toBlowupData.length),
      ← Category.assoc (t.toBlowupData.map 0) t.toBlowupData.isoZero.hom]
    exact exceptionalIdeal_pow_mul_comap_eqToHom (concatData_obj_succ_junction s t)
      (concatData_obj_le s t (le_refl s.toBlowupData.length))
      (t.toBlowupData.map 0 ≫ t.toBlowupData.isoZero.hom)
      ((t.toBlowupData.center 0).comap t.toBlowupData.isoZero.inv)
      (s.ideal s.toBlowupData.length) (t.ideal 1) m hcore
  · have h1 : s.toBlowupData.length < i + 1 := by omega
    have hsub : i - s.toBlowupData.length < t.toBlowupData.length := by omega
    have hidx : s.concatIdeal t (i + 1) =
        (t.ideal (i - s.toBlowupData.length + 1)).comap
          (eqToHom (concatData_obj_succ_of_gt s t h)) := by
      rw [concatIdeal_gt s t h1]
      exact comap_eqToHom_congr (fun n => t.toBlowupData.obj n)
        (fun n => t.ideal n) (by omega) (concatData_obj_gt s t h1)
        (concatData_obj_succ_of_gt s t h)
    rw [concatData_map_gt s t h, concatData_center_gt s t h, hidx, concatIdeal_gt s t h]
    exact exceptionalIdeal_pow_mul_comap_eqToHom (concatData_obj_succ_of_gt s t h)
      (concatData_obj_gt s t h)
      (t.toBlowupData.map (i - s.toBlowupData.length))
      (t.toBlowupData.center (i - s.toBlowupData.length))
      (t.ideal (i - s.toBlowupData.length))
      (t.ideal (i - s.toBlowupData.length + 1)) m
      (t.ideal_succ (i - s.toBlowupData.length) hsub)

private theorem map_strictTransform_comap_eqToHom {A A' B B' : Scheme.{u}}
    (hA : A = A') (hB : B = B') (f : A' ⟶ B') (Z : B'.IdealSheafData)
    (Lst : List B'.IdealSheafData) (Lst1 : List A'.IdealSheafData)
    (hL : Lst1 = Lst.map (strictTransform f Z) ++ [exceptionalIdeal f Z]) :
    Lst1.map (fun D => D.comap (eqToHom hA)) =
      (Lst.map (fun D => D.comap (eqToHom hB))).map
          (strictTransform (eqToHom hA ≫ f ≫ eqToHom hB.symm) (Z.comap (eqToHom hB))) ++
        [exceptionalIdeal (eqToHom hA ≫ f ≫ eqToHom hB.symm) (Z.comap (eqToHom hB))] := by
  subst hA
  subst hB
  subst hL
  simp [AlgebraicGeometry.Scheme.IdealSheafData.comap_id]

private theorem boundary_succ_transport_iso (hinv : IsoInvariance.{u}) {A B C : Scheme.{u}}
    (f : A ⟶ B) (e : B ≅ C) (Z : B.IdealSheafData) (Lst : List C.IdealSheafData)
    (Lst1 : List A.IdealSheafData)
    (hL1 : Lst1 = (Lst.map (fun D => D.comap e.hom)).map (strictTransform f Z) ++
      [exceptionalIdeal f Z]) :
    Lst1 = Lst.map (strictTransform (f ≫ e.hom) (Z.comap e.inv)) ++
      [exceptionalIdeal (f ≫ e.hom) (Z.comap e.inv)] := by
  have hZ : (Z.comap e.inv).comap e.hom = Z := by
    rw [← AlgebraicGeometry.Scheme.IdealSheafData.comap_comp, e.hom_inv_id,
      AlgebraicGeometry.Scheme.IdealSheafData.comap_id]
  have hfun : (strictTransform f Z) ∘ (fun D : C.IdealSheafData => D.comap e.hom) =
      strictTransform (f ≫ e.hom) (Z.comap e.inv) := by
    funext D
    show strictTransform f Z (D.comap e.hom) =
      strictTransform (f ≫ e.hom) (Z.comap e.inv) D
    rw [hinv.strictTransform_comap f e (Z.comap e.inv) D, hZ]
  have hexc : exceptionalIdeal (f ≫ e.hom) (Z.comap e.inv) = exceptionalIdeal f Z := by
    rw [exceptionalIdeal_eq, exceptionalIdeal_eq,
      AlgebraicGeometry.Scheme.IdealSheafData.comap_comp, hZ]
  rw [hL1, List.map_map, hfun, hexc]

private theorem concat_boundary_succ_aux (hinv : IsoInvariance.{u}) (i : ℕ)
    (hi : i < (s.concatData t).length) :
    s.concatBoundary t (i + 1) =
      (s.concatBoundary t i).map
          (strictTransform ((s.concatData t).map i) ((s.concatData t).center i)) ++
        [exceptionalIdeal ((s.concatData t).map i) ((s.concatData t).center i)] := by
  have hi' : i < s.toBlowupData.length + t.toBlowupData.length := hi
  rcases lt_trichotomy i s.toBlowupData.length with h | h | h
  · have h1 : i + 1 ≤ s.toBlowupData.length := by omega
    rw [concatBoundary_le s t h1, concatBoundary_le s t (le_of_lt h),
      concatData_map_lt s t h, concatData_center_lt s t h]
    exact map_strictTransform_comap_eqToHom (concatData_obj_succ_of_lt s t h)
      (concatData_obj_le s t (le_of_lt h)) (s.toBlowupData.map i) (s.toBlowupData.center i)
      (s.boundary i) (s.boundary (i + 1)) (s.boundary_succ i h)
  · subst h
    have ht0 : 0 < t.toBlowupData.length := by omega
    have hbs : t.boundary 1 =
        (t.boundary 0).map
            (strictTransform (t.toBlowupData.map 0) (t.toBlowupData.center 0)) ++
          [exceptionalIdeal (t.toBlowupData.map 0) (t.toBlowupData.center 0)] :=
      t.boundary_succ 0 ht0
    have hL1 : t.boundary 1 =
        ((s.boundary s.toBlowupData.length).map
            (fun D => D.comap t.toBlowupData.isoZero.hom)).map
            (strictTransform (t.toBlowupData.map 0) (t.toBlowupData.center 0)) ++
          [exceptionalIdeal (t.toBlowupData.map 0) (t.toBlowupData.center 0)] := by
      rw [hbs, t.boundary_zero]
    have hb1 := boundary_succ_transport_iso hinv (t.toBlowupData.map 0) t.toBlowupData.isoZero
      (t.toBlowupData.center 0) (s.boundary s.toBlowupData.length) (t.boundary 1) hL1
    rw [concatBoundary_succ_junction s t,
      concatBoundary_le s t (le_refl s.toBlowupData.length),
      concatData_map_junction s t, concatData_center_junction s t,
      ← Category.assoc (t.toBlowupData.map 0) t.toBlowupData.isoZero.hom]
    exact map_strictTransform_comap_eqToHom (concatData_obj_succ_junction s t)
      (concatData_obj_le s t (le_refl s.toBlowupData.length))
      (t.toBlowupData.map 0 ≫ t.toBlowupData.isoZero.hom)
      ((t.toBlowupData.center 0).comap t.toBlowupData.isoZero.inv)
      (s.boundary s.toBlowupData.length) (t.boundary 1) hb1
  · have hlt : i - s.toBlowupData.length < t.toBlowupData.length := by omega
    have hsucc : s.toBlowupData.length < i + 1 := by omega
    have hidx : i + 1 - s.toBlowupData.length = i - s.toBlowupData.length + 1 := by omega
    rw [concatBoundary_gt s t hsucc, concatBoundary_gt s t h,
      concatData_map_gt s t h, concatData_center_gt s t h,
      map_comap_eqToHom_congr (A := (s.concatData t).obj (i + 1))
        (F := t.toBlowupData.obj) t.boundary
        (i + 1 - s.toBlowupData.length) (i - s.toBlowupData.length + 1) hidx
        (concatData_obj_gt s t hsucc) (concatData_obj_succ_of_gt s t h)]
    exact map_strictTransform_comap_eqToHom (concatData_obj_succ_of_gt s t h)
      (concatData_obj_gt s t h) (t.toBlowupData.map (i - s.toBlowupData.length))
      (t.toBlowupData.center (i - s.toBlowupData.length))
      (t.boundary (i - s.toBlowupData.length))
      (t.boundary (i - s.toBlowupData.length + 1))
      (t.boundary_succ (i - s.toBlowupData.length) hlt)

def concat (hinv : IsoInvariance.{u}) : MarkedBlowupData p I m E where
  toBlowupData := s.concatData t
  proj := s.concatProj t
  proj_zero := concatProj_zero s t
  proj_succ := concatProj_succ s t
  ideal := s.concatIdeal t
  boundary := s.concatBoundary t
  ideal_zero := concatIdeal_zero s t
  boundary_zero := concatBoundary_zero s t
  center_order := fun i hi => concat_center_order_aux s t hinv i hi
  center_smooth := fun i hi => concat_center_smooth_aux s t hinv i hi
  markedOrderReductionField1 := fun i hi => seq_lemma1 s t hinv i hi
  ideal_succ := fun i hi => concat_ideal_succ_aux s t hinv i hi
  boundary_succ := fun i hi => concat_boundary_succ_aux s t hinv i hi

@[simp]
theorem concat_toBlowupData (hinv : IsoInvariance.{u}) :
    (s.concat t hinv).toBlowupData = s.concatData t := rfl

@[simp]
theorem concat_length (hinv : IsoInvariance.{u}) :
    (s.concat t hinv).toBlowupData.length =
      s.toBlowupData.length + t.toBlowupData.length := rfl

@[simp]
theorem concat_toMarkedSeq_length (hinv : IsoInvariance.{u}) :
    (s.concat t hinv).toMarkedSeq.toBlowupSeq.length =
      s.toBlowupData.length + t.toBlowupData.length := rfl

theorem concat_proj (hinv : IsoInvariance.{u}) (i : ℕ) :
    (s.concat t hinv).proj i = s.concatProj t i := rfl

theorem concat_ideal (hinv : IsoInvariance.{u}) (i : ℕ) :
    (s.concat t hinv).ideal i = s.concatIdeal t i := rfl

theorem concat_boundary (hinv : IsoInvariance.{u}) (i : ℕ) :
    (s.concat t hinv).boundary i = s.concatBoundary t i := rfl

theorem concat_obj_le (hinv : IsoInvariance.{u}) {i : ℕ} (h : i ≤ s.toBlowupData.length) :
    (s.concat t hinv).toBlowupData.obj i = s.toBlowupData.obj i :=
  concatData_obj_le s t h

theorem concat_obj_gt (hinv : IsoInvariance.{u}) {i : ℕ} (h : s.toBlowupData.length < i) :
    (s.concat t hinv).toBlowupData.obj i =
      t.toBlowupData.obj (i - s.toBlowupData.length) :=
  concatData_obj_gt s t h

theorem concat_obj_top (hinv : IsoInvariance.{u}) (h : 0 < t.toBlowupData.length) :
    (s.concat t hinv).toBlowupData.obj
        (s.toBlowupData.length + t.toBlowupData.length) =
      t.toBlowupData.obj t.toBlowupData.length :=
  concatData_obj_top s t h

theorem concat_ideal_top (hinv : IsoInvariance.{u}) (h : 0 < t.toBlowupData.length) :
    (s.concat t hinv).ideal (s.toBlowupData.length + t.toBlowupData.length) =
      (t.ideal t.toBlowupData.length).comap (eqToHom (concatData_obj_top s t h)) := by
  have hgt : s.toBlowupData.length < s.toBlowupData.length + t.toBlowupData.length := by omega
  have key : s.concatIdeal t (s.toBlowupData.length + t.toBlowupData.length) =
      (t.ideal t.toBlowupData.length).comap (eqToHom (concatData_obj_top s t h)) := by
    rw [concatIdeal_gt s t hgt]
    exact comap_eqToHom_congr (fun n => t.toBlowupData.obj n)
      (fun n => t.ideal n) (by omega) (concatData_obj_gt s t hgt)
      (concatData_obj_top s t h)
  exact key

theorem concat_boundary_top (hinv : IsoInvariance.{u}) (h : 0 < t.toBlowupData.length) :
    (s.concat t hinv).boundary (s.toBlowupData.length + t.toBlowupData.length) =
      (t.boundary t.toBlowupData.length).map
        (fun D => D.comap (eqToHom (concatData_obj_top s t h))) := by
  have hgt : s.toBlowupData.length < s.toBlowupData.length + t.toBlowupData.length := by omega
  show s.concatBoundary t (s.toBlowupData.length + t.toBlowupData.length) =
      (t.boundary t.toBlowupData.length).map
        (fun D => D.comap (eqToHom (concatData_obj_top s t h)))
  refine (concatBoundary_gt s t hgt).trans ?_
  exact map_comap_eqToHom_congr
    (A := (s.concatData t).obj (s.toBlowupData.length + t.toBlowupData.length))
    (F := fun n => t.toBlowupData.obj n) (fun n => t.boundary n)
    (s.toBlowupData.length + t.toBlowupData.length - s.toBlowupData.length)
    t.toBlowupData.length (by omega)
    (concatData_obj_gt s t hgt) (concatData_obj_top s t h)

end MarkedBlowupData

end Hironaka

end
