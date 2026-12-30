import Mathlib
import Gln.AlgebraicGeometry.Resolution.Blowup.BlowupBasic
import Gln.AlgebraicGeometry.Resolution.Blowup.BlowupGlobal
import Gln.AlgebraicGeometry.Resolution.Blowup.BlowupProperties
import Gln.AlgebraicGeometry.Resolution.Blowup.SeqRel
import Gln.AlgebraicGeometry.Resolution.Descent.FlatBaseChangeSeq
import Gln.AlgebraicGeometry.Resolution.Principalization.OrderReduction.StrictPullbackDatum
import Gln.AlgebraicGeometry.Resolution.Principalization.Seq.BlowupData
import Gln.AlgebraicGeometry.Resolution.Principalization.Seq.Concat
import Gln.AlgebraicGeometry.Resolution.Principalization.Seq.MarkedSeq
import Gln.AlgebraicGeometry.Resolution.Principalization.Seq.MarkedTriple
import Gln.AlgebraicGeometry.Resolution.Resolution.SeqEquiv
import Gln.AlgebraicGeometry.Resolution.Statement

universe u

open CategoryTheory AlgebraicGeometry

noncomputable section

namespace Hironaka

namespace BlowupData

theorem toSeq_equiv_of_iso {X : Scheme.{u}} (d d' : BlowupData X)
    (hlen : d.length = d'.length)
    (e : ∀ i : ℕ, i ≤ d.length → (d.obj i ≅ d'.obj i))
    (hzero : (e 0 (Nat.zero_le _)).hom ≫ d'.isoZero.hom = d.isoZero.hom)
    (hmap : ∀ (i : ℕ) (hi : i < d.length),
      (e (i + 1) hi).hom ≫ d'.map i = d.map i ≫ (e i hi.le).hom)
    (hcenter : ∀ (i : ℕ) (hi : i < d.length),
      (d'.center i).comap (e i hi.le).hom = d.center i) :
    d.toSeq.Equiv d'.toSeq := by
  refine ⟨?_, fun i hi => e i (hi.trans_eq d.toSeq_length), ?_, ?_, ?_⟩
  · rw [d.toSeq_length, d'.toSeq_length]
    exact hlen
  · rw [d'.toSeq_isoZero, d.toSeq_isoZero]
    exact hzero
  · intro i hi
    rw [d'.toSeq_blowupMap, d.toSeq_blowupMap]
    exact hmap i (lt_of_lt_of_eq hi d.toSeq_length)
  · intro i hi
    rw [d'.toSeq_center, d.toSeq_center]
    exact hcenter i (lt_of_lt_of_eq hi d.toSeq_length)

theorem ofSeq_toSeq_equiv {X : Scheme.{u}} (s : BlowupSeq X) :
    (ofSeq s).toSeq.Equiv s := by
  refine ⟨(toSeq_length (ofSeq s)).trans (ofSeq_length s), fun i _ => Iso.refl _, ?_, ?_, ?_⟩
  · have hz0 : (ofSeq s).toSeq.isoZero = s.isoZero :=
      (toSeq_isoZero (ofSeq s)).trans (ofSeq_isoZero s)
    have hz : (ofSeq s).toSeq.isoZero.hom = s.isoZero.hom :=
      congrArg (fun e : (ofSeq s).toSeq.obj 0 ≅ X => e.hom) hz0
    exact (Category.id_comp s.isoZero.hom).trans hz.symm
  · intro i _
    have hb : (ofSeq s).toSeq.blowupMap i = s.blowupMap i :=
      (toSeq_blowupMap (ofSeq s) i).trans (ofSeq_map s i)
    exact (Category.id_comp (s.blowupMap i)).trans
      ((Category.comp_id ((ofSeq s).toSeq.blowupMap i)).trans hb).symm
  · intro i _
    have hc : (ofSeq s).toSeq.center i = s.center i :=
      (toSeq_center (ofSeq s) i).trans (ofSeq_center s i)
    rw [hc]
    show (s.center i).comap (𝟙 (s.obj i)) = s.center i
    simp

@[reducible]
def empty (X : Scheme.{u}) : BlowupData X := emptyBlowupData X

@[simp]
theorem empty_length (X : Scheme.{u}) : (empty X).length = 0 :=
  emptyBlowupData_length X

@[simp]
theorem empty_obj (X : Scheme.{u}) (i : ℕ) : (empty X).obj i = X :=
  emptyBlowupData_obj X i

@[simp]
theorem empty_isoZero (X : Scheme.{u}) : (empty X).isoZero = Iso.refl X :=
  emptyBlowupData_isoZero X

theorem concat_obj_eq_splice {X : Scheme.{u}} (s : BlowupData X)
    (t : BlowupData (s.obj s.length)) {j : ℕ} (h : j = s.length) :
    (s.concat t).obj j = s.obj s.length := by
  subst h
  exact concat_obj_le s t le_rfl

theorem concat_obj_eq_upper {X : Scheme.{u}} (s : BlowupData X)
    (t : BlowupData (s.obj s.length)) {i j : ℕ} (hi : 0 < i) (h : j = s.length + i) :
    (s.concat t).obj j = t.obj i := by
  have h2 : j - s.length = i := by omega
  rw [concat_obj_gt s t (by omega), h2]

def concatUpperIso {X : Scheme.{u}} (s : BlowupData X) (t : BlowupData (s.obj s.length))
    (i j : ℕ) (h : j = s.length + i) : (s.concat t).obj j ≅ t.obj i :=
  if hi : 0 < i then eqToIso (concat_obj_eq_upper s t hi h)
  else
    eqToIso (concat_obj_eq_splice s t (by omega)) ≪≫ t.isoZero.symm ≪≫
      eqToIso (congrArg (fun n => t.obj n) (show (0 : ℕ) = i by omega))

theorem concatUpperIso_splice {X : Scheme.{u}} (s : BlowupData X)
    (t : BlowupData (s.obj s.length)) :
    (s.concatUpperIso t 0 s.length (Nat.add_zero s.length).symm).hom ≫ t.isoZero.hom =
      eqToHom (concat_obj_eq_splice s t rfl) := by
  unfold concatUpperIso
  rw [dif_neg (Nat.lt_irrefl 0)]
  simp

private theorem concatUpperIso_hom_of_pos {X : Scheme.{u}} (s : BlowupData X)
    (t : BlowupData (s.obj s.length)) (i j : ℕ) (hi : 0 < i) (h : j = s.length + i) :
    (s.concatUpperIso t i j h).hom = eqToHom (concat_obj_eq_upper s t hi h) := by
  unfold concatUpperIso
  rw [dif_pos hi, eqToIso.hom]

private theorem concatUpperIso_hom_succ {X : Scheme.{u}} (s : BlowupData X)
    (t : BlowupData (s.obj s.length)) (i j : ℕ) (h : j + 1 = s.length + (i + 1)) :
    (s.concatUpperIso t (i + 1) (j + 1) h).hom =
      eqToHom (concat_obj_eq_upper s t (Nat.succ_pos i) h) :=
  concatUpperIso_hom_of_pos s t (i + 1) (j + 1) (Nat.succ_pos i) h

private theorem concatUpperIso_hom_zero {X : Scheme.{u}} (s : BlowupData X)
    (t : BlowupData (s.obj s.length)) (j : ℕ) (h : j = s.length + 0) :
    (s.concatUpperIso t 0 j h).hom =
      eqToHom (concat_obj_eq_splice s t (show j = s.length by omega)) ≫ t.isoZero.inv := by
  unfold concatUpperIso
  rw [dif_neg (Nat.lt_irrefl 0)]
  simp

private theorem map_congr_eqToHom {Y : Scheme.{u}} (d : BlowupData Y) {a b : ℕ}
    (hab : a = b) :
    d.map a = eqToHom (congrArg d.obj (congrArg (fun n => n + 1) hab)) ≫ d.map b ≫
      eqToHom (congrArg d.obj hab.symm) := by
  subst hab
  simp

theorem concatUpperIso_map {X : Scheme.{u}} (s : BlowupData X)
    (t : BlowupData (s.obj s.length)) (i j : ℕ) (h : j = s.length + i) :
    (s.concat t).map j ≫ (s.concatUpperIso t i j h).hom =
      (s.concatUpperIso t (i + 1) (j + 1) (by omega)).hom ≫ t.map i := by
  by_cases hi : 0 < i
  · have hgt : s.length < j := by omega
    rw [concatUpperIso_hom_of_pos s t i j hi h,
      concatUpperIso_hom_succ s t i j (by omega),
      concat_map_gt s t hgt,
      map_congr_eqToHom t (show j - s.length = i by omega)]
    simp
  · have hi0 : i = 0 := by omega
    subst hi0
    have hj : j = s.length := by omega
    subst hj
    rw [concatUpperIso_hom_zero s t s.length h,
      concatUpperIso_hom_succ s t 0 s.length (by omega),
      concat_map_junction s t]
    simp

private theorem center_comap_eqToHom_congr {Z Y : Scheme.{u}} (t : BlowupData Z)
    {a b : ℕ} (e : a = b) (h1 : Y = t.obj a) (h2 : Y = t.obj b) :
    (t.center a).comap (eqToHom h1) = (t.center b).comap (eqToIso h2).hom := by
  subst e
  rfl

private theorem comap_eqToHom_comap {A B C : Scheme.{u}} (e : A = B)
    (f : B ⟶ C) (I : C.IdealSheafData) (e' : A = B) :
    (I.comap f).comap (eqToHom e') = I.comap (eqToHom e ≫ f) := by
  subst e
  simp

theorem concatUpperIso_center {X : Scheme.{u}} (s : BlowupData X)
    (t : BlowupData (s.obj s.length)) (i j : ℕ) (h : j = s.length + i) :
    (s.concat t).center j = (t.center i).comap (s.concatUpperIso t i j h).hom := by
  rcases Nat.eq_zero_or_pos i with hi | hi
  · subst hi
    obtain rfl : j = s.length := by omega
    have hiso : (s.concatUpperIso t 0 s.length h).hom =
        eqToHom (concat_obj_eq_splice s t rfl) ≫ t.isoZero.inv := by
      unfold concatUpperIso
      rw [dif_neg (Nat.lt_irrefl 0)]
      simp
    rw [concat_center_junction, hiso]
    exact comap_eqToHom_comap _ _ _ _
  · have hj : s.length < j := by omega
    have hiso : s.concatUpperIso t i j h = eqToIso (concat_obj_eq_upper s t hi h) := by
      unfold concatUpperIso
      exact dif_pos hi
    rw [concat_center_gt s t hj, hiso]
    exact center_comap_eqToHom_congr t (show j - s.length = i by omega) _ _

def pbComp {X' X : Scheme.{u}} (d' : BlowupData X') (d : BlowupData X)
    (c : ∀ i : ℕ, i ≤ d'.length → (d'.obj i ⟶ d.obj i)) (i : ℕ)
    (hi : i ≤ d'.toSeq.length) : d'.toSeq.obj i ⟶ d.toSeq.obj i :=
  eqToHom (toSeq_obj d' i) ≫ c i (hi.trans_eq (toSeq_length d')) ≫
    eqToHom (toSeq_obj d i).symm

private theorem pbComp_length_eq {X' X : Scheme.{u}} {d' : BlowupData X'} {d : BlowupData X}
    (hlen : d'.length = d.length) : d'.toSeq.length = d.toSeq.length := by
  rw [toSeq_length, toSeq_length]
  exact hlen

private theorem pbComp_comp_zero {X' X : Scheme.{u}} {g : X' ⟶ X} {d' : BlowupData X'}
    {d : BlowupData X} (c : ∀ i : ℕ, i ≤ d'.length → (d'.obj i ⟶ d.obj i))
    (hzero : c 0 (Nat.zero_le _) ≫ d.isoZero.hom = d'.isoZero.hom ≫ g) :
    pbComp d' d c 0 (Nat.zero_le _) ≫ d.toSeq.isoZero.hom = d'.toSeq.isoZero.hom ≫ g := by
  have hp : pbComp d' d c 0 (Nat.zero_le _) = c 0 (Nat.zero_le _) :=
    (Category.id_comp (c 0 (Nat.zero_le _) ≫ 𝟙 (d.obj 0))).trans (Category.comp_id _)
  have hz : d.toSeq.isoZero.hom = d.isoZero.hom :=
    congrArg (fun e : d.toSeq.obj 0 ≅ X => e.hom) (toSeq_isoZero d)
  have hz' : d'.toSeq.isoZero.hom = d'.isoZero.hom :=
    congrArg (fun e : d'.toSeq.obj 0 ≅ X' => e.hom) (toSeq_isoZero d')
  rw [hp, hz, hz']
  exact hzero

private theorem pbComp_isPullback {X' X : Scheme.{u}} {d' : BlowupData X'} {d : BlowupData X}
    (c : ∀ i : ℕ, i ≤ d'.length → (d'.obj i ⟶ d.obj i))
    (hpb : ∀ (i : ℕ) (hi : i < d'.length),
      IsPullback (c (i + 1) hi) (d'.map i) (d.map i) (c i hi.le))
    (i : ℕ) (hi : i < d'.toSeq.length) :
    IsPullback (pbComp d' d c (i + 1) hi) (d'.toSeq.blowupMap i) (d.toSeq.blowupMap i)
      (pbComp d' d c i hi.le) := by
  have hi' : i < d'.length := hi.trans_eq (toSeq_length d')
  have h1 : pbComp d' d c (i + 1) hi = c (i + 1) hi' := by
    show 𝟙 (d'.obj (i + 1)) ≫ c (i + 1) hi' ≫ 𝟙 (d.obj (i + 1)) = c (i + 1) hi'
    rw [Category.id_comp, Category.comp_id]
  have h2 : pbComp d' d c i hi.le = c i hi'.le := by
    show 𝟙 (d'.obj i) ≫ c i hi'.le ≫ 𝟙 (d.obj i) = c i hi'.le
    rw [Category.id_comp, Category.comp_id]
  rw [h1, h2, toSeq_blowupMap, toSeq_blowupMap]
  exact hpb i hi'

private theorem center_eq_comap_of_heq {A A' B B' : Scheme.{u}} (e1 : A = A') (e2 : B = B')
    (f : A' ⟶ B') (I : B.IdealSheafData) (I' : B'.IdealSheafData)
    (J : A.IdealSheafData) (J' : A'.IdealSheafData)
    (hI : HEq I I') (hJ : HEq J J') (h : J' = I'.comap f) :
    J = I.comap (eqToHom e1 ≫ f ≫ eqToHom e2.symm) := by
  subst e1
  subst e2
  have hI2 : I = I' := eq_of_heq hI
  have hJ2 : J = J' := eq_of_heq hJ
  rw [hI2, hJ2, h]
  simp

private theorem pbComp_center_eq {X' X : Scheme.{u}} {d' : BlowupData X'} {d : BlowupData X}
    (c : ∀ i : ℕ, i ≤ d'.length → (d'.obj i ⟶ d.obj i))
    (hc : ∀ (i : ℕ) (hi : i < d'.length), d'.center i = (d.center i).comap (c i hi.le))
    (i : ℕ) (hi : i < d'.toSeq.length) :
    d'.toSeq.center i = (d.toSeq.center i).comap (pbComp d' d c i hi.le) := by
  have h1 : i < d'.length := lt_of_lt_of_eq hi (toSeq_length d')
  have key := center_eq_comap_of_heq (toSeq_obj d' i) (toSeq_obj d i) (c i h1.le)
    (d.toSeq.center i) (d.center i) (d'.toSeq.center i) (d'.center i)
    (heq_of_eq (toSeq_center d i)) (heq_of_eq (toSeq_center d' i)) (hc i h1)
  exact key

def toStrictPullbackSeq {X' X : Scheme.{u}} (g : X' ⟶ X) (d' : BlowupData X')
    (d : BlowupData X) (hlen : d'.length = d.length)
    (c : ∀ i : ℕ, i ≤ d'.length → (d'.obj i ⟶ d.obj i))
    (hzero : c 0 (Nat.zero_le _) ≫ d.isoZero.hom = d'.isoZero.hom ≫ g)
    (hpb : ∀ (i : ℕ) (hi : i < d'.length),
      IsPullback (c (i + 1) hi) (d'.map i) (d.map i) (c i hi.le))
    (hc : ∀ (i : ℕ) (hi : i < d'.length), d'.center i = (d.center i).comap (c i hi.le)) :
    StrictPullbackSeq g d'.toSeq d.toSeq where
  comp := pbComp d' d c
  comp_zero := pbComp_comp_zero c hzero
  pullback := pbComp_isPullback c hpb
  length_eq := pbComp_length_eq hlen
  center_eq := pbComp_center_eq c hc

end BlowupData

namespace StrictPullbackSeq

def topMap {X' X : Scheme.{u}} {g : X' ⟶ X} {t : BlowupSeq X'} {s : BlowupSeq X}
    (D : StrictPullbackSeq g t s) : t.obj t.length ⟶ s.obj s.length :=
  D.comp t.length le_rfl ≫ eqToHom (congrArg (fun n => s.obj n) D.length_eq)

theorem topMap_eq {X' X : Scheme.{u}} {g : X' ⟶ X} {t : BlowupSeq X'} {s : BlowupSeq X}
    (D : StrictPullbackSeq g t s) :
    D.topMap = D.comp t.length le_rfl ≫ eqToHom (congrArg (fun n => s.obj n) D.length_eq) :=
  rfl

end StrictPullbackSeq

namespace BlowupData

def concatComp {X' X : Scheme.{u}} (g : X' ⟶ X) (s : BlowupData X)
    (t : BlowupData (s.obj s.length)) (s' : BlowupData X')
    (t' : BlowupData (s'.obj s'.length))
    (D : StrictPullbackSeq g s'.toSeq s.toSeq)
    (D' : StrictPullbackSeq D.topMap t'.toSeq t.toSeq)
    (i : ℕ) (hi : i ≤ (s'.concat t').length) :
    (s'.concat t').obj i ⟶ (s.concat t).obj i :=
  have hlen : s'.length = s.length :=
    (toSeq_length s').symm.trans (D.length_eq.trans (toSeq_length s))
  have hi2 : i ≤ s'.length + t'.length := hi
  if h : i ≤ s'.length then
    eqToHom (concat_obj_le s' t' h) ≫ eqToHom (toSeq_obj s' i).symm ≫
      D.comp i (h.trans_eq (toSeq_length s').symm) ≫ eqToHom (toSeq_obj s i) ≫
        eqToHom (concat_obj_le s t (show i ≤ s.length by omega)).symm
  else
    (s'.concatUpperIso t' (i - s'.length) i (by omega)).hom ≫
      eqToHom (toSeq_obj t' (i - s'.length)).symm ≫
        D'.comp (i - s'.length)
            ((show i - s'.length ≤ t'.length by omega).trans_eq (toSeq_length t').symm) ≫
          eqToHom (toSeq_obj t (i - s'.length)) ≫
            (s.concatUpperIso t (i - s'.length) i (by omega)).inv

theorem concat_length_eq {X' X : Scheme.{u}} (g : X' ⟶ X) (s : BlowupData X)
    (t : BlowupData (s.obj s.length)) (s' : BlowupData X')
    (t' : BlowupData (s'.obj s'.length))
    (D : StrictPullbackSeq g s'.toSeq s.toSeq)
    (D' : StrictPullbackSeq D.topMap t'.toSeq t.toSeq) :
    (s'.concat t').length = (s.concat t).length := by
  have h1 : s'.length = s.length :=
    (toSeq_length s').symm.trans (D.length_eq.trans (toSeq_length s))
  have h2 : t'.length = t.length :=
    (toSeq_length t').symm.trans (D'.length_eq.trans (toSeq_length t))
  show s'.length + t'.length = s.length + t.length
  omega

private theorem comp_zero_eqToHom_transport {P Q Q' R R' S X' X : Scheme.{u}}
    (a₁ : P = Q) (a₂ : Q = Q') (a₃ : R' = R) (a₄ : R = S) (a₅ : S = R)
    (u : Q' ⟶ R') (izs : R ⟶ X) (izsT : R' ⟶ X) (izs' : Q ⟶ X') (izs'T : Q' ⟶ X')
    (g : X' ⟶ X) (h1 : HEq izsT izs) (h2 : HEq izs'T izs')
    (key : u ≫ izsT = izs'T ≫ g) :
    (eqToHom a₁ ≫ eqToHom a₂ ≫ u ≫ eqToHom a₃ ≫ eqToHom a₄) ≫ eqToHom a₅ ≫ izs =
      (eqToHom a₁ ≫ izs') ≫ g := by
  subst a₄
  subst a₃
  subst a₂
  subst a₁
  have e1 : izsT = izs := eq_of_heq h1
  have e2 : izs'T = izs' := eq_of_heq h2
  subst e1
  subst e2
  simp only [eqToHom_refl, Category.id_comp, Category.comp_id]
  exact key

private theorem concatComp_comp_zero {X' X : Scheme.{u}} (g : X' ⟶ X) (s : BlowupData X)
    (t : BlowupData (s.obj s.length)) (s' : BlowupData X')
    (t' : BlowupData (s'.obj s'.length))
    (D : StrictPullbackSeq g s'.toSeq s.toSeq)
    (D' : StrictPullbackSeq D.topMap t'.toSeq t.toSeq) :
    concatComp g s t s' t' D D' 0 (Nat.zero_le _) ≫ (s.concat t).isoZero.hom =
      (s'.concat t').isoZero.hom ≫ g := by
  rw [concat_isoZero_hom s t, concat_isoZero_hom s' t']
  refine comp_zero_eqToHom_transport (concat_obj_le s' t' (Nat.zero_le _))
    (toSeq_obj s' 0).symm (toSeq_obj s 0) (concat_obj_le s t (Nat.zero_le _)).symm
    (concat_obj_zero s t) (D.comp 0 (Nat.zero_le _)) s.isoZero.hom s.toSeq.isoZero.hom
    s'.isoZero.hom s'.toSeq.isoZero.hom g ?_ ?_ D.comp_zero
  · exact heq_of_eq (congrArg (fun e : s.toSeq.obj 0 ≅ X => e.hom) (toSeq_isoZero s))
  · exact heq_of_eq (congrArg (fun e : s'.toSeq.obj 0 ≅ X' => e.hom) (toSeq_isoZero s'))

private theorem isPullback_of_iso_transport {Pa Xa Ya Za Pb Xb Yb Zb : Scheme.{u}}
    {fst : Pa ⟶ Xa} {snd : Pa ⟶ Ya} {f : Xa ⟶ Za} {gg : Ya ⟶ Za}
    (h : IsPullback fst snd f gg)
    (eP : Pa ≅ Pb) (eA : Xa ≅ Xb) (eB : Ya ≅ Yb) (eC : Za ≅ Zb)
    {fst' : Pb ⟶ Xb} {snd' : Pb ⟶ Yb} {f' : Xb ⟶ Zb} {gg' : Yb ⟶ Zb}
    (h1 : fst' = eP.inv ≫ fst ≫ eA.hom) (h2 : snd' = eP.inv ≫ snd ≫ eB.hom)
    (h3 : f' = eA.inv ≫ f ≫ eC.hom) (h4 : gg' = eB.inv ≫ gg ≫ eC.hom) :
    IsPullback fst' snd' f' gg' := by
  subst h1
  subst h2
  subst h3
  subst h4
  refine h.of_iso eP eA eB eC ?_ ?_ ?_ ?_ <;> simp

private theorem isPullback_of_eqToHom_transport {Pa Xa Ya Za Pb Xb Yb Zb : Scheme.{u}}
    {fst : Pa ⟶ Xa} {snd : Pa ⟶ Ya} {f : Xa ⟶ Za} {gg : Ya ⟶ Za}
    (h : IsPullback fst snd f gg)
    (ep : Pb = Pa) (ex : Xa = Xb) (ey : Ya = Yb) (ez : Za = Zb)
    {fst' : Pb ⟶ Xb} {snd' : Pb ⟶ Yb} {f' : Xb ⟶ Zb} {gg' : Yb ⟶ Zb}
    (h1 : fst' = eqToHom ep ≫ fst ≫ eqToHom ex)
    (h2 : snd' = eqToHom ep ≫ snd ≫ eqToHom ey)
    (h3 : f' = eqToHom ex.symm ≫ f ≫ eqToHom ez)
    (h4 : gg' = eqToHom ey.symm ≫ gg ≫ eqToHom ez) :
    IsPullback fst' snd' f' gg' := by
  subst ep
  subst ex
  subst ey
  subst ez
  subst h1
  subst h2
  subst h3
  subst h4
  simpa using h

private theorem isPullback_of_eqToHom_iso_transport {Pa Xa Ya Za Pb Xb Yb Zb : Scheme.{u}}
    {fst : Pa ⟶ Xa} {snd : Pa ⟶ Ya} {f : Xa ⟶ Za} {gg : Ya ⟶ Za}
    (h : IsPullback fst snd f gg)
    (ep : Pb = Pa) (ex : Xa = Xb) (ey : Ya ≅ Yb) (ez : Za ≅ Zb)
    {fst' : Pb ⟶ Xb} {snd' : Pb ⟶ Yb} {f' : Xb ⟶ Zb} {gg' : Yb ⟶ Zb}
    (h1 : fst' = eqToHom ep ≫ fst ≫ eqToHom ex)
    (h2 : snd' = eqToHom ep ≫ snd ≫ ey.hom)
    (h3 : f' = eqToHom ex.symm ≫ f ≫ ez.hom)
    (h4 : gg' = ey.inv ≫ gg ≫ ez.hom) :
    IsPullback fst' snd' f' gg' := by
  subst ep
  subst ex
  subst h1
  subst h2
  subst h3
  subst h4
  refine isPullback_of_iso_transport h (Iso.refl _) (Iso.refl _) ey ez ?_ ?_ ?_ ?_
  · simp
  · simp
  · simp
  · simp

private theorem eqToHom_chain_eq {A B R1 R1' R2 R2' C Dd : Scheme.{u}} (f : R1 ⟶ R2)
    (a1 : A = B) (a2 : B = R1') (e1 : R1' = R1) (e2 : R2 = R2') (b1 : R2' = C) (b2 : C = Dd)
    (c1 : A = R1) (c2 : R2 = Dd) :
    eqToHom a1 ≫ eqToHom a2 ≫ (eqToHom e1 ≫ f ≫ eqToHom e2) ≫ eqToHom b1 ≫ eqToHom b2
      = eqToHom c1 ≫ f ≫ eqToHom c2 := by
  subst a1
  subst a2
  subst e1
  subst e2
  subst b1
  subst b2
  simp

private theorem eq_iso_conj_of_square {P Q R1 R2 S1 S2 : Scheme.{u}}
    (tm : R1 ⟶ R2) (z1 : S1 ≅ R1) (z2 : S2 ≅ R2) (u : S1 ⟶ S2)
    (hz : u ≫ z2.hom = z1.hom ≫ tm)
    (c1 : R1 = P) (c2 : R2 = Q) (lhs : P ⟶ Q)
    (hl : lhs = eqToHom c1.symm ≫ tm ≫ eqToHom c2) :
    lhs = (z1 ≪≫ eqToIso c1).inv ≫ u ≫ (z2 ≪≫ eqToIso c2).hom := by
  subst c1
  subst c2
  subst hl
  simp only [Iso.trans_inv, Iso.trans_hom, eqToIso.inv, eqToIso.hom, eqToHom_refl,
    Category.id_comp, Category.comp_id]
  rw [hz]
  simp

private theorem isPullback_map_of_comp {Y' Y : Scheme.{u}} {gg : Y' ⟶ Y} {d' : BlowupData Y'}
    {d : BlowupData Y} (E : StrictPullbackSeq gg d'.toSeq d.toSeq) (i : ℕ)
    (hi : i < d'.toSeq.length) (h1 : i + 1 ≤ d'.toSeq.length) (h2 : i ≤ d'.toSeq.length) :
    IsPullback ((E.comp (i + 1) h1 : d'.obj (i + 1) ⟶ d.obj (i + 1))) (d'.map i) (d.map i)
      ((E.comp i h2 : d'.obj i ⟶ d.obj i)) := by
  rw [← toSeq_blowupMap d' i, ← toSeq_blowupMap d i]
  exact E.pullback i hi

private theorem isPullback_map_zero_of_comp {Y' Y : Scheme.{u}} {gg : Y' ⟶ Y} {d' : BlowupData Y'}
    {d : BlowupData Y} (E : StrictPullbackSeq gg d'.toSeq d.toSeq)
    (hi : 0 < d'.toSeq.length) (h1 : 1 ≤ d'.toSeq.length) (h2 : 0 ≤ d'.toSeq.length) :
    IsPullback ((E.comp 1 h1 : d'.obj 1 ⟶ d.obj 1)) (d'.map 0) (d.map 0)
      ((E.comp 0 h2 : d'.obj 0 ⟶ d.obj 0)) :=
  isPullback_map_of_comp E 0 hi h1 h2

private theorem map_eqToHom_congr {Y : Scheme.{u}} (d : BlowupData Y) {a b : ℕ} (hab : a = b)
    {A B : Scheme.{u}} (e1 : A = d.obj (a + 1)) (e2 : d.obj a = B)
    (f1 : A = d.obj (b + 1)) (f2 : d.obj b = B) :
    eqToHom e1 ≫ d.map a ≫ eqToHom e2 = eqToHom f1 ≫ d.map b ≫ eqToHom f2 := by
  subst hab
  rfl

private theorem comp_eqToHom_congr {X' X : Scheme.{u}} {g : X' ⟶ X} {u : BlowupSeq X'}
    {v : BlowupSeq X} (D : StrictPullbackSeq g u v) {a b : ℕ} (hab : a = b)
    (ha : a ≤ u.length) (hb : b ≤ u.length)
    {A A2 B2 B : Scheme.{u}} (e1 : A = A2) (e2 : A2 = u.obj a) (e3 : v.obj a = B2) (e4 : B2 = B)
    (f1 : A = u.obj b) (f2 : v.obj b = B) :
    eqToHom e1 ≫ eqToHom e2 ≫ D.comp a ha ≫ eqToHom e3 ≫ eqToHom e4
      = eqToHom f1 ≫ D.comp b hb ≫ eqToHom f2 := by
  subst hab
  subst e1
  subst e2
  subst e3
  subst e4
  simp

private theorem concatUpperIso_inv_of_pos {X : Scheme.{u}} (s : BlowupData X)
    (t : BlowupData (s.obj s.length)) (i j : ℕ) (hi : 0 < i) (h : j = s.length + i) :
    (s.concatUpperIso t i j h).inv = eqToHom (concat_obj_eq_upper s t hi h).symm := by
  unfold concatUpperIso
  rw [dif_pos hi, eqToIso.inv]

private theorem concat_map_eq_junction {X : Scheme.{u}} (s : BlowupData X)
    (t : BlowupData (s.obj s.length)) (j : ℕ) (hj : j = s.length)
    (f1 : (s.concat t).obj (j + 1) = t.obj 1) (f2 : s.obj s.length = (s.concat t).obj j) :
    (s.concat t).map j = eqToHom f1 ≫ t.map 0 ≫ t.isoZero.hom ≫ eqToHom f2 := by
  subst hj
  exact concat_map_junction s t

private theorem comp_eq_of_eq_of_eq {A B C : Scheme.{u}} {u : A ⟶ B} {p p' : B ⟶ C}
    {q q' : A ⟶ C} (h : u ≫ p = q) (hp : p = p') (hq : q = q') : u ≫ p' = q' := by
  subst hp
  subst hq
  exact h

private theorem comp_eq_topMap_of_eq {X' X : Scheme.{u}} {g : X' ⟶ X} {u : BlowupSeq X'}
    {v : BlowupSeq X} (D : StrictPullbackSeq g u v) (a : ℕ) (ha : a ≤ u.length)
    (h : a = u.length) :
    D.comp a ha = eqToHom (congrArg u.obj h) ≫ D.topMap ≫
      eqToHom (congrArg v.obj (h.trans D.length_eq)).symm := by
  subst h
  rw [StrictPullbackSeq.topMap_eq]
  simp

private theorem concatComp_of_le {X' X : Scheme.{u}} (g : X' ⟶ X) (s : BlowupData X)
    (t : BlowupData (s.obj s.length)) (s' : BlowupData X')
    (t' : BlowupData (s'.obj s'.length))
    (D : StrictPullbackSeq g s'.toSeq s.toSeq)
    (D' : StrictPullbackSeq D.topMap t'.toSeq t.toSeq)
    (i : ℕ) (hi : i ≤ (s'.concat t').length) (h : i ≤ s'.length) (h2 : i ≤ s.length)
    (h3 : i ≤ s'.toSeq.length) :
    concatComp g s t s' t' D D' i hi =
      eqToHom (concat_obj_le s' t' h) ≫ eqToHom (toSeq_obj s' i).symm ≫
        D.comp i h3 ≫ eqToHom (toSeq_obj s i) ≫ eqToHom (concat_obj_le s t h2).symm := by
  unfold concatComp
  exact dif_pos h

private theorem concatComp_of_not_le {X' X : Scheme.{u}} (g : X' ⟶ X) (s : BlowupData X)
    (t : BlowupData (s.obj s.length)) (s' : BlowupData X')
    (t' : BlowupData (s'.obj s'.length))
    (D : StrictPullbackSeq g s'.toSeq s.toSeq)
    (D' : StrictPullbackSeq D.topMap t'.toSeq t.toSeq)
    (i a : ℕ) (hi : i ≤ (s'.concat t').length) (h : ¬ i ≤ s'.length)
    (ha : i - s'.length = a) (pf1 : i = s'.length + a) (pf2 : a ≤ t'.toSeq.length)
    (pf3 : i = s.length + a) :
    concatComp g s t s' t' D D' i hi =
      (s'.concatUpperIso t' a i pf1).hom ≫ eqToHom (toSeq_obj t' a).symm ≫
        D'.comp a pf2 ≫ eqToHom (toSeq_obj t a) ≫ (s.concatUpperIso t a i pf3).inv := by
  subst ha
  unfold concatComp
  exact dif_neg h

private theorem concatComp_isPullback {X' X : Scheme.{u}} (g : X' ⟶ X) (s : BlowupData X)
    (t : BlowupData (s.obj s.length)) (s' : BlowupData X')
    (t' : BlowupData (s'.obj s'.length))
    (D : StrictPullbackSeq g s'.toSeq s.toSeq)
    (D' : StrictPullbackSeq D.topMap t'.toSeq t.toSeq)
    (i : ℕ) (hi : i < (s'.concat t').length) :
    IsPullback (concatComp g s t s' t' D D' (i + 1) hi) ((s'.concat t').map i)
      ((s.concat t).map i) (concatComp g s t s' t' D D' i hi.le) := by
  have hlen : s'.length = s.length :=
    (toSeq_length s').symm.trans (D.length_eq.trans (toSeq_length s))
  have hlen2 : t'.length = t.length :=
    (toSeq_length t').symm.trans (D'.length_eq.trans (toSeq_length t))
  have hsl : s'.toSeq.length = s'.length := toSeq_length s'
  have htl : t'.toSeq.length = t'.length := toSeq_length t'
  have hlt : i < s'.length + t'.length := hi
  rcases lt_trichotomy i s'.length with hc | hc | hc
  · have hiS : i < s.length := by omega
    have h1le : i + 1 ≤ s'.length := hc
    have h1leS : i + 1 ≤ s.length := by omega
    have h0le : i ≤ s'.length := hc.le
    have h0leS : i ≤ s.length := by omega
    have h1ts : i + 1 ≤ s'.toSeq.length := by omega
    have h0ts : i ≤ s'.toSeq.length := by omega
    have hlt' : i < s'.toSeq.length := by omega
    have hpb := isPullback_map_of_comp D i hlt' h1ts h0ts
    refine isPullback_of_eqToHom_transport hpb (concat_obj_le s' t' h1le)
      (concat_obj_le s t h1leS).symm (concat_obj_le s' t' h0le).symm
      (concat_obj_le s t h0leS).symm ?_ ?_ ?_ ?_
    · rw [concatComp_of_le g s t s' t' D D' (i + 1) hi h1le h1leS h1ts]
      exact comp_eqToHom_congr D (rfl : i + 1 = i + 1) h1ts h1ts _ _ _ _ _ _
    · exact concat_map_lt s' t' hc
    · exact concat_map_lt s t hiS
    · rw [concatComp_of_le g s t s' t' D D' i hi.le h0le h0leS h0ts]
      exact comp_eqToHom_congr D (rfl : i = i) h0ts h0ts _ _ _ _ _ _
  · have ht0 : 0 < t'.length := by omega
    have hup : ¬ (i + 1 ≤ s'.length) := by omega
    have ha1 : i + 1 - s'.length = 1 := by omega
    have pfA : i + 1 = s'.length + 1 := by omega
    have pfB : i + 1 = s.length + 1 := by omega
    have pf2' : (1 : ℕ) ≤ t'.toSeq.length := by omega
    have h00 : (0 : ℕ) ≤ t'.toSeq.length := Nat.zero_le _
    have h0lt : (0 : ℕ) < t'.toSeq.length := by omega
    have hts0 : i ≤ s'.toSeq.length := by omega
    have hileS : i ≤ s.length := by omega
    have hpb := isPullback_map_zero_of_comp D' h0lt pf2' h00
    have htz : t.toSeq.isoZero.hom = t.isoZero.hom :=
      congrArg (fun e : t.toSeq.obj 0 ≅ s.obj s.length => e.hom) (toSeq_isoZero t)
    have htz' : t'.toSeq.isoZero.hom = t'.isoZero.hom :=
      congrArg (fun e : t'.toSeq.obj 0 ≅ s'.obj s'.length => e.hom) (toSeq_isoZero t')
    have hz : D'.comp 0 h00 ≫ t.isoZero.hom = t'.isoZero.hom ≫ D.topMap :=
      comp_eq_of_eq_of_eq D'.comp_zero htz (congrArg (fun x => x ≫ D.topMap) htz')
    have hcomp : D.comp i hts0
        = eqToHom (congrArg s'.toSeq.obj (hc.trans hsl.symm)) ≫ D.topMap ≫
          eqToHom (congrArg s.toSeq.obj ((hc.trans hsl.symm).trans D.length_eq)).symm :=
      comp_eq_topMap_of_eq D i hts0 (hc.trans hsl.symm)
    refine isPullback_of_eqToHom_iso_transport hpb
      (concat_obj_eq_upper s' t' Nat.one_pos pfA)
      (concat_obj_eq_upper s t Nat.one_pos pfB).symm
      (t'.isoZero ≪≫ eqToIso (concat_obj_eq_splice s' t' hc).symm)
      (t.isoZero ≪≫ eqToIso (concat_obj_eq_splice s t (hc.trans hlen)).symm) ?_ ?_ ?_ ?_
    · rw [concatComp_of_not_le g s t s' t' D D' (i + 1) 1 hi hup ha1 pfA pf2' pfB,
        concatUpperIso_hom_of_pos s' t' 1 (i + 1) Nat.one_pos pfA,
        concatUpperIso_inv_of_pos s t 1 (i + 1) Nat.one_pos pfB]
      exact comp_eqToHom_congr D' (rfl : (1 : ℕ) = 1) pf2' pf2' _ _ _ _ _ _
    · rw [Iso.trans_hom, eqToIso.hom]
      exact concat_map_eq_junction s' t' i hc _ _
    · rw [Iso.trans_hom, eqToIso.hom]
      exact concat_map_eq_junction s t i (hc.trans hlen) _ _
    · have hl : concatComp g s t s' t' D D' i hi.le =
          eqToHom (concat_obj_eq_splice s' t' hc) ≫ D.topMap ≫
            eqToHom (concat_obj_eq_splice s t (hc.trans hlen)).symm := by
        rw [concatComp_of_le g s t s' t' D D' i hi.le hc.le hileS hts0, hcomp]
        exact eqToHom_chain_eq D.topMap _ _ _ _ _ _ _ _
      exact eq_iso_conj_of_square D.topMap t'.isoZero t.isoZero (D'.comp 0 h00) hz
        (concat_obj_eq_splice s' t' hc).symm (concat_obj_eq_splice s t (hc.trans hlen)).symm _ hl
  · obtain ⟨a, rfl⟩ : ∃ a : ℕ, i = s'.length + (a + 1) := ⟨i - s'.length - 1, by omega⟩
    have hgt' : s'.length < s'.length + (a + 1) := by omega
    have hgtS : s.length < s'.length + (a + 1) := by omega
    have hne : ¬ (s'.length + (a + 1) ≤ s'.length) := by omega
    have hne1 : ¬ (s'.length + (a + 1) + 1 ≤ s'.length) := by omega
    have hA : s'.length + (a + 1) - s'.length = a + 1 := by omega
    have hA2 : s'.length + (a + 1) + 1 - s'.length = a + 1 + 1 := by omega
    have hB : s'.length + (a + 1) - s.length = a + 1 := by omega
    have pfU1 : s'.length + (a + 1) = s'.length + (a + 1) := rfl
    have pfU1' : s'.length + (a + 1) + 1 = s'.length + (a + 1 + 1) := by omega
    have pfU3 : s'.length + (a + 1) = s.length + (a + 1) := by omega
    have pfU3' : s'.length + (a + 1) + 1 = s.length + (a + 1 + 1) := by omega
    have pfT : a + 1 ≤ t'.toSeq.length := by omega
    have pfT' : a + 1 + 1 ≤ t'.toSeq.length := by omega
    have halt : a + 1 < t'.toSeq.length := by omega
    have hpb := isPullback_map_of_comp D' (a + 1) halt pfT' pfT
    refine isPullback_of_eqToHom_transport hpb
      (concat_obj_eq_upper s' t' (Nat.succ_pos (a + 1)) pfU1')
      (concat_obj_eq_upper s t (Nat.succ_pos (a + 1)) pfU3').symm
      (concat_obj_eq_upper s' t' (Nat.succ_pos a) pfU1).symm
      (concat_obj_eq_upper s t (Nat.succ_pos a) pfU3).symm ?_ ?_ ?_ ?_
    · rw [concatComp_of_not_le g s t s' t' D D' (s'.length + (a + 1) + 1) (a + 1 + 1) hi hne1
          hA2 pfU1' pfT' pfU3',
        concatUpperIso_hom_of_pos s' t' (a + 1 + 1) (s'.length + (a + 1) + 1)
          (Nat.succ_pos (a + 1)) pfU1',
        concatUpperIso_inv_of_pos s t (a + 1 + 1) (s'.length + (a + 1) + 1)
          (Nat.succ_pos (a + 1)) pfU3']
      exact comp_eqToHom_congr D' (rfl : a + 1 + 1 = a + 1 + 1) pfT' pfT' _ _ _ _ _ _
    · rw [concat_map_gt s' t' hgt']
      exact map_eqToHom_congr t' hA _ _ _ _
    · rw [concat_map_gt s t hgtS]
      exact map_eqToHom_congr t hB _ _ _ _
    · rw [concatComp_of_not_le g s t s' t' D D' (s'.length + (a + 1)) (a + 1) hi.le hne hA pfU1
          pfT pfU3,
        concatUpperIso_hom_of_pos s' t' (a + 1) (s'.length + (a + 1)) (Nat.succ_pos a) pfU1,
        concatUpperIso_inv_of_pos s t (a + 1) (s'.length + (a + 1)) (Nat.succ_pos a) pfU3]
      exact comp_eqToHom_congr D' (rfl : a + 1 = a + 1) pfT pfT _ _ _ _ _ _

private theorem eqToHom_sandwich {A A₁ A₂ B₂ B₁ B : Scheme.{u}}
    (a1 : A = A₁) (a2 : A₁ = A₂) (b1 : B₂ = B₁) (b2 : B₁ = B)
    (a : A = A₂) (b : B₂ = B) (c : A₂ ⟶ B₂) :
    eqToHom a1 ≫ eqToHom a2 ≫ c ≫ eqToHom b1 ≫ eqToHom b2 =
      eqToHom a ≫ c ≫ eqToHom b := by
  subst a1
  subst a2
  subst b1
  subst b2
  simp

private theorem eqToHom_sandwich_split {A A₁ A₂ B₂ B₃ B₁ B : Scheme.{u}}
    (a1 : A = A₁) (a2 : A₁ = A₂) (b1 : B₂ = B₁) (b2 : B₁ = B)
    (a : A = A₂) (b3 : B₂ = B₃) (b4 : B₃ = B) (c : A₂ ⟶ B₂) :
    eqToHom a1 ≫ eqToHom a2 ≫ c ≫ eqToHom b1 ≫ eqToHom b2 =
      eqToHom a ≫ (c ≫ eqToHom b3) ≫ eqToHom b4 := by
  subst a1
  subst a2
  subst b1
  subst b2
  subst b3
  simp

private theorem comap_eqToHom_transport {A A₁ B B₁ : Scheme.{u}} (e1 : A = A₁) (e2 : B = B₁)
    (c : A₁ ⟶ B₁) (f : A ⟶ B) (hf : f = eqToHom e1 ≫ c ≫ eqToHom e2.symm)
    (J : A₁.IdealSheafData) (K : B₁.IdealSheafData) (hJ : J = K.comap c) :
    J.comap (eqToHom e1) = (K.comap (eqToHom e2)).comap f := by
  subst hf
  subst hJ
  subst e1
  subst e2
  simp

private theorem comap_iso_hom_of_comap_eq {A A₁ B B₁ : Scheme.{u}} (u : A ⟶ A₁) (β : B ≅ B₁)
    (c : A₁ ⟶ B₁) (J : A₁.IdealSheafData) (K : B₁.IdealSheafData) (hJ : J = K.comap c)
    (p1 : A₁ = A₁) (p2 : B₁ = B₁) :
    J.comap u = (K.comap β.hom).comap (u ≫ eqToHom p1 ≫ c ≫ eqToHom p2 ≫ β.inv) := by
  subst hJ
  have hb : u ≫ eqToHom p1 ≫ c ≫ eqToHom p2 ≫ β.inv = u ≫ c ≫ β.inv := by simp
  have hb2 : (u ≫ c ≫ β.inv) ≫ β.hom = u ≫ c := by simp
  rw [hb, ← Scheme.IdealSheafData.comap_comp, ← Scheme.IdealSheafData.comap_comp, hb2]

private theorem comap_iso_inv_of_square {P Q A B : Scheme.{u}} (u : P ⟶ Q)
    (α : P ≅ A) (β : Q ≅ B) (G : A ⟶ B)
    (hz : u ≫ β.hom = α.hom ≫ G)
    (J : P.IdealSheafData) (K : Q.IdealSheafData) (hJ : J = K.comap u) :
    J.comap α.inv = (K.comap β.inv).comap G := by
  have h1 : α.inv ≫ u ≫ β.hom = G := by
    rw [hz, ← Category.assoc, Iso.inv_hom_id, Category.id_comp]
  have hkey : α.inv ≫ u = G ≫ β.inv := by
    rw [← h1, Category.assoc, Category.assoc, Iso.hom_inv_id, Category.comp_id]
  subst hJ
  rw [← Scheme.IdealSheafData.comap_comp, ← Scheme.IdealSheafData.comap_comp, hkey]

private theorem concat_center_eq_junction {X : Scheme.{u}} (s : BlowupData X)
    (t : BlowupData (s.obj s.length)) (j : ℕ) (hj : j = s.length) :
    (s.concat t).center j =
      ((t.center 0).comap t.isoZero.inv).comap (eqToHom (concat_obj_eq_splice s t hj)) := by
  subst hj
  exact concat_center_junction s t

private theorem concatComp_eq_dite {X' X : Scheme.{u}} (g : X' ⟶ X) (s : BlowupData X)
    (t : BlowupData (s.obj s.length)) (s' : BlowupData X')
    (t' : BlowupData (s'.obj s'.length))
    (D : StrictPullbackSeq g s'.toSeq s.toSeq)
    (D' : StrictPullbackSeq D.topMap t'.toSeq t.toSeq)
    (i : ℕ) (hi : i ≤ (s'.concat t').length)
    (hlen : s'.length = s.length) (hi2 : i ≤ s'.length + t'.length) :
    concatComp g s t s' t' D D' i hi =
      (if h : i ≤ s'.length then
        eqToHom (concat_obj_le s' t' h) ≫ eqToHom (toSeq_obj s' i).symm ≫
          D.comp i (h.trans_eq (toSeq_length s').symm) ≫ eqToHom (toSeq_obj s i) ≫
            eqToHom (concat_obj_le s t (show i ≤ s.length by omega)).symm
      else
        (s'.concatUpperIso t' (i - s'.length) i (by omega)).hom ≫
          eqToHom (toSeq_obj t' (i - s'.length)).symm ≫
            D'.comp (i - s'.length)
                ((show i - s'.length ≤ t'.length by omega).trans_eq (toSeq_length t').symm) ≫
              eqToHom (toSeq_obj t (i - s'.length)) ≫
                (s.concatUpperIso t (i - s'.length) i (by omega)).inv) :=
  rfl

private theorem concatComp_center {X' X : Scheme.{u}} (g : X' ⟶ X) (s : BlowupData X)
    (t : BlowupData (s.obj s.length)) (s' : BlowupData X')
    (t' : BlowupData (s'.obj s'.length))
    (D : StrictPullbackSeq g s'.toSeq s.toSeq)
    (D' : StrictPullbackSeq D.topMap t'.toSeq t.toSeq)
    (i : ℕ) (hi : i < (s'.concat t').length) :
    (s'.concat t').center i =
      ((s.concat t).center i).comap (concatComp g s t s' t' D D' i hi.le) := by
  have hlen : s'.length = s.length :=
    (toSeq_length s').symm.trans (D.length_eq.trans (toSeq_length s))
  have hilt : i < s'.length + t'.length := hi
  rw [concatComp_eq_dite g s t s' t' D D' i hi.le hlen hilt.le]
  by_cases h : i ≤ s'.length
  · rw [dif_pos h]
    rcases h.lt_or_eq with hlt | heq
    · have hs : i < s.length := hlt.trans_eq hlen
      have hlt' : i < s'.toSeq.length := hlt.trans_eq (toSeq_length s').symm
      have hJ : s'.center i = (s.center i).comap (D.comp i hlt'.le) :=
        (toSeq_center s' i).symm.trans
          ((D.center_eq i hlt').trans
            (congrArg (fun I : (s.toSeq.obj i).IdealSheafData => I.comap (D.comp i hlt'.le))
              (toSeq_center s i)))
      rw [concat_center_lt s' t' hlt, concat_center_lt s t hs]
      refine comap_eqToHom_transport (concat_obj_le s' t' hlt.le)
        (concat_obj_le s t hs.le) (D.comp i hlt'.le) _ ?_ _ _ hJ
      exact eqToHom_sandwich _ _ _ _ _ _ _
    · subst heq
      have h0 : (0 : ℕ) < t'.toSeq.length := by
        rw [toSeq_length]
        omega
      have hz1 : t.toSeq.isoZero.hom = t.isoZero.hom :=
        congrArg (fun e : t.toSeq.obj 0 ≅ s.obj s.length => e.hom) (toSeq_isoZero t)
      have hz2 : t'.toSeq.isoZero.hom = t'.isoZero.hom :=
        congrArg (fun e : t'.toSeq.obj 0 ≅ s'.obj s'.length => e.hom) (toSeq_isoZero t')
      have hz : D'.comp 0 h0.le ≫ t.isoZero.hom = t'.isoZero.hom ≫ D.topMap := by
        rw [← hz1, ← hz2]
        exact D'.comp_zero
      have hc0 : t'.center 0 = (t.center 0).comap (D'.comp 0 h0.le) :=
        (toSeq_center t' 0).symm.trans
          ((D'.center_eq 0 h0).trans
            (congrArg (fun I : (t.toSeq.obj 0).IdealSheafData => I.comap (D'.comp 0 h0.le))
              (toSeq_center t 0)))
      obtain ⟨u, hzu, hcu⟩ : ∃ u : t'.obj 0 ⟶ t.obj 0,
          u ≫ t.isoZero.hom = t'.isoZero.hom ≫ D.topMap ∧
            t'.center 0 = (t.center 0).comap u :=
        ⟨D'.comp 0 h0.le, hz, hc0⟩
      have hJ : (t'.center 0).comap t'.isoZero.inv =
          ((t.center 0).comap t.isoZero.inv).comap D.topMap :=
        comap_iso_inv_of_square u t'.isoZero t.isoZero D.topMap hzu (t'.center 0)
          (t.center 0) hcu
      rw [concat_center_eq_junction s' t' s'.length rfl,
        concat_center_eq_junction s t s'.length hlen]
      refine comap_eqToHom_transport (concat_obj_eq_splice s' t' rfl)
        (concat_obj_eq_splice s t hlen) D.topMap _ ?_ _ _ hJ
      rw [StrictPullbackSeq.topMap_eq]
      exact eqToHom_sandwich_split _ _ _ _ _ _ _ _
  · rw [dif_neg h]
    have hk1 : i = s'.length + (i - s'.length) := by omega
    have hk2 : i = s.length + (i - s'.length) := by omega
    have hk : i - s'.length < t'.toSeq.length := by
      rw [toSeq_length]
      omega
    have hJ : t'.center (i - s'.length) =
        (t.center (i - s'.length)).comap (D'.comp (i - s'.length) hk.le) :=
      (toSeq_center t' (i - s'.length)).symm.trans
        ((D'.center_eq (i - s'.length) hk).trans
          (congrArg
            (fun I : (t.toSeq.obj (i - s'.length)).IdealSheafData =>
              I.comap (D'.comp (i - s'.length) hk.le))
            (toSeq_center t (i - s'.length))))
    rw [concatUpperIso_center s' t' (i - s'.length) i hk1,
      concatUpperIso_center s t (i - s'.length) i hk2]
    exact comap_iso_hom_of_comap_eq (s'.concatUpperIso t' (i - s'.length) i hk1).hom
      (s.concatUpperIso t (i - s'.length) i hk2) (D'.comp (i - s'.length) hk.le)
      (t'.center (i - s'.length)) (t.center (i - s'.length)) hJ
      (toSeq_obj t' (i - s'.length)).symm (toSeq_obj t (i - s'.length))

end BlowupData

namespace StrictPullbackSeq

def concat {X' X : Scheme.{u}} {g : X' ⟶ X} (s : BlowupData X)
    (t : BlowupData (s.obj s.length)) (s' : BlowupData X')
    (t' : BlowupData (s'.obj s'.length))
    (D : StrictPullbackSeq g s'.toSeq s.toSeq)
    (D' : StrictPullbackSeq D.topMap t'.toSeq t.toSeq) :
    StrictPullbackSeq g (s'.concat t').toSeq (s.concat t).toSeq :=
  BlowupData.toStrictPullbackSeq g (s'.concat t') (s.concat t)
    (BlowupData.concat_length_eq g s t s' t' D D')
    (BlowupData.concatComp g s t s' t' D D')
    (BlowupData.concatComp_comp_zero g s t s' t' D D')
    (BlowupData.concatComp_isPullback g s t s' t' D D')
    (BlowupData.concatComp_center g s t s' t' D D')

end StrictPullbackSeq

theorem isStrictPullbackSeq_concat {X' X : Scheme.{u}} {g : X' ⟶ X} (s : BlowupData X)
    (t : BlowupData (s.obj s.length)) (s' : BlowupData X')
    (t' : BlowupData (s'.obj s'.length))
    (D : StrictPullbackSeq g s'.toSeq s.toSeq)
    (D' : StrictPullbackSeq D.topMap t'.toSeq t.toSeq) :
    IsStrictPullbackSeq g (s'.concat t').toSeq (s.concat t).toSeq :=
  (StrictPullbackSeq.concat s t s' t' D D').isStrictPullbackSeq

theorem emptyMarkedData_toBlowupData_empty {k : Type u} [Field k] {X : Scheme.{u}}
    (p : X ⟶ Spec (CommRingCat.of k)) (I : X.IdealSheafData) (m : ℕ)
    (E : List X.IdealSheafData) :
    (emptyMarkedData p I m E).toBlowupData = BlowupData.empty X :=
  emptyMarkedData_toBlowupData p I m E

namespace MarkedBlowupData

theorem empty_concat_equiv {k : Type u} [Field k] {X : Scheme.{u}}
    (p : X ⟶ Spec (CommRingCat.of k)) (I : X.IdealSheafData) (m : ℕ)
    (E : List X.IdealSheafData)
    (t : MarkedBlowupData
      ((emptyMarkedData p I m E).proj (emptyMarkedData p I m E).toBlowupData.length ≫ p)
      ((emptyMarkedData p I m E).ideal (emptyMarkedData p I m E).toBlowupData.length) m
      ((emptyMarkedData p I m E).boundary (emptyMarkedData p I m E).toBlowupData.length))
    (hinv : IsoInvariance.{u}) :
    ((emptyMarkedData p I m E).concat t hinv).toMarkedSeq.toBlowupSeq.Equiv
      t.toMarkedSeq.toBlowupSeq := by
  have h0 : (emptyMarkedData p I m E).toBlowupData.length = 0 :=
    emptyMarkedData_length p I m E
  have hpf : ∀ i : ℕ, i = (emptyMarkedData p I m E).toBlowupData.length + i := by
    intro i
    omega
  have hlen : ((emptyMarkedData p I m E).concat t hinv).toBlowupData.length
      = t.toBlowupData.length := by
    have h1 : ((emptyMarkedData p I m E).concat t hinv).toBlowupData.length
        = (emptyMarkedData p I m E).toBlowupData.length + t.toBlowupData.length :=
      MarkedBlowupData.concat_length _ _ hinv
    omega
  have hzero : ((emptyMarkedData p I m E).toBlowupData.concatUpperIso t.toBlowupData 0 0
        (hpf 0)).hom ≫ t.toBlowupData.isoZero.hom
      = eqToHom (BlowupData.concat_obj_eq_splice (emptyMarkedData p I m E).toBlowupData
          t.toBlowupData h0.symm) := by
    rw [BlowupData.concatUpperIso_hom_zero, Category.assoc, Iso.inv_hom_id]
    exact Category.comp_id _
  refine BlowupData.toSeq_equiv_of_iso
    ((emptyMarkedData p I m E).concat t hinv).toBlowupData t.toBlowupData hlen
    (fun i _ => (emptyMarkedData p I m E).toBlowupData.concatUpperIso t.toBlowupData i i
      (hpf i)) ?_ ?_ ?_
  · exact hzero.trans (Category.comp_id _).symm
  · intro i _
    exact (BlowupData.concatUpperIso_map (emptyMarkedData p I m E).toBlowupData t.toBlowupData
      i i (hpf i)).symm
  · intro i _
    exact (BlowupData.concatUpperIso_center (emptyMarkedData p I m E).toBlowupData
      t.toBlowupData i i (hpf i)).symm

theorem concat_equiv_of_length_zero {k : Type u} [Field k] {X : Scheme.{u}}
    {p : X ⟶ Spec (CommRingCat.of k)} {I : X.IdealSheafData} {m : ℕ}
    {E : List X.IdealSheafData} (S : MarkedBlowupData p I m E)
    (T : MarkedBlowupData (S.proj S.toBlowupData.length ≫ p) (S.ideal S.toBlowupData.length) m
      (S.boundary S.toBlowupData.length))
    (hinv : IsoInvariance.{u}) (h : T.toBlowupData.length = 0) :
    ((S.concat T hinv).toMarkedSeq.toBlowupSeq).Equiv S.toMarkedSeq.toBlowupSeq := by
  have hlen : (S.toBlowupData.concat T.toBlowupData).length = S.toBlowupData.length := by
    rw [BlowupData.concat_length, h, Nat.add_zero]
  have key : (S.toBlowupData.concat T.toBlowupData).toSeq.Equiv S.toBlowupData.toSeq := by
    refine BlowupData.toSeq_equiv_of_iso (S.toBlowupData.concat T.toBlowupData) S.toBlowupData
      hlen
      (fun i hi => eqToIso (BlowupData.concat_obj_le S.toBlowupData T.toBlowupData
        (hi.trans_eq hlen))) ?_ ?_ ?_
    · simp only [eqToIso.hom]
      rw [BlowupData.concat_isoZero_hom]
    · intro i hi
      have hilt : i < S.toBlowupData.length := lt_of_lt_of_eq hi hlen
      simp only [eqToIso.hom]
      rw [BlowupData.concat_map_lt S.toBlowupData T.toBlowupData hilt]
      simp
    · intro i hi
      have hilt : i < S.toBlowupData.length := lt_of_lt_of_eq hi hlen
      simp only [eqToIso.hom]
      rw [BlowupData.concat_center_lt S.toBlowupData T.toBlowupData hilt]
  have e1 : (S.concat T hinv).toMarkedSeq.toBlowupSeq
      = (S.toBlowupData.concat T.toBlowupData).toSeq :=
    MarkedBlowupData.toMarkedSeq_toBlowupSeq (S.concat T hinv)
  have e2 : S.toMarkedSeq.toBlowupSeq = S.toBlowupData.toSeq :=
    MarkedBlowupData.toMarkedSeq_toBlowupSeq S
  rw [e1, e2]
  exact key

theorem isStrictPullbackSeq_concat {k : Type u} [Field k] {X' X : Scheme.{u}}
    {p : X ⟶ Spec (CommRingCat.of k)} {p' : X' ⟶ Spec (CommRingCat.of k)}
    {I : X.IdealSheafData} {I' : X'.IdealSheafData} {m : ℕ}
    {E : List X.IdealSheafData} {E' : List X'.IdealSheafData} (g : X' ⟶ X)
    (S : MarkedBlowupData p I m E)
    (T : MarkedBlowupData (S.proj S.toBlowupData.length ≫ p) (S.ideal S.toBlowupData.length) m
      (S.boundary S.toBlowupData.length))
    (S' : MarkedBlowupData p' I' m E')
    (T' : MarkedBlowupData (S'.proj S'.toBlowupData.length ≫ p')
      (S'.ideal S'.toBlowupData.length) m (S'.boundary S'.toBlowupData.length))
    (hinv : IsoInvariance.{u})
    (D : StrictPullbackSeq g S'.toMarkedSeq.toBlowupSeq S.toMarkedSeq.toBlowupSeq)
    (D' : StrictPullbackSeq D.topMap T'.toMarkedSeq.toBlowupSeq T.toMarkedSeq.toBlowupSeq) :
    IsStrictPullbackSeq g ((S'.concat T' hinv).toMarkedSeq.toBlowupSeq)
      ((S.concat T hinv).toMarkedSeq.toBlowupSeq) := by
  exact _root_.Hironaka.isStrictPullbackSeq_concat (g := g) S.toBlowupData T.toBlowupData
    S'.toBlowupData T'.toBlowupData D D'

end MarkedBlowupData

end Hironaka

end
