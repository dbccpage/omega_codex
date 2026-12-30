import Mathlib
import Gln.AlgebraicGeometry.Resolution.Blowup.BlowupBasic
import Gln.AlgebraicGeometry.Resolution.Blowup.Sequence
import Gln.AlgebraicGeometry.Resolution.Descent.FlatBaseChangeSeq
import Gln.AlgebraicGeometry.Resolution.ForMathlib.IdealSheafData
import Gln.AlgebraicGeometry.Resolution.Principalization.Seq.BlowupData
import Gln.AlgebraicGeometry.Resolution.Principalization.Seq.Concat
import Gln.AlgebraicGeometry.Resolution.Principalization.Seq.MarkedSeq
import Gln.AlgebraicGeometry.Resolution.Principalization.Seq.MarkedTriple
import Gln.AlgebraicGeometry.Resolution.Statement

universe u

open CategoryTheory AlgebraicGeometry CategoryTheory.Limits Opposite

noncomputable section

namespace Hironaka

namespace BlowupData

variable {X : Scheme.{u}}

def down (d : BlowupData X) {i i' : ℕ} (h : i ≤ i') : d.obj i' ⟶ d.obj i :=
  d.toSeq.down h

theorem toSeq_down (d : BlowupData X) {i i' : ℕ} (h : i ≤ i') :
    d.toSeq.down h = d.down h := rfl

theorem down_comp (d : BlowupData X) {i j l : ℕ} (hij : i ≤ j) (hjl : j ≤ l) :
    d.down hjl ≫ d.down hij = d.down (hij.trans hjl) :=
  d.toSeq.down_trans hij hjl

theorem down_refl (d : BlowupData X) (i : ℕ) : d.down (le_refl i) = 𝟙 (d.obj i) := by
  exact d.toSeq.down_refl_eq_id (le_refl i)

theorem down_succ (d : BlowupData X) (i : ℕ) : d.down (Nat.le_succ i) = d.map i := by
  have h1 : d.toSeq.blowupMap i = d.map i := d.toSeq_blowupMap i
  have h2 : d.toSeq.blowupMap i = d.toSeq.down (Nat.le_succ i) :=
    d.toSeq.blowupMap_eq_down i
  exact h2.symm.trans h1

@[reassoc]
theorem down_zero_comp_isoZero (d : BlowupData X) (n : ℕ) :
    d.down (Nat.zero_le n) ≫ d.isoZero.hom = d.proj n := by
  have h := d.toSeq.structMap_def n
  rw [BlowupData.toSeq_structMap, BlowupData.toSeq_down, BlowupData.toSeq_isoZero] at h
  exact h.symm

private theorem concatObj_shift_zero (s : BlowupData X) (t : BlowupData (s.obj s.length)) :
    (s.concat t).obj (s.length + 0) = s.obj s.length := by
  have h : s.length + 0 ≤ s.length := le_of_eq (Nat.add_zero _)
  exact (concat_obj_le s t h).trans (congrArg s.obj (Nat.add_zero _))

private theorem concatObj_shift_succ (s : BlowupData X) (t : BlowupData (s.obj s.length))
    (i : ℕ) : (s.concat t).obj (s.length + (i + 1)) = t.obj (i + 1) := by
  have h : s.length < s.length + (i + 1) := by omega
  have h2 : s.length + (i + 1) - s.length = i + 1 := by omega
  rw [concat_obj_gt s t h, h2]

def concatIso (s : BlowupData X) (t : BlowupData (s.obj s.length)) :
    ∀ i : ℕ, (s.concat t).obj (s.length + i) ≅ t.obj i
  | 0 => eqToIso (concatObj_shift_zero s t) ≪≫ t.isoZero.symm
  | (i + 1) => eqToIso (concatObj_shift_succ s t i)

private theorem concatIso_map_zero_aux {Y : Scheme.{u}} (d : BlowupData Y) {U V : Scheme.{u}}
    (h1 : U = d.obj 1) (h2 : Y = V) (h3 : V = Y) (h4 : U = d.obj 1) :
    (eqToHom h1 ≫ d.map 0 ≫ d.isoZero.hom ≫ eqToHom h2) ≫ eqToHom h3 ≫ d.isoZero.inv =
      eqToHom h4 ≫ d.map 0 := by
  subst h2
  simp

private theorem concatIso_map_succ_aux {Y : Scheme.{u}} (d : BlowupData Y) {a b : ℕ} (hab : a = b)
    {U V : Scheme.{u}} (hU : U = d.obj (a + 1)) (hV : V = d.obj a)
    (e1 : V = d.obj b) (e2 : U = d.obj (b + 1)) :
    (eqToHom hU ≫ d.map a ≫ eqToHom hV.symm) ≫ eqToHom e1 = eqToHom e2 ≫ d.map b := by
  subst hab
  subst hU
  subst hV
  simp

private theorem concatIso_map_zero (s : BlowupData X) (t : BlowupData (s.obj s.length)) :
    (s.concat t).map s.length ≫ (concatIso s t 0).hom =
      (concatIso s t 1).hom ≫ t.map 0 := by
  rw [concat_map_junction s t]
  exact concatIso_map_zero_aux t (concat_obj_succ_junction s t)
    (concat_obj_le s t (le_refl s.length)).symm (concatObj_shift_zero s t)
    (concatObj_shift_succ s t 0)

private theorem concatIso_map_succ (s : BlowupData X) (t : BlowupData (s.obj s.length)) (k : ℕ) :
    (s.concat t).map (s.length + (k + 1)) ≫ (concatIso s t (k + 1)).hom =
      (concatIso s t (k + 1 + 1)).hom ≫ t.map (k + 1) := by
  have hgt : s.length < s.length + (k + 1) := by omega
  have hab : s.length + (k + 1) - s.length = k + 1 := by omega
  rw [concat_map_gt s t hgt]
  exact concatIso_map_succ_aux t hab (concat_obj_succ_of_gt s t hgt) (concat_obj_gt s t hgt)
    (concatObj_shift_succ s t k) (concatObj_shift_succ s t (k + 1))

@[reassoc]
theorem concatIso_map (s : BlowupData X) (t : BlowupData (s.obj s.length)) (i : ℕ) :
    (s.concat t).map (s.length + i) ≫ (concatIso s t i).hom =
      (concatIso s t (i + 1)).hom ≫ t.map i := by
  cases i with
  | zero => exact concatIso_map_zero s t
  | succ k => exact concatIso_map_succ s t k

@[reassoc]
theorem concatIso_down (s : BlowupData X) (t : BlowupData (s.obj s.length)) {i i' : ℕ}
    (h : i ≤ i') :
    (s.concat t).down (Nat.add_le_add_left h s.length) ≫ (concatIso s t i).hom =
      (concatIso s t i').hom ≫ t.down h := by
  induction i', h using Nat.le_induction with
  | base =>
      rw [down_refl, down_refl, Category.id_comp, Category.comp_id]
  | succ n hn ih =>
      have e1 : (s.concat t).down (Nat.le_succ (s.length + n)) ≫
            (s.concat t).down (Nat.add_le_add_left hn s.length) =
          (s.concat t).down (Nat.add_le_add_left (Nat.le_succ_of_le hn) s.length) :=
        (s.concat t).down_comp (Nat.add_le_add_left hn s.length) (Nat.le_succ (s.length + n))
      have e2 : (s.concat t).down (Nat.le_succ (s.length + n)) =
          (s.concat t).map (s.length + n) :=
        (s.concat t).down_succ (s.length + n)
      have e3 : t.down (Nat.le_succ n) ≫ t.down hn = t.down (Nat.le_succ_of_le hn) :=
        t.down_comp hn (Nat.le_succ n)
      have e4 : t.down (Nat.le_succ n) = t.map n := t.down_succ n
      calc (s.concat t).down (Nat.add_le_add_left (Nat.le_succ_of_le hn) s.length) ≫
            (concatIso s t i).hom
          = ((s.concat t).map (s.length + n) ≫
              (s.concat t).down (Nat.add_le_add_left hn s.length)) ≫
              (concatIso s t i).hom := by
            rw [← e2, e1]
        _ = (s.concat t).map (s.length + n) ≫
              ((s.concat t).down (Nat.add_le_add_left hn s.length) ≫ (concatIso s t i).hom) :=
            Category.assoc _ _ _
        _ = (s.concat t).map (s.length + n) ≫ ((concatIso s t n).hom ≫ t.down hn) := by
            rw [ih]
        _ = ((s.concat t).map (s.length + n) ≫ (concatIso s t n).hom) ≫ t.down hn :=
            (Category.assoc _ _ _).symm
        _ = ((concatIso s t (n + 1)).hom ≫ t.map n) ≫ t.down hn := by
            rw [concatIso_map]
        _ = (concatIso s t (n + 1)).hom ≫ (t.map n ≫ t.down hn) := Category.assoc _ _ _
        _ = (concatIso s t (n + 1)).hom ≫ t.down (Nat.le_succ_of_le hn) := by
            rw [← e4, e3]

end BlowupData

structure PullbackComparison {X X' : Scheme.{u}} (φ : X' ⟶ X) (s' : BlowupSeq X')
    (s : BlowupSeq X) where
  idx : ℕ → ℕ
  map : ∀ j : ℕ, j ≤ s'.length → (s'.obj j ⟶ s.obj (idx j))
  idx_length : idx s'.length = s.length
  idx_lt : ∀ j : ℕ, j < s'.length → idx j < s.length
  idx_strictMono : ∀ j : ℕ, j < s'.length → idx j < idx (j + 1)
  isPullback : ∀ (j : ℕ) (hj : j ≤ s'.length),
    IsPullback (map j hj) (s'.structMap j) (s.structMap (idx j)) φ
  step : ∀ (j : ℕ) (hj : j < s'.length),
    s'.blowupMap j ≫ map j (le_of_lt hj) =
      map (j + 1) hj ≫ s.down (le_of_lt (idx_strictMono j hj))
  center_comap : ∀ (j : ℕ) (hj : j < s'.length),
    s'.center j = (s.center (idx j)).comap (map j (le_of_lt hj))
  center_ne_top : ∀ j : ℕ, j < s'.length → s'.center j ≠ ⊤
  omitted : ∀ (i : ℕ), i < s.length → (∀ j : ℕ, j < s'.length → idx j ≠ i) →
    ∀ z : ↥(s.obj i), z ∈ (s.center i).support → ∀ x' : ↥X',
      φ.base x' ≠ (s.structMap i).base z

namespace PullbackComparison

variable {X X' : Scheme.{u}} {φ : X' ⟶ X}

def topMap {s' : BlowupSeq X'} {s : BlowupSeq X} (c : PullbackComparison φ s' s) :
    s'.obj s'.length ⟶ s.obj s.length :=
  c.map s'.length le_rfl ≫ eqToHom (congrArg s.obj c.idx_length)

private theorem isPullback_comp_eqToHom {A B Y : Scheme.{u}} {ψ : B ⟶ A} {t : BlowupSeq A}
    {n m : ℕ} (hn : n = m) (f : Y ⟶ t.obj n) (g : Y ⟶ B)
    (h : IsPullback f g (t.structMap n) ψ) :
    IsPullback (f ≫ eqToHom (congrArg t.obj hn)) g (t.structMap m) ψ := by
  subst hn
  rw [eqToHom_refl, Category.comp_id]
  exact h

theorem topMap_isPullback {s' : BlowupSeq X'} {s : BlowupSeq X}
    (c : PullbackComparison φ s' s) :
    IsPullback c.topMap (s'.structMap s'.length) (s.structMap s.length) φ := by
  show IsPullback (c.map s'.length le_rfl ≫ eqToHom (congrArg s.obj c.idx_length))
      (s'.structMap s'.length) (s.structMap s.length) φ
  exact isPullback_comp_eqToHom c.idx_length _ _ (c.isPullback s'.length le_rfl)

private theorem idx_lt_idx_of_lt {s' : BlowupSeq X'} {s : BlowupSeq X}
    (c : PullbackComparison φ s' s) :
    ∀ i j : ℕ, j ≤ s'.length → i < j → c.idx i < c.idx j := by
  intro i j
  induction j with
  | zero => intro _ h; exact absurd h (Nat.not_lt_zero i)
  | succ n ih =>
      intro hn hij
      have hn' : n < s'.length := Nat.lt_of_succ_le hn
      have hstep : c.idx n < c.idx (n + 1) := c.idx_strictMono n hn'
      by_cases hcase : i < n
      · exact lt_trans (ih (le_of_lt hn') hcase) hstep
      · have hie : i = n := by omega
        subst hie
        exact hstep

private theorem base_pullback_condition {Y Z W : Scheme.{u}} (f : Y ⟶ W) (g : Z ⟶ W)
    (x : ↥(pullback f g)) :
    f.base ((pullback.fst f g).base x) = g.base ((pullback.snd f g).base x) := by
  have h : (pullback.fst f g ≫ f).base x = (pullback.snd f g ≫ g).base x := by
    rw [pullback.condition]
  simpa using h

private theorem exists_mem_support_of_ne_top {Y : Scheme.{u}} (J : Y.IdealSheafData) (h : J ≠ ⊤) :
    ∃ x : ↥Y, x ∈ J.support := by
  by_contra hc
  push Not at hc
  have hb : J.support = ⊥ := by
    ext y
    simpa using hc y
  exact h ((AlgebraicGeometry.Scheme.IdealSheafData.support_eq_bot_iff J).mp hb)

private def pullbackIso {s' : BlowupSeq X'} {s : BlowupSeq X} (c : PullbackComparison φ s' s)
    (i : ℕ) (hi : i ≤ s'.length) : s'.obj i ≅ pullback φ (s.structMap (c.idx i)) :=
  ((c.isPullback i hi).flip).isoPullback

private theorem pullbackIso_hom_fst {s' : BlowupSeq X'} {s : BlowupSeq X}
    (c : PullbackComparison φ s' s) (i : ℕ) (hi : i ≤ s'.length) :
    (pullbackIso c i hi).hom ≫ pullback.fst φ (s.structMap (c.idx i)) = s'.structMap i :=
  IsPullback.isoPullback_hom_fst _

private theorem pullbackIso_hom_snd {s' : BlowupSeq X'} {s : BlowupSeq X}
    (c : PullbackComparison φ s' s) (i : ℕ) (hi : i ≤ s'.length) :
    (pullbackIso c i hi).hom ≫ pullback.snd φ (s.structMap (c.idx i)) = c.map i hi :=
  IsPullback.isoPullback_hom_snd _

theorem isPullbackSeq {s' : BlowupSeq X'} {s : BlowupSeq X}
    (c : PullbackComparison φ s' s) : IsPullbackSeq φ s' s := by
  refine ⟨c.idx, fun i hi => pullbackIso c i hi, c.idx_lt, idx_lt_idx_of_lt c, c.idx_length,
    ?_, ?_, ?_, ?_⟩
  · intro i hi
    constructor
    · rintro ⟨x, hx⟩
      by_contra hcon
      push Not at hcon
      exact c.omitted i hi hcon _ (Scheme.IdealSheafData.mem_support_comap.mp hx) _
        (base_pullback_condition φ (s.structMap i) x)
    · rintro ⟨j, hj, rfl⟩
      refine exists_mem_support_of_ne_top _ ?_
      intro htop
      refine c.center_ne_top j hj ?_
      rw [c.center_comap j hj, ← pullbackIso_hom_snd c j (le_of_lt hj),
        Scheme.IdealSheafData.comap_comp, htop,
        AlgebraicGeometry.Scheme.IdealSheafData.comap_top]
  · intro i hi
    exact pullbackIso_hom_fst c i hi
  · intro i hi hr
    refine pullback.hom_ext ?_ ?_
    · rw [Category.assoc, pullbackIso_hom_fst, Category.assoc, BlowupSeq.pullbackMap_comp_fst,
        pullbackIso_hom_fst, BlowupSeq.blowupMap_eq_down, BlowupSeq.structMap_down]
    · rw [Category.assoc, pullbackIso_hom_snd, Category.assoc, BlowupSeq.pullbackMap_comp_snd,
        ← Category.assoc, pullbackIso_hom_snd]
      exact c.step i hi
  · intro i hi
    rw [pullbackIso_hom_snd]
    exact c.center_comap i hi

theorem idx_lt_data {d' : BlowupData X'} {d : BlowupData X}
    (c : PullbackComparison φ d'.toSeq d.toSeq) (j : ℕ) (hj : j < d'.length) :
    c.idx j < d.length := by
  have h : j < d'.toSeq.length := by
    rw [BlowupData.toSeq_length]
    exact hj
  have h2 := c.idx_lt j h
  rwa [BlowupData.toSeq_length] at h2

theorem idx_lt_succ_data {d' : BlowupData X'} {d : BlowupData X}
    (c : PullbackComparison φ d'.toSeq d.toSeq) (j : ℕ) (hj : j < d'.length) :
    c.idx j < c.idx (j + 1) :=
  c.idx_strictMono j (by rw [BlowupData.toSeq_length]; exact hj)

theorem idx_length_data {d' : BlowupData X'} {d : BlowupData X}
    (c : PullbackComparison φ d'.toSeq d.toSeq) : c.idx d'.length = d.length := by
  simpa only [BlowupData.toSeq_length] using c.idx_length

@[reassoc]
theorem step_data {d' : BlowupData X'} {d : BlowupData X}
    (c : PullbackComparison φ d'.toSeq d.toSeq) (j : ℕ) (hj : j < d'.length) :
    d'.map j ≫ c.map j (le_of_lt hj) =
      c.map (j + 1) hj ≫ d.down (le_of_lt (c.idx_lt_succ_data j hj)) := by
  have hj' : j < d'.toSeq.length := by
    rw [BlowupData.toSeq_length]
    exact hj
  have h := c.step j hj'
  rw [BlowupData.toSeq_blowupMap] at h
  exact h

section Concat

def concatIdx (s : BlowupData X) (t : BlowupData (s.obj s.length))
    (s' : BlowupData X') (t' : BlowupData (s'.obj s'.length))
    (c : PullbackComparison φ s'.toSeq s.toSeq)
    (e : PullbackComparison c.topMap t'.toSeq t.toSeq) (j : ℕ) : ℕ :=
  if j < s'.length then c.idx j else s.length + e.idx (j - s'.length)

theorem concatIdx_of_lt (s : BlowupData X) (t : BlowupData (s.obj s.length))
    (s' : BlowupData X') (t' : BlowupData (s'.obj s'.length))
    (c : PullbackComparison φ s'.toSeq s.toSeq)
    (e : PullbackComparison c.topMap t'.toSeq t.toSeq) (j : ℕ) (h : j < s'.length) :
    concatIdx s t s' t' c e j = c.idx j := if_pos h

theorem concatIdx_of_ge (s : BlowupData X) (t : BlowupData (s.obj s.length))
    (s' : BlowupData X') (t' : BlowupData (s'.obj s'.length))
    (c : PullbackComparison φ s'.toSeq s.toSeq)
    (e : PullbackComparison c.topMap t'.toSeq t.toSeq) (j : ℕ) (h : s'.length ≤ j) :
    concatIdx s t s' t' c e j = s.length + e.idx (j - s'.length) := if_neg (not_lt.2 h)

private theorem concatObj_idx_lt (s : BlowupData X) (t : BlowupData (s.obj s.length))
    (s' : BlowupData X') (t' : BlowupData (s'.obj s'.length))
    (c : PullbackComparison φ s'.toSeq s.toSeq)
    (e : PullbackComparison c.topMap t'.toSeq t.toSeq) (j : ℕ) (h : j < s'.length) :
    s.obj (c.idx j) = (s.concat t).obj (concatIdx s t s' t' c e j) := by
  rw [concatIdx_of_lt s t s' t' c e j h]
  exact (BlowupData.concat_obj_le s t (le_of_lt (c.idx_lt_data j h))).symm

private theorem concatObj_shift_dom (s' : BlowupData X') (t' : BlowupData (s'.obj s'.length))
    (j : ℕ) (h : s'.length ≤ j) :
    (s'.concat t').obj j = (s'.concat t').obj (s'.length + (j - s'.length)) := by
  have h2 : s'.length + (j - s'.length) = j := by omega
  rw [h2]

private theorem concatObj_idx_ge (s : BlowupData X) (t : BlowupData (s.obj s.length))
    (s' : BlowupData X') (t' : BlowupData (s'.obj s'.length))
    (c : PullbackComparison φ s'.toSeq s.toSeq)
    (e : PullbackComparison c.topMap t'.toSeq t.toSeq) (j : ℕ) (h : s'.length ≤ j) :
    (s.concat t).obj (s.length + e.idx (j - s'.length)) =
      (s.concat t).obj (concatIdx s t s' t' c e j) := by
  rw [concatIdx_of_ge s t s' t' c e j h]

private theorem concatMap_bound (s' : BlowupData X') (t' : BlowupData (s'.obj s'.length))
    (j : ℕ) (hj : j ≤ s'.length + t'.length) : j - s'.length ≤ t'.length := by
  omega

def concatMapLt (s : BlowupData X) (t : BlowupData (s.obj s.length))
    (s' : BlowupData X') (t' : BlowupData (s'.obj s'.length))
    (c : PullbackComparison φ s'.toSeq s.toSeq)
    (e : PullbackComparison c.topMap t'.toSeq t.toSeq) (j : ℕ) (h : j < s'.length) :
    (s'.concat t').obj j ⟶ (s.concat t).obj (concatIdx s t s' t' c e j) :=
  eqToHom (BlowupData.concat_obj_le s' t' (le_of_lt h)) ≫ c.map j (le_of_lt h) ≫
    eqToHom (concatObj_idx_lt s t s' t' c e j h)

def concatMapGe (s : BlowupData X) (t : BlowupData (s.obj s.length))
    (s' : BlowupData X') (t' : BlowupData (s'.obj s'.length))
    (c : PullbackComparison φ s'.toSeq s.toSeq)
    (e : PullbackComparison c.topMap t'.toSeq t.toSeq) (i : ℕ) (hi : i ≤ t'.length) :
    (s'.concat t').obj (s'.length + i) ⟶ (s.concat t).obj (s.length + e.idx i) :=
  (BlowupData.concatIso s' t' i).hom ≫ e.map i hi ≫ (BlowupData.concatIso s t (e.idx i)).inv

def concatMap (s : BlowupData X) (t : BlowupData (s.obj s.length))
    (s' : BlowupData X') (t' : BlowupData (s'.obj s'.length))
    (c : PullbackComparison φ s'.toSeq s.toSeq)
    (e : PullbackComparison c.topMap t'.toSeq t.toSeq) (j : ℕ)
    (hj : j ≤ s'.length + t'.length) :
    (s'.concat t').obj j ⟶ (s.concat t).obj (concatIdx s t s' t' c e j) :=
  if h : j < s'.length then concatMapLt s t s' t' c e j h
  else
    eqToHom (concatObj_shift_dom s' t' j (not_lt.1 h)) ≫
      concatMapGe s t s' t' c e (j - s'.length) (concatMap_bound s' t' j hj) ≫
      eqToHom (concatObj_idx_ge s t s' t' c e j (not_lt.1 h))

private theorem concat_idx_length (s : BlowupData X) (t : BlowupData (s.obj s.length))
    (s' : BlowupData X') (t' : BlowupData (s'.obj s'.length))
    (c : PullbackComparison φ s'.toSeq s.toSeq)
    (e : PullbackComparison c.topMap t'.toSeq t.toSeq) :
    concatIdx s t s' t' c e (s'.length + t'.length) = s.length + t.length := by
  rw [concatIdx_of_ge s t s' t' c e (s'.length + t'.length) (Nat.le_add_right _ _)]
  have h : s'.length + t'.length - s'.length = t'.length := by omega
  rw [h, e.idx_length_data]

private theorem concat_idx_lt (s : BlowupData X) (t : BlowupData (s.obj s.length))
    (s' : BlowupData X') (t' : BlowupData (s'.obj s'.length))
    (c : PullbackComparison φ s'.toSeq s.toSeq)
    (e : PullbackComparison c.topMap t'.toSeq t.toSeq) (j : ℕ)
    (hj : j < s'.length + t'.length) :
    concatIdx s t s' t' c e j < s.length + t.length := by
  by_cases h : j < s'.length
  · rw [concatIdx_of_lt s t s' t' c e j h]
    have hc := c.idx_lt_data j h
    omega
  · have hge : s'.length ≤ j := not_lt.1 h
    rw [concatIdx_of_ge s t s' t' c e j hge]
    have hlt : j - s'.length < t'.length := by omega
    have he := e.idx_lt_data (j - s'.length) hlt
    omega

private theorem concat_idx_strictMono (s : BlowupData X) (t : BlowupData (s.obj s.length))
    (s' : BlowupData X') (t' : BlowupData (s'.obj s'.length))
    (c : PullbackComparison φ s'.toSeq s.toSeq)
    (e : PullbackComparison c.topMap t'.toSeq t.toSeq) (j : ℕ)
    (hj : j < s'.length + t'.length) :
    concatIdx s t s' t' c e j < concatIdx s t s' t' c e (j + 1) := by
  by_cases h : j < s'.length
  · rw [concatIdx_of_lt s t s' t' c e j h]
    by_cases h2 : j + 1 < s'.length
    · rw [concatIdx_of_lt s t s' t' c e (j + 1) h2]
      exact c.idx_lt_succ_data j h
    · rw [concatIdx_of_ge s t s' t' c e (j + 1) (by omega)]
      have hlt : c.idx j < s.length := c.idx_lt_data j h
      omega
  · have hge : s'.length ≤ j := by omega
    rw [concatIdx_of_ge s t s' t' c e j hge,
      concatIdx_of_ge s t s' t' c e (j + 1) (by omega)]
    have hsub : j + 1 - s'.length = (j - s'.length) + 1 := by omega
    rw [hsub]
    have hlt : j - s'.length < t'.length := by omega
    have hstep : e.idx (j - s'.length) < e.idx ((j - s'.length) + 1) :=
      e.idx_lt_succ_data (j - s'.length) hlt
    omega

private theorem isPullback_iso_hom_comp {A A' B Y Z : Scheme.{u}} (u : A' ≅ A)
    {f : A ⟶ B} {g : A ⟶ Y} {k : B ⟶ Z} {ψ : Y ⟶ Z} (h : IsPullback f g k ψ) :
    IsPullback (u.hom ≫ f) (u.hom ≫ g) k ψ := by
  have h1 : IsPullback u.hom (u.hom ≫ g) g (𝟙 Y) := IsPullback.of_horiz_isIso ⟨by simp⟩
  have h2 := h1.paste_horiz h
  simpa using h2

private theorem isPullback_comp_iso_hom {A B B' Y Z : Scheme.{u}} (v : B ≅ B')
    {f : A ⟶ B} {g : A ⟶ Y} {k : B ⟶ Z} {ψ : Y ⟶ Z} (h : IsPullback f g k ψ) :
    IsPullback (f ≫ v.hom) g (v.inv ≫ k) ψ := by
  have h1 : IsPullback v.hom k (v.inv ≫ k) (𝟙 Z) := IsPullback.of_horiz_isIso ⟨by simp⟩
  have h2 := h.paste_horiz h1
  simpa using h2

private theorem isPullback_transport {A A' B B' Y Z : Scheme.{u}} (u : A' ≅ A) (v : B ≅ B')
    {f : A ⟶ B} {g : A ⟶ Y} {k : B ⟶ Z} {ψ : Y ⟶ Z}
    {F : A' ⟶ B'} {G : A' ⟶ Y} {K : B' ⟶ Z} (h : IsPullback f g k ψ)
    (hF : F = u.hom ≫ f ≫ v.hom) (hG : G = u.hom ≫ g) (hK : K = v.inv ≫ k) :
    IsPullback F G K ψ := by
  subst hF
  subst hG
  subst hK
  exact isPullback_iso_hom_comp u (isPullback_comp_iso_hom v h)

private theorem comp_assoc_rearrange {A B C D E F : Scheme.{u}} (p : A ⟶ B) (q : B ⟶ C)
    (f : C ⟶ D) (g : D ⟶ E) (w : E ⟶ F) :
    p ≫ (q ≫ f ≫ g) ≫ w = (p ≫ q) ≫ f ≫ g ≫ w := by
  simp

private theorem concat_proj_shift_zero {Y : Scheme.{u}} (a : BlowupData Y)
    (b : BlowupData (a.obj a.length)) :
    (a.concat b).proj (a.length + 0) =
      (BlowupData.concatIso a b 0).hom ≫ b.proj 0 ≫ a.proj a.length := by
  have h1 := BlowupData.concat_proj_le a b (le_refl a.length)
  have h2 : (BlowupData.concatIso a b 0).hom =
      eqToHom (BlowupData.concatObj_shift_zero a b) ≫ b.isoZero.inv := rfl
  show (a.concat b).proj a.length =
      (BlowupData.concatIso a b 0).hom ≫ b.proj 0 ≫ a.proj a.length
  rw [h1, h2, b.proj_zero]
  simp

private theorem concat_proj_shift_succ {Y : Scheme.{u}} (a : BlowupData Y)
    (b : BlowupData (a.obj a.length)) (n : ℕ) :
    (a.concat b).proj (a.length + (n + 1)) =
      (BlowupData.concatIso a b (n + 1)).hom ≫ b.proj (n + 1) ≫ a.proj a.length := by
  have hgt : a.length < a.length + (n + 1) := by omega
  have hsub : a.length + (n + 1) - a.length = n + 1 := by omega
  have h1 := BlowupData.concat_proj_gt a b hgt
  have h2 := BlowupData.proj_congr b hsub
  have h3 : (BlowupData.concatIso a b (n + 1)).hom =
      eqToHom (BlowupData.concatObj_shift_succ a b n) := rfl
  rw [h1, h2, h3]
  simp

private theorem concat_proj_shift {Y : Scheme.{u}} (a : BlowupData Y)
    (b : BlowupData (a.obj a.length)) (i : ℕ) :
    (a.concat b).proj (a.length + i) =
      (BlowupData.concatIso a b i).hom ≫ b.proj i ≫ a.proj a.length := by
  cases i with
  | zero => exact concat_proj_shift_zero a b
  | succ n => exact concat_proj_shift_succ a b n

private theorem concat_structMap_le {Y : Scheme.{u}} (a : BlowupData Y)
    (b : BlowupData (a.obj a.length)) {n i : ℕ} (hni : n = i) (hi : i ≤ a.length)
    (hobj : a.obj i = (a.concat b).obj n) :
    (a.concat b).toSeq.structMap n = eqToHom hobj.symm ≫ a.toSeq.structMap i := by
  subst hni
  have h1 := BlowupData.concat_proj_le a b hi
  simp only [BlowupData.toSeq_structMap, h1]
  rfl

private theorem concat_structMap_ge {Y : Scheme.{u}} (a : BlowupData Y)
    (b : BlowupData (a.obj a.length)) {n i : ℕ} (hni : n = a.length + i)
    (hobj : (a.concat b).obj n = (a.concat b).obj (a.length + i)) :
    (a.concat b).toSeq.structMap n =
      (eqToHom hobj ≫ (BlowupData.concatIso a b i).hom) ≫
        b.toSeq.structMap i ≫ a.toSeq.structMap a.length := by
  subst hni
  simp only [BlowupData.toSeq_structMap, concat_proj_shift a b i, eqToHom_refl, Category.id_comp]
  rfl

private theorem concat_isPullback (s : BlowupData X) (t : BlowupData (s.obj s.length))
    (s' : BlowupData X') (t' : BlowupData (s'.obj s'.length))
    (c : PullbackComparison φ s'.toSeq s.toSeq)
    (e : PullbackComparison c.topMap t'.toSeq t.toSeq) (j : ℕ)
    (hj : j ≤ s'.length + t'.length) :
    IsPullback (concatMap s t s' t' c e j hj) ((s'.concat t').toSeq.structMap j)
      ((s.concat t).toSeq.structMap (concatIdx s t s' t' c e j)) φ := by
  by_cases h : j < s'.length
  · have hmap : concatMap s t s' t' c e j hj = concatMapLt s t s' t' c e j h := dif_pos h
    have hidx : concatIdx s t s' t' c e j = c.idx j := concatIdx_of_lt s t s' t' c e j h
    have hobj : s.obj (c.idx j) = (s.concat t).obj (concatIdx s t s' t' c e j) :=
      concatObj_idx_lt s t s' t' c e j h
    refine isPullback_transport (eqToIso (BlowupData.concat_obj_le s' t' (le_of_lt h)))
      (eqToIso hobj) (c.isPullback j (le_of_lt h)) ?_ ?_ ?_
    · exact hmap
    · exact concat_structMap_le s' t' (show j = j from rfl) (le_of_lt h)
        (BlowupData.concat_obj_le s' t' (le_of_lt h)).symm
    · exact concat_structMap_le s t hidx (le_of_lt (c.idx_lt_data j h)) hobj
  · have hge : s'.length ≤ j := not_lt.1 h
    have hji : j = s'.length + (j - s'.length) := by omega
    have hidx : concatIdx s t s' t' c e j = s.length + e.idx (j - s'.length) :=
      concatIdx_of_ge s t s' t' c e j hge
    have hmap : concatMap s t s' t' c e j hj =
        eqToHom (concatObj_shift_dom s' t' j hge) ≫
          concatMapGe s t s' t' c e (j - s'.length) (concatMap_bound s' t' j hj) ≫
          eqToHom (concatObj_idx_ge s t s' t' c e j hge) := dif_neg h
    refine isPullback_transport
      (eqToIso (concatObj_shift_dom s' t' j hge) ≪≫
        BlowupData.concatIso s' t' (j - s'.length))
      ((BlowupData.concatIso s t (e.idx (j - s'.length))).symm ≪≫
        eqToIso (concatObj_idx_ge s t s' t' c e j hge))
      ((e.isPullback (j - s'.length) (concatMap_bound s' t' j hj)).paste_vert
        c.topMap_isPullback) ?_ ?_ ?_
    · rw [hmap]
      simp only [Iso.trans_hom, Iso.symm_hom, eqToIso.hom]
      exact comp_assoc_rearrange _ _ _ _ _
    · exact concat_structMap_ge s' t' hji (concatObj_shift_dom s' t' j hge)
    · exact concat_structMap_ge s t hidx (concatObj_idx_ge s t s' t' c e j hge).symm

private theorem comp_assoc_five {A B C D E F : Scheme.{u}}
    (f1 : A ⟶ B) (f2 : B ⟶ C) (f3 : C ⟶ D) (f4 : D ⟶ E) (f5 : E ⟶ F) :
    f1 ≫ f2 ≫ f3 ≫ f4 ≫ f5 = f1 ≫ (f2 ≫ f3) ≫ f4 ≫ f5 := by
  rw [Category.assoc]

private def lowerMap {s' : BlowupData X'} {s : BlowupData X}
    (c : PullbackComparison φ s'.toSeq s.toSeq) (j : ℕ) (hj : j ≤ s'.length) :
    s'.obj j ⟶ s.obj (c.idx j) := c.map j hj

private def upperMap {s' : BlowupData X'} {s : BlowupData X}
    {t' : BlowupData (s'.obj s'.length)} {t : BlowupData (s.obj s.length)}
    {c : PullbackComparison φ s'.toSeq s.toSeq}
    (e : PullbackComparison c.topMap t'.toSeq t.toSeq) (i : ℕ) (hi : i ≤ t'.length) :
    t'.obj i ⟶ t.obj (e.idx i) := e.map i hi

private theorem lowerMap_step {s' : BlowupData X'} {s : BlowupData X}
    (c : PullbackComparison φ s'.toSeq s.toSeq) (j : ℕ) (hj : j < s'.length) :
    s'.map j ≫ lowerMap c j (le_of_lt hj) =
      lowerMap c (j + 1) hj ≫ s.down (le_of_lt (c.idx_lt_succ_data j hj)) :=
  c.step_data j hj

private theorem lowerMap_step_assoc {s' : BlowupData X'} {s : BlowupData X}
    (c : PullbackComparison φ s'.toSeq s.toSeq) (j : ℕ) (hj : j < s'.length)
    {W : Scheme.{u}} (g : s.obj (c.idx j) ⟶ W) :
    s'.map j ≫ lowerMap c j (le_of_lt hj) ≫ g =
      lowerMap c (j + 1) hj ≫ s.down (le_of_lt (c.idx_lt_succ_data j hj)) ≫ g := by
  rw [← Category.assoc, lowerMap_step, Category.assoc]

private theorem lowerMap_congr {s' : BlowupData X'} {s : BlowupData X}
    (c : PullbackComparison φ s'.toSeq s.toSeq) {a b : ℕ} (hab : a = b)
    (ha : a ≤ s'.length) (hb : b ≤ s'.length)
    (E1 : s'.obj a = s'.obj b) (E2 : s.obj (c.idx b) = s.obj (c.idx a)) :
    lowerMap c a ha = eqToHom E1 ≫ lowerMap c b hb ≫ eqToHom E2 := by
  subst hab
  simp

private theorem topMap_eq_lowerMap {s' : BlowupData X'} {s : BlowupData X}
    (c : PullbackComparison φ s'.toSeq s.toSeq)
    (E : s.obj (c.idx s'.length) = s.obj s.length) :
    c.topMap = lowerMap c s'.length le_rfl ≫ eqToHom E := rfl

private theorem upperMap_step {s' : BlowupData X'} {s : BlowupData X}
    {t' : BlowupData (s'.obj s'.length)} {t : BlowupData (s.obj s.length)}
    {c : PullbackComparison φ s'.toSeq s.toSeq}
    (e : PullbackComparison c.topMap t'.toSeq t.toSeq) (i : ℕ) (hi : i < t'.length) :
    t'.map i ≫ upperMap e i (le_of_lt hi) =
      upperMap e (i + 1) hi ≫ t.down (le_of_lt (e.idx_lt_succ_data i hi)) :=
  e.step_data i hi

private theorem upperMap_step_assoc {s' : BlowupData X'} {s : BlowupData X}
    {t' : BlowupData (s'.obj s'.length)} {t : BlowupData (s.obj s.length)}
    {c : PullbackComparison φ s'.toSeq s.toSeq}
    (e : PullbackComparison c.topMap t'.toSeq t.toSeq) (i : ℕ) (hi : i < t'.length)
    {W : Scheme.{u}} (g : t.obj (e.idx i) ⟶ W) :
    t'.map i ≫ upperMap e i (le_of_lt hi) ≫ g =
      upperMap e (i + 1) hi ≫ t.down (le_of_lt (e.idx_lt_succ_data i hi)) ≫ g := by
  rw [← Category.assoc, upperMap_step, Category.assoc]

private theorem upperMap_zero {s' : BlowupData X'} {s : BlowupData X}
    {t' : BlowupData (s'.obj s'.length)} {t : BlowupData (s.obj s.length)}
    {c : PullbackComparison φ s'.toSeq s.toSeq}
    (e : PullbackComparison c.topMap t'.toSeq t.toSeq) :
    upperMap e 0 (Nat.zero_le _) ≫ t.down (Nat.zero_le (e.idx 0)) ≫ t.isoZero.hom =
      t'.isoZero.hom ≫ c.topMap := by
  have e1 : t.down (Nat.zero_le (e.idx 0)) ≫ t.isoZero.hom = t.toSeq.structMap (e.idx 0) :=
    (BlowupData.down_zero_comp_isoZero t (e.idx 0)).trans
      (BlowupData.toSeq_structMap t (e.idx 0)).symm
  have e2 : t'.toSeq.structMap 0 = t'.isoZero.hom :=
    (BlowupData.toSeq_structMap t' 0).trans (BlowupData.proj_zero t')
  have hw := (e.isPullback 0 (Nat.zero_le _)).w
  have A : upperMap e 0 (Nat.zero_le _) ≫ t.down (Nat.zero_le (e.idx 0)) ≫ t.isoZero.hom =
      e.map 0 (Nat.zero_le _) ≫ t.toSeq.structMap (e.idx 0) :=
    congrArg (fun g => e.map 0 (Nat.zero_le _) ≫ g) e1
  have B : t'.toSeq.structMap 0 ≫ c.topMap = t'.isoZero.hom ≫ c.topMap :=
    congrArg (fun g => g ≫ c.topMap) e2
  exact A.trans (hw.trans B)

private theorem upperMap_zero_assoc {s' : BlowupData X'} {s : BlowupData X}
    {t' : BlowupData (s'.obj s'.length)} {t : BlowupData (s.obj s.length)}
    {c : PullbackComparison φ s'.toSeq s.toSeq}
    (e : PullbackComparison c.topMap t'.toSeq t.toSeq) {W : Scheme.{u}}
    (g : s.obj s.length ⟶ W) :
    upperMap e 0 (Nat.zero_le _) ≫ t.down (Nat.zero_le (e.idx 0)) ≫ t.isoZero.hom ≫ g =
      t'.isoZero.hom ≫ c.topMap ≫ g := by
  have h := upperMap_zero e
  calc upperMap e 0 (Nat.zero_le _) ≫ t.down (Nat.zero_le (e.idx 0)) ≫ t.isoZero.hom ≫ g
      = (upperMap e 0 (Nat.zero_le _) ≫ t.down (Nat.zero_le (e.idx 0)) ≫
          t.isoZero.hom) ≫ g := by
        simp only [Category.assoc]
    _ = (t'.isoZero.hom ≫ c.topMap) ≫ g := congrArg (fun m => m ≫ g) h
    _ = t'.isoZero.hom ≫ c.topMap ≫ g := Category.assoc _ _ _

private theorem down_congr {Y : Scheme.{u}} (d : BlowupData Y) {a b a' b' : ℕ}
    (ha : a = a') (hb : b = b') (h : a ≤ b) (h' : a' ≤ b')
    (E1 : d.obj b = d.obj b') (E2 : d.obj a' = d.obj a) :
    d.down h = eqToHom E1 ≫ d.down h' ≫ eqToHom E2 := by
  subst ha
  subst hb
  simp

private theorem concat_down_le {Y : Scheme.{u}} (s : BlowupData Y)
    (t : BlowupData (s.obj s.length)) {a b : ℕ} (hab : a ≤ b) (hb : b ≤ s.length) :
    (s.concat t).down hab =
      eqToHom (BlowupData.concat_obj_le s t hb) ≫ s.down hab ≫
        eqToHom (BlowupData.concat_obj_le s t (le_trans hab hb)).symm := by
  revert hb
  induction b, hab using Nat.le_induction with
  | base =>
      intro hb
      rw [BlowupData.down_refl, BlowupData.down_refl]
      simp
  | succ m hm ih =>
      intro hb
      have hmlt : m < s.length := hb
      have hm' : m ≤ s.length := le_of_lt hmlt
      rw [← BlowupData.down_comp (s.concat t) hm (Nat.le_succ m), BlowupData.down_succ,
        BlowupData.concat_map_lt s t hmlt, ih hm', ← BlowupData.down_comp s hm (Nat.le_succ m),
        ← BlowupData.down_succ s m]
      simp

private theorem concatIso_inv_down {Y : Scheme.{u}} (s : BlowupData Y)
    (t : BlowupData (s.obj s.length)) {a b : ℕ} (h : a ≤ b) (hd : s.length + a ≤ s.length + b) :
    (BlowupData.concatIso s t b).inv ≫ (s.concat t).down hd =
      t.down h ≫ (BlowupData.concatIso s t a).inv := by
  have key := BlowupData.concatIso_down s t h
  calc (BlowupData.concatIso s t b).inv ≫ (s.concat t).down hd
      = (BlowupData.concatIso s t b).inv ≫
          ((s.concat t).down hd ≫ (BlowupData.concatIso s t a).hom) ≫
            (BlowupData.concatIso s t a).inv := by simp
    _ = (BlowupData.concatIso s t b).inv ≫
          ((BlowupData.concatIso s t b).hom ≫ t.down h) ≫
            (BlowupData.concatIso s t a).inv := by rw [key]
    _ = t.down h ≫ (BlowupData.concatIso s t a).inv := by simp

private theorem concatIso_inv_down_assoc {Y : Scheme.{u}} (s : BlowupData Y)
    (t : BlowupData (s.obj s.length)) {a b : ℕ} (h : a ≤ b) (hd : s.length + a ≤ s.length + b)
    {W : Scheme.{u}} (g : (s.concat t).obj (s.length + a) ⟶ W) :
    (BlowupData.concatIso s t b).inv ≫ (s.concat t).down hd ≫ g =
      t.down h ≫ (BlowupData.concatIso s t a).inv ≫ g := by
  rw [← Category.assoc, concatIso_inv_down s t h hd, Category.assoc]

private theorem concatIso_inv_down_junction {Y : Scheme.{u}} (s : BlowupData Y)
    (t : BlowupData (s.obj s.length)) {m i : ℕ} (hm : m ≤ s.length) (h : m ≤ s.length + i) :
    (BlowupData.concatIso s t i).inv ≫ (s.concat t).down h =
      t.down (Nat.zero_le i) ≫ t.isoZero.hom ≫ s.down hm ≫
        eqToHom (BlowupData.concat_obj_le s t hm).symm := by
  have h2 : (BlowupData.concatIso s t 0).inv =
      t.isoZero.hom ≫ eqToHom (BlowupData.concat_obj_le s t (le_refl s.length)).symm := rfl
  have h1 : (BlowupData.concatIso s t i).inv ≫ (s.concat t).down (Nat.le_add_right s.length i) =
      t.down (Nat.zero_le i) ≫ (BlowupData.concatIso s t 0).inv :=
    concatIso_inv_down s t (Nat.zero_le i) (Nat.le_add_right s.length i)
  have h3 : (s.concat t).down hm =
      eqToHom (BlowupData.concat_obj_le s t (le_refl s.length)) ≫ s.down hm ≫
        eqToHom (BlowupData.concat_obj_le s t hm).symm :=
    concat_down_le s t hm (le_refl s.length)
  calc (BlowupData.concatIso s t i).inv ≫ (s.concat t).down h
      = (BlowupData.concatIso s t i).inv ≫
          (s.concat t).down (Nat.le_add_right s.length i) ≫ (s.concat t).down hm := by
        rw [BlowupData.down_comp]
    _ = (t.down (Nat.zero_le i) ≫ (BlowupData.concatIso s t 0).inv) ≫
          (s.concat t).down hm := by
        rw [← Category.assoc, h1]
    _ = t.down (Nat.zero_le i) ≫ t.isoZero.hom ≫ s.down hm ≫
          eqToHom (BlowupData.concat_obj_le s t hm).symm := by
        rw [h2, h3]
        simp

private theorem concatIso_inv_down_junction_assoc {Y : Scheme.{u}} (s : BlowupData Y)
    (t : BlowupData (s.obj s.length)) {m i : ℕ} (hm : m ≤ s.length) (h : m ≤ s.length + i)
    {W : Scheme.{u}} (g : (s.concat t).obj m ⟶ W) :
    (BlowupData.concatIso s t i).inv ≫ (s.concat t).down h ≫ g =
      t.down (Nat.zero_le i) ≫ t.isoZero.hom ≫ s.down hm ≫
        eqToHom (BlowupData.concat_obj_le s t hm).symm ≫ g := by
  rw [← Category.assoc, concatIso_inv_down_junction s t hm h]
  simp

private theorem concatIso_zero_hom {Y : Scheme.{u}} (s : BlowupData Y)
    (t : BlowupData (s.obj s.length)) :
    (BlowupData.concatIso s t 0).hom =
      eqToHom (BlowupData.concatObj_shift_zero s t) ≫ t.isoZero.inv := rfl

private def upperConcatMap (s : BlowupData X) (t : BlowupData (s.obj s.length))
    (s' : BlowupData X') (t' : BlowupData (s'.obj s'.length))
    (c : PullbackComparison φ s'.toSeq s.toSeq)
    (e : PullbackComparison c.topMap t'.toSeq t.toSeq) (i : ℕ) (hi : i ≤ t'.length) :
    (s'.concat t').obj (s'.length + i) ⟶ (s.concat t).obj (s.length + e.idx i) :=
  (BlowupData.concatIso s' t' i).hom ≫ upperMap e i hi ≫
    (BlowupData.concatIso s t (e.idx i)).inv

private theorem upperConcatMap_congr (s : BlowupData X) (t : BlowupData (s.obj s.length))
    (s' : BlowupData X') (t' : BlowupData (s'.obj s'.length))
    (c : PullbackComparison φ s'.toSeq s.toSeq)
    (e : PullbackComparison c.topMap t'.toSeq t.toSeq) {j r q : ℕ} (hr : r = q)
    (hrle : r ≤ t'.length) (hq : q ≤ t'.length)
    (A : (s'.concat t').obj j = (s'.concat t').obj (s'.length + r))
    (B : (s.concat t).obj (s.length + e.idx r) = (s.concat t).obj (concatIdx s t s' t' c e j))
    (E1 : (s'.concat t').obj j = (s'.concat t').obj (s'.length + q))
    (E2 : (s.concat t).obj (s.length + e.idx q) =
      (s.concat t).obj (concatIdx s t s' t' c e j)) :
    eqToHom A ≫ upperConcatMap s t s' t' c e r hrle ≫ eqToHom B =
      eqToHom E1 ≫ upperConcatMap s t s' t' c e q hq ≫ eqToHom E2 := by
  subst hr
  rfl

private theorem concatMap_eq_lowerMap (s : BlowupData X) (t : BlowupData (s.obj s.length))
    (s' : BlowupData X') (t' : BlowupData (s'.obj s'.length))
    (c : PullbackComparison φ s'.toSeq s.toSeq)
    (e : PullbackComparison c.topMap t'.toSeq t.toSeq) (j : ℕ)
    (hj : j ≤ s'.length + t'.length) (h : j < s'.length)
    (A : (s'.concat t').obj j = s'.obj j)
    (B : s.obj (c.idx j) = (s.concat t).obj (concatIdx s t s' t' c e j)) :
    concatMap s t s' t' c e j hj = eqToHom A ≫ lowerMap c j (le_of_lt h) ≫ eqToHom B :=
  dif_pos h

private theorem concatMap_eq_upperConcatMap (s : BlowupData X)
    (t : BlowupData (s.obj s.length)) (s' : BlowupData X')
    (t' : BlowupData (s'.obj s'.length))
    (c : PullbackComparison φ s'.toSeq s.toSeq)
    (e : PullbackComparison c.topMap t'.toSeq t.toSeq) (j q : ℕ)
    (hj : j ≤ s'.length + t'.length) (hge : s'.length ≤ j) (hjq : j - s'.length = q)
    (hq : q ≤ t'.length)
    (E1 : (s'.concat t').obj j = (s'.concat t').obj (s'.length + q))
    (E2 : (s.concat t).obj (s.length + e.idx q) =
      (s.concat t).obj (concatIdx s t s' t' c e j)) :
    concatMap s t s' t' c e j hj =
      eqToHom E1 ≫ upperConcatMap s t s' t' c e q hq ≫ eqToHom E2 := by
  have h0 : concatMap s t s' t' c e j hj =
      eqToHom (concatObj_shift_dom s' t' j hge) ≫
        upperConcatMap s t s' t' c e (j - s'.length) (concatMap_bound s' t' j hj) ≫
        eqToHom (concatObj_idx_ge s t s' t' c e j hge) := dif_neg (not_lt.2 hge)
  exact h0.trans (upperConcatMap_congr s t s' t' c e hjq (concatMap_bound s' t' j hj) hq
    (concatObj_shift_dom s' t' j hge) (concatObj_idx_ge s t s' t' c e j hge) E1 E2)

private theorem concat_step_main (s : BlowupData X) (t : BlowupData (s.obj s.length))
    (s' : BlowupData X') (t' : BlowupData (s'.obj s'.length))
    (c : PullbackComparison φ s'.toSeq s.toSeq)
    (e : PullbackComparison c.topMap t'.toSeq t.toSeq) (j : ℕ)
    (hj : j < s'.length + t'.length)
    (hd : concatIdx s t s' t' c e j ≤ concatIdx s t s' t' c e (j + 1)) :
    (s'.concat t').map j ≫ concatMap s t s' t' c e j (le_of_lt hj) =
      concatMap s t s' t' c e (j + 1) hj ≫ (s.concat t).down hd := by
  by_cases hlt : j < s'.length
  · by_cases h1 : j + 1 < s'.length
    · have hcj : c.idx j < s.length := c.idx_lt_data j hlt
      have hc1 : c.idx (j + 1) < s.length := c.idx_lt_data (j + 1) h1
      have hmono : c.idx j ≤ c.idx (j + 1) := le_of_lt (c.idx_lt_succ_data j hlt)
      rw [BlowupData.concat_map_lt s' t' hlt,
        concatMap_eq_lowerMap s t s' t' c e j (le_of_lt hj) hlt
          (BlowupData.concat_obj_le s' t' (le_of_lt hlt))
          (concatObj_idx_lt s t s' t' c e j hlt),
        concatMap_eq_lowerMap s t s' t' c e (j + 1) hj h1
          (BlowupData.concat_obj_le s' t' (le_of_lt h1))
          (concatObj_idx_lt s t s' t' c e (j + 1) h1),
        down_congr (s.concat t) (concatIdx_of_lt s t s' t' c e j hlt)
          (concatIdx_of_lt s t s' t' c e (j + 1) h1) hd hmono
          (congrArg (s.concat t).obj (concatIdx_of_lt s t s' t' c e (j + 1) h1))
          (congrArg (s.concat t).obj (concatIdx_of_lt s t s' t' c e j hlt)).symm,
        concat_down_le s t hmono (le_of_lt hc1)]
      simp [lowerMap_step_assoc c j hlt]
    · have hjn : j + 1 = s'.length := by omega
      have hcj : c.idx j < s.length := c.idx_lt_data j hlt
      have hidxlen' : c.idx s'.length = s.length := c.idx_length_data
      have hidxlen : c.idx (j + 1) = s.length := by rw [hjn]; exact hidxlen'
      have hidx0 : concatIdx s t s' t' c e j = c.idx j := concatIdx_of_lt s t s' t' c e j hlt
      have hidx1 : concatIdx s t s' t' c e (j + 1) = s.length + e.idx 0 := by
        rw [concatIdx_of_ge s t s' t' c e (j + 1) (le_of_eq hjn.symm),
          show j + 1 - s'.length = 0 by omega]
      have hdle : c.idx j ≤ s.length + e.idx 0 :=
        le_trans (le_of_lt hcj) (Nat.le_add_right _ _)
      rw [BlowupData.concat_map_lt s' t' hlt,
        concatMap_eq_lowerMap s t s' t' c e j (le_of_lt hj) hlt
          (BlowupData.concat_obj_le s' t' (le_of_lt hlt))
          (concatObj_idx_lt s t s' t' c e j hlt),
        concatMap_eq_upperConcatMap s t s' t' c e (j + 1) 0 hj (le_of_eq hjn.symm)
          (show j + 1 - s'.length = 0 by omega) (Nat.zero_le _)
          (congrArg (s'.concat t').obj (show j + 1 = s'.length + 0 by omega))
          (congrArg (s.concat t).obj hidx1.symm),
        down_congr (s.concat t) hidx0 hidx1 hd hdle
          (congrArg (s.concat t).obj hidx1)
          (congrArg (s.concat t).obj hidx0).symm]
      simp only [upperConcatMap, concatIso_zero_hom, Category.assoc, eqToHom_trans_assoc,
        eqToHom_refl, Category.id_comp]
      rw [concatIso_inv_down_junction_assoc s t (le_of_lt hcj) hdle, upperMap_zero_assoc e,
        lowerMap_step_assoc c j hlt,
        lowerMap_congr c hjn hlt le_rfl (congrArg s'.obj hjn)
          (congrArg (fun n => s.obj (c.idx n)) hjn.symm),
        down_congr s (rfl : c.idx j = c.idx j) hidxlen
          (le_of_lt (c.idx_lt_succ_data j hlt)) (le_of_lt hcj)
          (congrArg s.obj hidxlen) rfl,
        topMap_eq_lowerMap c (congrArg s.obj hidxlen')]
      simp
      all_goals exact comp_assoc_five _ _ _ _ _
  · have hge : s'.length ≤ j := not_lt.1 hlt
    obtain ⟨q, rfl⟩ : ∃ q, j = s'.length + q := ⟨j - s'.length, by omega⟩
    have hq1 : q < t'.length := by omega
    have hmono : e.idx q < e.idx (q + 1) := e.idx_lt_succ_data q hq1
    have hidxj : concatIdx s t s' t' c e (s'.length + q) = s.length + e.idx q := by
      rw [concatIdx_of_ge s t s' t' c e (s'.length + q) (Nat.le_add_right _ _),
        show s'.length + q - s'.length = q by omega]
    have hidxj1 : concatIdx s t s' t' c e (s'.length + q + 1) = s.length + e.idx (q + 1) := by
      rw [concatIdx_of_ge s t s' t' c e (s'.length + q + 1) (by omega),
        show s'.length + q + 1 - s'.length = q + 1 by omega]
    rw [concatMap_eq_upperConcatMap s t s' t' c e (s'.length + q) q (le_of_lt hj)
        (Nat.le_add_right _ _)
        (show s'.length + q - s'.length = q by omega) (le_of_lt hq1) rfl
        (congrArg (s.concat t).obj hidxj.symm),
      concatMap_eq_upperConcatMap s t s' t' c e (s'.length + q + 1) (q + 1) hj (by omega)
        (show s'.length + q + 1 - s'.length = q + 1 by omega) hq1 rfl
        (congrArg (s.concat t).obj hidxj1.symm),
      down_congr (s.concat t) hidxj hidxj1 hd
        (show s.length + e.idx q ≤ s.length + e.idx (q + 1) by omega)
        (congrArg (s.concat t).obj hidxj1) (congrArg (s.concat t).obj hidxj).symm]
    simp only [upperConcatMap, Category.assoc, eqToHom_trans_assoc, eqToHom_refl,
      Category.id_comp]
    rw [BlowupData.concatIso_map_assoc, upperMap_step_assoc e q hq1,
      concatIso_inv_down_assoc s t (le_of_lt hmono)]

private theorem concat_step (s : BlowupData X) (t : BlowupData (s.obj s.length))
    (s' : BlowupData X') (t' : BlowupData (s'.obj s'.length))
    (c : PullbackComparison φ s'.toSeq s.toSeq)
    (e : PullbackComparison c.topMap t'.toSeq t.toSeq) (j : ℕ)
    (hj : j < s'.length + t'.length) :
    (s'.concat t').toSeq.blowupMap j ≫ concatMap s t s' t' c e j (le_of_lt hj) =
      concatMap s t s' t' c e (j + 1) hj ≫
        (s.concat t).toSeq.down (le_of_lt (concat_idx_strictMono s t s' t' c e j hj)) := by
  rw [BlowupData.toSeq_blowupMap]
  exact concat_step_main s t s' t' c e j hj _

private theorem comp_comp_inv_cancel {A B C D : Scheme.{u}} (g : A ⟶ B) (m : B ⟶ C) (ι : D ≅ C) :
    (g ≫ m ≫ ι.inv) ≫ ι.hom = g ≫ m := by
  rw [Category.assoc, Category.assoc, Iso.inv_hom_id, Category.comp_id]

private theorem comp_eqToHom_cancel {A B C D : Scheme.{u}} (g : A ⟶ B) (f : B ⟶ C)
    (h1 : C = D) (h2 : D = C) :
    (g ≫ f ≫ eqToHom h1) ≫ eqToHom h2 = g ≫ f := by
  subst h1
  simp only [eqToHom_refl, Category.comp_id]

private theorem concatMapGe_comp_iso (s : BlowupData X) (t : BlowupData (s.obj s.length))
    (s' : BlowupData X') (t' : BlowupData (s'.obj s'.length))
    (c : PullbackComparison φ s'.toSeq s.toSeq)
    (e : PullbackComparison c.topMap t'.toSeq t.toSeq) (i : ℕ) (hi : i ≤ t'.length) :
    concatMapGe s t s' t' c e i hi ≫ (BlowupData.concatIso s t (e.idx i)).hom =
      (BlowupData.concatIso s' t' i).hom ≫ e.map i hi :=
  comp_comp_inv_cancel (BlowupData.concatIso s' t' i).hom (e.map i hi)
    (BlowupData.concatIso s t (e.idx i))

private theorem center_comap_eqToHom_congr {Y : Scheme.{u}} (d : BlowupData Y) {a b : ℕ}
    (hab : a = b) {W : Scheme.{u}} (hW : W = d.obj a) (hW' : W = d.obj b) :
    (d.center a).comap (eqToHom hW) = (d.center b).comap (eqToHom hW') := by
  subst hab
  rfl

private theorem center_comap_comp_congr {Y : Scheme.{u}} (d : BlowupData Y) {a b : ℕ}
    (hab : a = b) {Z Z' W : Scheme.{u}} (p : Z ⟶ Z') (f : Z' ⟶ W)
    (hW : W = d.obj a) (hW' : W = d.obj b) :
    (d.center a).comap (p ≫ f ≫ eqToHom hW) = (d.center b).comap (p ≫ f ≫ eqToHom hW') := by
  subst hab
  rfl

private theorem center_comap_post_eqToHom {Y : Scheme.{u}} (d : BlowupData Y) {a b : ℕ}
    (hab : b = a) {Z : Scheme.{u}} (v : Z ⟶ d.obj b) (q : d.obj b = d.obj a) :
    (d.center a).comap (v ≫ eqToHom q) = (d.center b).comap v := by
  subst hab
  simp

private theorem concat_center_shift (s : BlowupData X) (t : BlowupData (s.obj s.length))
    (n : ℕ) :
    (s.concat t).center (s.length + n) =
      (t.center n).comap (BlowupData.concatIso s t n).hom := by
  cases n with
  | zero =>
    refine Eq.trans (BlowupData.concat_center_junction s t) ?_
    exact (Scheme.IdealSheafData.comap_comp (t.center 0)
      (eqToHom (BlowupData.concat_obj_le s t (le_refl s.length))) t.isoZero.inv).symm
  | succ k =>
    have hlt : s.length < s.length + (k + 1) := by omega
    have hsub : s.length + (k + 1) - s.length = k + 1 := by omega
    refine Eq.trans (BlowupData.concat_center_gt s t hlt) ?_
    exact center_comap_eqToHom_congr t hsub (BlowupData.concat_obj_gt s t hlt)
      (BlowupData.concatObj_shift_succ s t k)

private theorem concatMapGe_congr (s : BlowupData X) (t : BlowupData (s.obj s.length))
    (s' : BlowupData X') (t' : BlowupData (s'.obj s'.length))
    (c : PullbackComparison φ s'.toSeq s.toSeq)
    (e : PullbackComparison c.topMap t'.toSeq t.toSeq) {a b : ℕ} (hab : a = b)
    (ha : a ≤ t'.length) (hb : b ≤ t'.length) {W : Scheme.{u}}
    (h1 : (s'.concat t').obj (s'.length + b) = (s'.concat t').obj (s'.length + a))
    (h2 : (s.concat t).obj (s.length + e.idx a) = W)
    (h2' : (s.concat t).obj (s.length + e.idx b) = W) :
    eqToHom h1 ≫ concatMapGe s t s' t' c e a ha ≫ eqToHom h2 =
      concatMapGe s t s' t' c e b hb ≫ eqToHom h2' := by
  subst hab
  rw [eqToHom_refl, Category.id_comp]

private theorem concatMap_of_lt (s : BlowupData X) (t : BlowupData (s.obj s.length))
    (s' : BlowupData X') (t' : BlowupData (s'.obj s'.length))
    (c : PullbackComparison φ s'.toSeq s.toSeq)
    (e : PullbackComparison c.topMap t'.toSeq t.toSeq) (j : ℕ)
    (hj : j ≤ s'.length + t'.length) (h : j < s'.length) :
    concatMap s t s' t' c e j hj =
      eqToHom (BlowupData.concat_obj_le s' t' (le_of_lt h)) ≫ c.map j (le_of_lt h) ≫
        eqToHom (concatObj_idx_lt s t s' t' c e j h) := dif_pos h

private theorem concat_center_comap (s : BlowupData X) (t : BlowupData (s.obj s.length))
    (s' : BlowupData X') (t' : BlowupData (s'.obj s'.length))
    (c : PullbackComparison φ s'.toSeq s.toSeq)
    (e : PullbackComparison c.topMap t'.toSeq t.toSeq) (j : ℕ)
    (hj : j < s'.length + t'.length) :
    (s'.concat t').toSeq.center j =
      ((s.concat t).toSeq.center (concatIdx s t s' t' c e j)).comap
        (concatMap s t s' t' c e j (le_of_lt hj)) := by
  show (s'.concat t').center j =
      ((s.concat t).center (concatIdx s t s' t' c e j)).comap
        (concatMap s t s' t' c e j (le_of_lt hj))
  by_cases h : j < s'.length
  · have hci : c.idx j < s.length := c.idx_lt_data j h
    have hidxA : concatIdx s t s' t' c e j = c.idx j := concatIdx_of_lt s t s' t' c e j h
    have hc : s'.center j = (s.center (c.idx j)).comap (c.map j (le_of_lt h)) :=
      c.center_comap j (by rw [BlowupData.toSeq_length]; exact h)
    have hmA : (eqToHom (BlowupData.concat_obj_le s' t' (le_of_lt h)) ≫ c.map j (le_of_lt h) ≫
          eqToHom (BlowupData.concat_obj_le s t (le_of_lt hci)).symm) ≫
          eqToHom (BlowupData.concat_obj_le s t (le_of_lt hci)) =
        eqToHom (BlowupData.concat_obj_le s' t' (le_of_lt h)) ≫ c.map j (le_of_lt h) :=
      comp_eqToHom_cancel _ _ _ _
    rw [concatMap_of_lt s t s' t' c e j (le_of_lt hj) h,
      center_comap_comp_congr (s.concat t) hidxA
        (eqToHom (BlowupData.concat_obj_le s' t' (le_of_lt h))) (c.map j (le_of_lt h))
        (concatObj_idx_lt s t s' t' c e j h)
        (BlowupData.concat_obj_le s t (le_of_lt hci)).symm,
      BlowupData.concat_center_lt s t hci, ← Scheme.IdealSheafData.comap_comp, hmA,
      BlowupData.concat_center_lt s' t' h, hc]
    exact (Scheme.IdealSheafData.comap_comp _ _ _).symm
  · have hge : s'.length ≤ j := not_lt.1 h
    obtain ⟨i, rfl⟩ : ∃ i, j = s'.length + i := ⟨j - s'.length, by omega⟩
    have hit : i < t'.length := by omega
    have hile : i ≤ t'.length := le_of_lt hit
    have hsub : s'.length + i - s'.length = i := by omega
    have hidx : concatIdx s t s' t' c e (s'.length + i) = s.length + e.idx i := by
      rw [concatIdx_of_ge s t s' t' c e (s'.length + i) hge, hsub]
    have hmapGe : concatMap s t s' t' c e (s'.length + i) (le_of_lt hj) =
        eqToHom (concatObj_shift_dom s' t' (s'.length + i) hge) ≫
          concatMapGe s t s' t' c e (s'.length + i - s'.length)
            (concatMap_bound s' t' (s'.length + i) (le_of_lt hj)) ≫
          eqToHom (concatObj_idx_ge s t s' t' c e (s'.length + i) hge) :=
      dif_neg (not_lt.2 hge)
    have hshift := concatMapGe_congr s t s' t' c e hsub
      (concatMap_bound s' t' (s'.length + i) (le_of_lt hj)) hile
      (concatObj_shift_dom s' t' (s'.length + i) hge)
      (concatObj_idx_ge s t s' t' c e (s'.length + i) hge)
      (congrArg (s.concat t).obj hidx.symm)
    have hmor : concatMapGe s t s' t' c e i hile ≫ (BlowupData.concatIso s t (e.idx i)).hom =
        (BlowupData.concatIso s' t' i).hom ≫ e.map i hile :=
      concatMapGe_comp_iso s t s' t' c e i hile
    have descentField1 : t'.center i = (t.center (e.idx i)).comap (e.map i hile) :=
      e.center_comap i (by rw [BlowupData.toSeq_length]; exact hit)
    rw [hmapGe, hshift,
      center_comap_post_eqToHom (s.concat t) hidx.symm (concatMapGe s t s' t' c e i hile)
        (congrArg (s.concat t).obj hidx.symm),
      concat_center_shift s t (e.idx i), ← Scheme.IdealSheafData.comap_comp, hmor,
      concat_center_shift s' t' i, descentField1]
    exact (Scheme.IdealSheafData.comap_comp _ _ _).symm

private theorem comap_iso_ne_top {Y Z : Scheme.{u}} (g : Y ≅ Z) (J : Z.IdealSheafData)
    (hJ : J ≠ ⊤) : J.comap g.hom ≠ ⊤ := by
  obtain ⟨x, hx⟩ := exists_mem_support_of_ne_top J hJ
  have h1 : (g.inv ≫ g.hom).base x ∈ J.support := by
    rw [g.inv_hom_id]
    simpa using hx
  have h2 : g.hom.base (g.inv.base x) ∈ J.support := by simpa using h1
  exact AlgebraicGeometry.Scheme.IdealSheafData.ne_top_of_mem_support (J.comap g.hom)
    (g.inv.base x) (AlgebraicGeometry.Scheme.IdealSheafData.mem_support_comap.mpr h2)

private theorem comap_eqToHom_ne_top {Y Z : Scheme.{u}} (h : Y = Z) (J : Z.IdealSheafData)
    (hJ : J ≠ ⊤) : J.comap (eqToHom h) ≠ ⊤ :=
  comap_iso_ne_top (eqToIso h) J hJ

private theorem concat_center_ne_top (s : BlowupData X) (t : BlowupData (s.obj s.length))
    (s' : BlowupData X') (t' : BlowupData (s'.obj s'.length))
    (c : PullbackComparison φ s'.toSeq s.toSeq)
    (e : PullbackComparison c.topMap t'.toSeq t.toSeq) (j : ℕ)
    (hj : j < s'.length + t'.length) : (s'.concat t').toSeq.center j ≠ ⊤ := by
  show (s'.concat t').center j ≠ ⊤
  rcases lt_trichotomy j s'.length with h | h | h
  · have hne : s'.center j ≠ ⊤ :=
      c.center_ne_top j (by rw [BlowupData.toSeq_length]; exact h)
    rw [BlowupData.concat_center_lt s' t' h]
    exact comap_eqToHom_ne_top _ _ hne
  · subst h
    have ht : 0 < t'.length := by omega
    have h0 : t'.center 0 ≠ ⊤ :=
      e.center_ne_top 0 (by rw [BlowupData.toSeq_length]; exact ht)
    have h2' : (t'.center 0).comap t'.isoZero.inv ≠ ⊤ :=
      comap_iso_ne_top t'.isoZero.symm (t'.center 0) h0
    rw [BlowupData.concat_center_junction s' t']
    exact comap_eqToHom_ne_top _ _ h2'
  · have hsub : j - s'.length < t'.length := by omega
    have hne : t'.center (j - s'.length) ≠ ⊤ :=
      e.center_ne_top (j - s'.length) (by rw [BlowupData.toSeq_length]; exact hsub)
    rw [BlowupData.concat_center_gt s' t' h]
    exact comap_eqToHom_ne_top _ _ hne

private theorem lift_of_isPullback {A A' Z Z' : Scheme.{u}} {p : A' ⟶ A} {q : A' ⟶ Z'}
    {f : A ⟶ Z} {g : Z' ⟶ Z} (h : IsPullback p q f g) (a : ↥A) (b : ↥Z')
    (hab : f.base a = g.base b) : ∃ a' : ↥A', p.base a' = a := by
  obtain ⟨w, hw1, _hw2⟩ := AlgebraicGeometry.Scheme.Pullback.exists_preimage_pullback a b hab
  refine ⟨h.isoPullback.inv.base w, ?_⟩
  have h2 : h.isoPullback.hom ≫ pullback.fst f g = p := h.isoPullback_hom_fst
  have key : h.isoPullback.inv ≫ p = pullback.fst f g := by
    calc h.isoPullback.inv ≫ p
        = h.isoPullback.inv ≫ h.isoPullback.hom ≫ pullback.fst f g := by rw [h2]
      _ = pullback.fst f g := by rw [Iso.inv_hom_id_assoc]
  calc p.base (h.isoPullback.inv.base w)
      = (h.isoPullback.inv ≫ p).base w := rfl
    _ = (pullback.fst f g).base w := by rw [key]
    _ = a := hw1

private theorem mem_toSeq_center {Y : Scheme.{u}} (d : BlowupData Y) (i : ℕ)
    (w : ↥(d.toSeq.obj i)) (hw : w ∈ (d.center i).support) :
    w ∈ (d.toSeq.center i).support := by
  rw [BlowupData.toSeq_center]
  exact hw

private theorem proj_shift_zero_eq {Y : Scheme.{u}} (s : BlowupData Y)
    (t : BlowupData (s.obj s.length))
    (h1 : (s.concat t).obj (s.length + 0) = s.obj (s.length + 0))
    (h2 : (s.concat t).obj (s.length + 0) = s.obj s.length) :
    eqToHom h1 ≫ s.proj (s.length + 0) = eqToHom h2 ≫ s.proj s.length := rfl

private theorem proj_shift {Y : Scheme.{u}} (s : BlowupData Y)
    (t : BlowupData (s.obj s.length)) (n : ℕ) :
    (s.concat t).proj (s.length + n) =
      (BlowupData.concatIso s t n).hom ≫ t.proj n ≫ s.proj s.length := by
  induction n with
  | zero =>
      have hA : (BlowupData.concatIso s t 0).hom ≫ t.proj 0 ≫ s.proj s.length =
          eqToHom (BlowupData.concatObj_shift_zero s t) ≫ s.proj s.length := by
        rw [concatIso_zero_hom, BlowupData.proj_zero, Category.assoc, Iso.inv_hom_id_assoc]
      exact ((BlowupData.concat_proj_le s t (le_of_eq (Nat.add_zero s.length))).trans
        (proj_shift_zero_eq s t _ _)).trans hA.symm
  | succ n ih =>
      have hs : (s.concat t).proj (s.length + (n + 1)) =
          (s.concat t).map (s.length + n) ≫ (s.concat t).proj (s.length + n) :=
        BlowupData.proj_succ (s.concat t) (s.length + n)
      rw [hs, ih, BlowupData.concatIso_map_assoc, ← Category.assoc (t.map n),
        ← BlowupData.proj_succ]

private theorem concat_omitted (s : BlowupData X) (t : BlowupData (s.obj s.length))
    (s' : BlowupData X') (t' : BlowupData (s'.obj s'.length))
    (c : PullbackComparison φ s'.toSeq s.toSeq)
    (e : PullbackComparison c.topMap t'.toSeq t.toSeq) (i : ℕ)
    (hi : i < s.length + t.length)
    (hmiss : ∀ j : ℕ, j < s'.length + t'.length → concatIdx s t s' t' c e j ≠ i)
    (z : ↥((s.concat t).toSeq.obj i)) (hz : z ∈ ((s.concat t).toSeq.center i).support)
    (x' : ↥X') :
    φ.base x' ≠ ((s.concat t).toSeq.structMap i).base z := by
  intro heq
  have hzc : z ∈ ((s.concat t).center i).support := by
    rw [BlowupData.toSeq_center] at hz
    exact hz
  have heqp : φ.base x' = ((s.concat t).proj i).base z :=
    heq.trans (congrArg (fun m : (s.concat t).toSeq.obj i ⟶ X => m.base z)
      (BlowupData.toSeq_structMap (s.concat t) i))
  by_cases hlt : i < s.length
  · have hobj : (s.concat t).obj i = s.obj i := BlowupData.concat_obj_le s t (le_of_lt hlt)
    rw [BlowupData.concat_center_lt s t hlt] at hzc
    have hzs : (eqToHom hobj).base z ∈ (s.center i).support :=
      Scheme.IdealSheafData.mem_support_comap.mp hzc
    have heq2 : φ.base x' = (s.proj i).base ((eqToHom hobj).base z) :=
      (heqp.trans (congrArg (fun m : (s.concat t).obj i ⟶ X => m.base z)
          (BlowupData.concat_proj_le s t (le_of_lt hlt)))).trans rfl
    refine c.omitted i ?_ ?_ ((eqToHom hobj).base z) ?_ x' ?_
    · rw [BlowupData.toSeq_length]
      exact hlt
    · intro j hj hji
      rw [BlowupData.toSeq_length] at hj
      exact hmiss j (by omega) ((concatIdx_of_lt s t s' t' c e j hj).trans hji)
    · exact mem_toSeq_center s i _ hzs
    · exact heq2.trans (congrArg (fun m : s.obj i ⟶ X => m.base ((eqToHom hobj).base z))
        (BlowupData.toSeq_structMap s i)).symm
  · have hge : s.length ≤ i := not_lt.1 hlt
    obtain ⟨n, rfl⟩ : ∃ n, i = s.length + n := ⟨i - s.length, by omega⟩
    have hn : n < t.length := by omega
    rw [concat_center_shift s t n] at hzc
    have hzt : ((BlowupData.concatIso s t n).hom).base z ∈ (t.center n).support :=
      Scheme.IdealSheafData.mem_support_comap.mp hzc
    have heq2 : φ.base x' =
        (s.proj s.length).base ((t.proj n).base (((BlowupData.concatIso s t n).hom).base z)) :=
      (heqp.trans (congrArg (fun m : (s.concat t).obj (s.length + n) ⟶ X => m.base z)
          (proj_shift s t n))).trans rfl
    have hsm : (s.toSeq.structMap s.toSeq.length).base
        ((t.proj n).base (((BlowupData.concatIso s t n).hom).base z)) = φ.base x' :=
      (congrArg (fun m : s.obj s.length ⟶ X =>
          m.base ((t.proj n).base (((BlowupData.concatIso s t n).hom).base z)))
        (BlowupData.toSeq_structMap s s.toSeq.length)).trans heq2.symm
    obtain ⟨a', ha'⟩ := lift_of_isPullback c.topMap_isPullback
      ((t.proj n).base (((BlowupData.concatIso s t n).hom).base z)) x' hsm
    refine e.omitted n ?_ ?_ (((BlowupData.concatIso s t n).hom).base z) ?_ a' ?_
    · rw [BlowupData.toSeq_length]
      exact hn
    · intro m hm hmn
      rw [BlowupData.toSeq_length] at hm
      refine hmiss (s'.length + m) (by omega) ?_
      rw [concatIdx_of_ge s t s' t' c e (s'.length + m) (Nat.le_add_right _ _),
        show s'.length + m - s'.length = m by omega, hmn]
    · exact mem_toSeq_center t n _ hzt
    · exact ha'.trans (congrArg (fun m : t.obj n ⟶ s.obj s.length =>
        m.base (((BlowupData.concatIso s t n).hom).base z))
        (BlowupData.toSeq_structMap t n)).symm

def concat (s : BlowupData X) (t : BlowupData (s.obj s.length))
    (s' : BlowupData X') (t' : BlowupData (s'.obj s'.length))
    (c : PullbackComparison φ s'.toSeq s.toSeq)
    (e : PullbackComparison c.topMap t'.toSeq t.toSeq) :
    PullbackComparison φ (s'.concat t').toSeq (s.concat t).toSeq where
  idx := concatIdx s t s' t' c e
  map := concatMap s t s' t' c e
  idx_length := concat_idx_length s t s' t' c e
  idx_lt := concat_idx_lt s t s' t' c e
  idx_strictMono := concat_idx_strictMono s t s' t' c e
  isPullback := concat_isPullback s t s' t' c e
  step := concat_step s t s' t' c e
  center_comap := concat_center_comap s t s' t' c e
  center_ne_top := concat_center_ne_top s t s' t' c e
  omitted := concat_omitted s t s' t' c e

end Concat

end PullbackComparison

theorem IsPullbackSeq.nonemptyPullbackComparison {X X' : Scheme.{u}} {φ : X' ⟶ X}
    {s' : BlowupSeq X'} {s : BlowupSeq X} (h : IsPullbackSeq φ s' s) :
    Nonempty (PullbackComparison φ s' s) := by
  obtain ⟨idx, e, hlt, hmono, hlen, hsup, hfst, hstep, descentField1⟩ := h
  refine ⟨{
    idx := idx
    map := fun j hj => (e j hj).hom ≫ pullback.snd φ (s.structMap (idx j))
    idx_length := hlen
    idx_lt := hlt
    idx_strictMono := fun j hj => hmono j (j + 1) hj (Nat.lt_succ_self j)
    isPullback := ?_
    step := ?_
    center_comap := ?_
    center_ne_top := ?_
    omitted := ?_ }⟩
  · intro j hj
    have hp : IsPullback ((e j hj).hom ≫ pullback.snd φ (s.structMap (idx j)))
        ((e j hj).hom ≫ pullback.fst φ (s.structMap (idx j))) (s.structMap (idx j)) φ :=
      PullbackComparison.isPullback_iso_hom_comp (e j hj)
        (IsPullback.of_hasPullback φ (s.structMap (idx j))).flip
    rw [hfst j hj] at hp
    exact hp
  · intro j hj
    have hr : idx j ≤ idx (j + 1) := le_of_lt (hmono j (j + 1) hj (Nat.lt_succ_self j))
    have hs2 : (s'.blowupMap j ≫ (e j (le_of_lt hj)).hom) ≫
          pullback.snd φ (s.structMap (idx j)) =
        ((e (j + 1) hj).hom ≫ s.pullbackMap φ hr) ≫ pullback.snd φ (s.structMap (idx j)) :=
      congrArg (fun m => m ≫ pullback.snd φ (s.structMap (idx j))) (hstep j hj hr)
    calc s'.blowupMap j ≫ ((e j (le_of_lt hj)).hom ≫ pullback.snd φ (s.structMap (idx j)))
        = (s'.blowupMap j ≫ (e j (le_of_lt hj)).hom) ≫
            pullback.snd φ (s.structMap (idx j)) := (Category.assoc _ _ _).symm
      _ = ((e (j + 1) hj).hom ≫ s.pullbackMap φ hr) ≫
            pullback.snd φ (s.structMap (idx j)) := hs2
      _ = (e (j + 1) hj).hom ≫
            (s.pullbackMap φ hr ≫ pullback.snd φ (s.structMap (idx j))) := Category.assoc _ _ _
      _ = (e (j + 1) hj).hom ≫
            (pullback.snd φ (s.structMap (idx (j + 1))) ≫ s.down hr) := by
              rw [BlowupSeq.pullbackMap_comp_snd]
      _ = ((e (j + 1) hj).hom ≫ pullback.snd φ (s.structMap (idx (j + 1)))) ≫
            s.down hr := (Category.assoc _ _ _).symm
  · exact descentField1
  · intro j hj htop
    obtain ⟨x, hx⟩ := (hsup (idx j) (hlt j hj)).mpr ⟨j, hj, rfl⟩
    refine AlgebraicGeometry.Scheme.IdealSheafData.ne_top_of_mem_support _ x hx ?_
    have h1 : (s.center (idx j)).comap
        ((e j (le_of_lt hj)).hom ≫ pullback.snd φ (s.structMap (idx j))) = ⊤ :=
      (descentField1 j hj).symm.trans htop
    have h2 : ((s.center (idx j)).comap
          ((e j (le_of_lt hj)).hom ≫ pullback.snd φ (s.structMap (idx j)))).comap
          (e j (le_of_lt hj)).inv =
        (⊤ : (s'.obj j).IdealSheafData).comap (e j (le_of_lt hj)).inv := by
      rw [h1]
    rw [← Scheme.IdealSheafData.comap_comp, Iso.inv_hom_id_assoc,
      AlgebraicGeometry.Scheme.IdealSheafData.comap_top] at h2
    exact h2
  · intro i hi hmiss z hz x' heq
    obtain ⟨w, _, hw2⟩ :=
      AlgebraicGeometry.Scheme.Pullback.exists_preimage_pullback x' z heq
    have hmem : w ∈ ((s.center i).comap (pullback.snd φ (s.structMap i))).support := by
      have hw : (pullback.snd φ (s.structMap i)).base w ∈ (s.center i).support := by
        rw [hw2]
        exact hz
      exact AlgebraicGeometry.Scheme.IdealSheafData.mem_support_comap.mpr hw
    obtain ⟨j, hj, hji⟩ := (hsup i hi).mp ⟨w, hmem⟩
    exact hmiss j hj hji

theorem isPullbackSeq_concat_marked {k : Type u} [Field k] {X X' : Scheme.{u}} (φ : X' ⟶ X)
    {p : X ⟶ Spec (CommRingCat.of k)} {I : X.IdealSheafData} {m : ℕ}
    {E : List X.IdealSheafData}
    {p' : X' ⟶ Spec (CommRingCat.of k)} {I' : X'.IdealSheafData} {m' : ℕ}
    {E' : List X'.IdealSheafData}
    (S : MarkedBlowupData p I m E)
    (T : MarkedBlowupData (S.proj S.toBlowupData.length ≫ p) (S.ideal S.toBlowupData.length) m
      (S.boundary S.toBlowupData.length))
    (S' : MarkedBlowupData p' I' m' E')
    (T' : MarkedBlowupData (S'.proj S'.toBlowupData.length ≫ p') (S'.ideal S'.toBlowupData.length)
      m' (S'.boundary S'.toBlowupData.length))
    (hinv : IsoInvariance.{u})
    (c : PullbackComparison φ S'.toBlowupData.toSeq S.toBlowupData.toSeq)
    (e : PullbackComparison c.topMap T'.toBlowupData.toSeq T.toBlowupData.toSeq) :
    IsPullbackSeq φ (S'.concat T' hinv).toMarkedSeq.toBlowupSeq
      (S.concat T hinv).toMarkedSeq.toBlowupSeq := by
  have C : PullbackComparison φ (S'.toBlowupData.concat T'.toBlowupData).toSeq
      (S.toBlowupData.concat T.toBlowupData).toSeq :=
    PullbackComparison.concat S.toBlowupData T.toBlowupData S'.toBlowupData T'.toBlowupData c e
  have h1 : (S.concat T hinv).toMarkedSeq.toBlowupSeq =
      (S.toBlowupData.concat T.toBlowupData).toSeq :=
    MarkedBlowupData.toMarkedSeq_toBlowupSeq (S.concat T hinv)
  have h2 : (S'.concat T' hinv).toMarkedSeq.toBlowupSeq =
      (S'.toBlowupData.concat T'.toBlowupData).toSeq :=
    MarkedBlowupData.toMarkedSeq_toBlowupSeq (S'.concat T' hinv)
  rw [h1, h2]
  exact C.isPullbackSeq

theorem isPullbackSeq_concat_marked_two {k k' : Type u} [Field k] [Field k']
    {X X' : Scheme.{u}} (φ : X' ⟶ X)
    {p : X ⟶ Spec (CommRingCat.of k)} {I : X.IdealSheafData} {m : ℕ}
    {E : List X.IdealSheafData}
    {p' : X' ⟶ Spec (CommRingCat.of k')} {I' : X'.IdealSheafData} {m' : ℕ}
    {E' : List X'.IdealSheafData}
    (S : MarkedBlowupData p I m E)
    (T : MarkedBlowupData (S.proj S.toBlowupData.length ≫ p) (S.ideal S.toBlowupData.length) m
      (S.boundary S.toBlowupData.length))
    (S' : MarkedBlowupData p' I' m' E')
    (T' : MarkedBlowupData (S'.proj S'.toBlowupData.length ≫ p') (S'.ideal S'.toBlowupData.length)
      m' (S'.boundary S'.toBlowupData.length))
    (hinv : IsoInvariance.{u})
    (c : PullbackComparison φ S'.toBlowupData.toSeq S.toBlowupData.toSeq)
    (e : PullbackComparison c.topMap T'.toBlowupData.toSeq T.toBlowupData.toSeq) :
    IsPullbackSeq φ (S'.concat T' hinv).toMarkedSeq.toBlowupSeq
      (S.concat T hinv).toMarkedSeq.toBlowupSeq := by
  have C : PullbackComparison φ (S'.toBlowupData.concat T'.toBlowupData).toSeq
      (S.toBlowupData.concat T.toBlowupData).toSeq :=
    PullbackComparison.concat S.toBlowupData T.toBlowupData S'.toBlowupData T'.toBlowupData c e
  have h1 : (S.concat T hinv).toMarkedSeq.toBlowupSeq =
      (S.toBlowupData.concat T.toBlowupData).toSeq :=
    MarkedBlowupData.toMarkedSeq_toBlowupSeq (S.concat T hinv)
  have h2 : (S'.concat T' hinv).toMarkedSeq.toBlowupSeq =
      (S'.toBlowupData.concat T'.toBlowupData).toSeq :=
    MarkedBlowupData.toMarkedSeq_toBlowupSeq (S'.concat T' hinv)
  rw [h1, h2]
  exact C.isPullbackSeq

end Hironaka

end
