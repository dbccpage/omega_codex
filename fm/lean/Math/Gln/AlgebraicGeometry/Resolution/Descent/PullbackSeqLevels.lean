import Mathlib
import Gln.AlgebraicGeometry.Resolution.Blowup.BlowupBasic
import Gln.AlgebraicGeometry.Resolution.Blowup.BlowupGlobal
import Gln.AlgebraicGeometry.Resolution.Blowup.Sequence
import Gln.AlgebraicGeometry.Resolution.Descent.FlatBaseChangeSeq
import Gln.AlgebraicGeometry.Resolution.Principalization.Seq.MarkedSeq
import Gln.AlgebraicGeometry.Resolution.Statement

universe u

open CategoryTheory AlgebraicGeometry CategoryTheory.Limits Opposite

namespace Hironaka

namespace BlowupSeq

variable {X : Scheme.{u}}

theorem pullbackMap_refl (s : BlowupSeq X) {X' : Scheme.{u}} (φ : X' ⟶ X) {i : ℕ} (h : i ≤ i) :
    s.pullbackMap φ h = 𝟙 (pullback φ (s.structMap i)) := by
  refine pullback.hom_ext ?_ ?_
  · rw [s.pullbackMap_fst, Category.id_comp]
  · rw [s.pullbackMap_snd, s.down_refl_eq_id, Category.comp_id, Category.id_comp]

theorem pullbackMap_trans (s : BlowupSeq X) {X' : Scheme.{u}} (φ : X' ⟶ X) {i j l : ℕ}
    (hij : i ≤ j) (hjl : j ≤ l) :
    s.pullbackMap φ hjl ≫ s.pullbackMap φ hij = s.pullbackMap φ (hij.trans hjl) := by
  refine pullback.hom_ext ?_ ?_
  · rw [Category.assoc, s.pullbackMap_fst, s.pullbackMap_fst, s.pullbackMap_fst]
  · rw [Category.assoc, s.pullbackMap_snd, ← Category.assoc, s.pullbackMap_snd, Category.assoc,
      s.down_trans, s.pullbackMap_snd]

private theorem isIso_pullbackMap_aux (s : BlowupSeq X) {X' : Scheme.{u}} (φ : X' ⟶ X) (n : ℕ) :
    ∀ (k : ℕ) (h : n ≤ n + k),
      (∀ m, n ≤ m → m < n + k → IsIso (s.pullbackMap φ (Nat.le_succ m))) →
      IsIso (s.pullbackMap φ h) := by
  intro k
  induction k with
  | zero =>
      intro h _
      have hid : s.pullbackMap φ h = 𝟙 (pullback φ (s.structMap n)) := s.pullbackMap_refl φ h
      rw [hid]
      infer_instance
  | succ k ih =>
      intro h hstep
      have h1 : IsIso (s.pullbackMap φ (Nat.le_add_right n k)) :=
        ih (Nat.le_add_right n k) (fun m hm hmk => hstep m hm (by omega))
      have h2 : IsIso (s.pullbackMap φ (Nat.le_succ (n + k))) :=
        hstep (n + k) (Nat.le_add_right n k) (by omega)
      have key : IsIso (s.pullbackMap φ (Nat.le_succ (n + k)) ≫
          s.pullbackMap φ (Nat.le_add_right n k)) := inferInstance
      rw [s.pullbackMap_trans φ (Nat.le_add_right n k) (Nat.le_succ (n + k))] at key
      exact key

theorem isIso_pullbackMap (s : BlowupSeq X) {X' : Scheme.{u}} (φ : X' ⟶ X) {n n' : ℕ}
    (h : n ≤ n') (hstep : ∀ m, n ≤ m → m < n' → IsIso (s.pullbackMap φ (Nat.le_succ m))) :
    IsIso (s.pullbackMap φ h) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le h
  exact isIso_pullbackMap_aux s φ n k h hstep

end BlowupSeq

private theorem idealSheafData_eq_top_of_support_empty {X : Scheme.{u}} (I : X.IdealSheafData)
    (h : ∀ x : X, x ∉ I.support) : I = ⊤ := by
  rw [← Scheme.IdealSheafData.support_eq_bot_iff]
  ext x
  simp [h x]

private theorem isPullback_of_iso {P Z A A' : Scheme.{u}} (f : A' ⟶ A) (h : Z ⟶ A)
    (ε : P ≅ pullback f h) {a : P ⟶ Z} {b : P ⟶ A'}
    (ha : ε.hom ≫ pullback.snd f h = a) (hb : ε.hom ≫ pullback.fst f h = b) :
    IsPullback a b h f := by
  refine (IsPullback.of_iso_pullback ⟨?_⟩ ε hb ha).flip
  rw [← ha, ← hb, Category.assoc, Category.assoc, pullback.condition]

theorem IsPullbackSeq.exists_reindexing {A A' : Scheme.{u}} (f : A' ⟶ A)
    [AlgebraicGeometry.Flat f] {t' : BlowupSeq A'} {t : BlowupSeq A}
    (hpb : IsPullbackSeq f t' t) :
    ∃ (σ : ℕ → ℕ) (g : ∀ j, j ≤ t'.length → (t'.obj j ⟶ t.obj (σ j))),
      (∀ j, j < t'.length → σ j < t.length) ∧
      (∀ j, j < t'.length → σ j < σ (j + 1)) ∧
      σ t'.length = t.length ∧
      (∀ (j : ℕ) (hj : j ≤ t'.length),
        IsPullback (g j hj) (t'.structMap j) (t.structMap (σ j)) f) ∧
      (∀ (j : ℕ) (hj : j ≤ t'.length) (i : ℕ) (hi : i ≤ σ j),
        (∀ m, i ≤ m → m < σ j → ∀ j', j' < t'.length → σ j' ≠ m) →
        IsPullback (g j hj ≫ t.down hi) (t'.structMap j) (t.structMap i) f) ∧
      (∀ (j : ℕ) (hj : j < t'.length) (hσ : σ j + 1 ≤ σ (j + 1)),
        IsPullback (g (j + 1) (Nat.succ_le_of_lt hj) ≫ t.down hσ) (t'.blowupMap j)
          (t.blowupMap (σ j)) (g j (Nat.le_of_lt hj))) ∧
      (∀ (j : ℕ) (hj : j < t'.length),
        t'.center j = (t.center (σ j)).comap (g j (Nat.le_of_lt hj))) ∧
      (∀ i, i < t.length → (∀ j, j < t'.length → σ j ≠ i) →
        ∀ (P : Scheme.{u}) (q : P ⟶ t.obj i) (p : P ⟶ A'),
          IsPullback q p (t.structMap i) f → (t.center i).comap q = ⊤) := by
  obtain ⟨r, e, hrlt, hrmono, hrlen, hsupp, hfst, hblow, descentField1⟩ := hpb
  have hmono : ∀ i j : ℕ, j ≤ t'.length → i ≤ j → r i ≤ r j := by
    intro i j hj hij
    rcases eq_or_lt_of_le hij with rfl | hlt
    · exact le_rfl
    · exact (hrmono i j hj hlt).le
  have hrle : ∀ j : ℕ, j ≤ t'.length → r j ≤ t.length := by
    intro j hj
    rcases eq_or_lt_of_le hj with rfl | hlt
    · exact le_of_eq hrlen
    · exact (hrlt j hlt).le
  have htop : ∀ m : ℕ, m < t.length → (∀ j', j' < t'.length → r j' ≠ m) →
      (t.center m).comap (pullback.snd f (t.structMap m)) = ⊤ := by
    intro m hm hskip
    refine idealSheafData_eq_top_of_support_empty _ ?_
    intro x hx
    obtain ⟨j', hj', hrj'⟩ := (hsupp m hm).mp ⟨x, hx⟩
    exact hskip j' hj' hrj'
  have hiso : ∀ m : ℕ, m < t.length → (∀ j', j' < t'.length → r j' ≠ m) →
      IsIso (t.pullbackMap f (Nat.le_succ m)) := by
    intro m hm hskip
    have hb := (t.baseChangeSeq f).isBlowup_blowupMap m hm
    rw [BlowupSeq.baseChangeSeq_blowupMap, BlowupSeq.baseChangeSeq_center,
      htop m hm hskip] at hb
    exact hb.isIso_top
  have hD : ∀ (j : ℕ) (hj : j ≤ t'.length),
      IsPullback ((e j hj).hom ≫ pullback.snd f (t.structMap (r j))) (t'.structMap j)
        (t.structMap (r j)) f := fun j hj =>
    isPullback_of_iso f (t.structMap (r j)) (e j hj) rfl (hfst j hj)
  have hE : ∀ (j : ℕ) (hj : j ≤ t'.length) (i : ℕ) (hi : i ≤ r j),
      (∀ m, i ≤ m → m < r j → ∀ j', j' < t'.length → r j' ≠ m) →
      IsPullback (((e j hj).hom ≫ pullback.snd f (t.structMap (r j))) ≫ t.down hi)
        (t'.structMap j) (t.structMap i) f := by
    intro j hj i hi hskip
    have hiso' : IsIso (t.pullbackMap f hi) := by
      refine BlowupSeq.isIso_pullbackMap t f hi ?_
      intro m him hmrj
      exact hiso m (lt_of_lt_of_le hmrj (hrle j hj)) (fun j' hj' => hskip m him hmrj j' hj')
    refine isPullback_of_iso f (t.structMap i) ((e j hj) ≪≫ asIso (t.pullbackMap f hi)) ?_ ?_
    · show ((e j hj).hom ≫ t.pullbackMap f hi) ≫ pullback.snd f (t.structMap i) = _
      rw [Category.assoc, t.pullbackMap_snd, ← Category.assoc]
    · show ((e j hj).hom ≫ t.pullbackMap f hi) ≫ pullback.fst f (t.structMap i) = _
      rw [Category.assoc, t.pullbackMap_fst]
      exact hfst j hj
  have hF : ∀ (j : ℕ) (hj : j < t'.length) (hsig : r j + 1 ≤ r (j + 1)),
      IsPullback
        (((e (j + 1) (Nat.succ_le_of_lt hj)).hom ≫ pullback.snd f (t.structMap (r (j + 1))))
          ≫ t.down hsig)
        (t'.blowupMap j) (t.blowupMap (r j))
        ((e j (Nat.le_of_lt hj)).hom ≫ pullback.snd f (t.structMap (r j))) := by
    intro j hj hsig
    have hskip : ∀ m, r j + 1 ≤ m → m < r (j + 1) → ∀ j', j' < t'.length → r j' ≠ m := by
      intro m hm1 hm2 j' hj' hrj'
      rcases Nat.lt_or_ge j j' with hlt | hle
      · have h1 := hmono (j + 1) j' (le_of_lt hj') (Nat.succ_le_of_lt hlt)
        omega
      · have h1 := hmono j' j (le_of_lt hj) hle
        omega
    have s0 := hE (j + 1) (Nat.succ_le_of_lt hj) (r j + 1) hsig hskip
    rw [t'.structMap_succ j, t.structMap_succ (r j)] at s0
    have hdown : t.down hsig ≫ t.blowupMap (r j) = t.down ((Nat.le_succ (r j)).trans hsig) :=
      t.down_trans (Nat.le_succ (r j)) hsig
    have hp : (((e (j + 1) (Nat.succ_le_of_lt hj)).hom ≫
          pullback.snd f (t.structMap (r (j + 1)))) ≫ t.down hsig) ≫ t.blowupMap (r j)
        = t'.blowupMap j ≫ ((e j (Nat.le_of_lt hj)).hom ≫
          pullback.snd f (t.structMap (r j))) := by
      simp only [Category.assoc]
      rw [hdown, ← Category.assoc (t'.blowupMap j),
        hblow j hj ((Nat.le_succ (r j)).trans hsig), Category.assoc, t.pullbackMap_snd]
    exact IsPullback.of_bot s0 hp (hD j (Nat.le_of_lt hj))
  have hH : ∀ i, i < t.length → (∀ j, j < t'.length → r j ≠ i) →
      ∀ (P : Scheme.{u}) (q : P ⟶ t.obj i) (p : P ⟶ A'),
        IsPullback q p (t.structMap i) f → (t.center i).comap q = ⊤ := by
    intro i hi hskip P q p hsq
    have hw : p ≫ f = q ≫ t.structMap i := hsq.w.symm
    let u : P ⟶ pullback f (t.structMap i) := pullback.lift p q hw
    have hu2 : u ≫ pullback.snd f (t.structMap i) = q := pullback.lift_snd _ _ _
    have hcomp : (t.center i).comap q
        = ((t.center i).comap (pullback.snd f (t.structMap i))).comap u := by
      rw [← hu2]
      simp [Scheme.IdealSheafData.comap_comp]
    rw [hcomp, htop i hi hskip]
    exact Scheme.IdealSheafData.comap_top u
  exact ⟨r, fun j hj => (e j hj).hom ≫ pullback.snd f (t.structMap (r j)),
    hrlt, fun j hj => hrmono j (j + 1) hj (Nat.lt_succ_self j), hrlen, hD, hE, hF, descentField1, hH⟩

end Hironaka
