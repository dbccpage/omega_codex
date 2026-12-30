import Mathlib
import Gln.AlgebraicGeometry.Resolution.Blowup.BlowupBasic
import Gln.AlgebraicGeometry.Resolution.Blowup.Sequence
import Gln.AlgebraicGeometry.Resolution.Statement

universe u

open CategoryTheory AlgebraicGeometry Opposite

namespace Hironaka

namespace BlowupSeq

variable {X : Scheme.{u}}

private theorem isIso_down_refl (s : BlowupSeq X) {i : ℕ} (h : i ≤ i) :
    IsIso (s.down h) := by
  have he : (homOfLE h : i ⟶ i).op = 𝟙 (Opposite.op i) := rfl
  have hid : s.down h = 𝟙 (s.obj i) := by
    rw [BlowupSeq.down_def, he]
    exact s.tower.map_id (Opposite.op i)
  rw [hid]
  infer_instance

theorem isIso_down_of_center_eq_top (s : BlowupSeq X) {a b : ℕ} (hab : a ≤ b)
    (hb : b ≤ s.length) (h : ∀ i, a ≤ i → i < b → s.center i = ⊤) :
    IsIso (s.down hab) := by
  revert hb h
  induction b, hab using Nat.le_induction with
  | base =>
    intro _ _
    exact isIso_down_refl s _
  | succ b hab ih =>
    intro hb h
    have hbl : b ≤ s.length := le_trans (Nat.le_succ b) hb
    have hlt : b < s.length := lt_of_lt_of_le (Nat.lt_succ_self b) hb
    have descentField1 : s.center b = ⊤ := h b hab (Nat.lt_succ_self b)
    have : IsIso (s.down hab) :=
      ih hbl fun i hi hib => h i hi (Nat.lt_succ_of_lt hib)
    have hB : IsBlowup (s.blowupMap b) (s.center b) := s.isBlowup_blowupMap b hlt
    rw [descentField1] at hB
    have : IsIso (s.down (Nat.le_succ b)) := by
      have h4 := hB.isIso_top
      rw [s.blowupMap_eq_down b] at h4
      exact h4
    have h3 : IsIso (s.down (Nat.le_succ b) ≫ s.down hab) := inferInstance
    rw [s.down_trans hab (Nat.le_succ b)] at h3
    exact h3

theorem exists_nextStep (s : BlowupSeq X) (a : ℕ) :
    ∃ i, a ≤ i ∧ (s.center i ≠ ⊤ ∨ s.length ≤ i) :=
  ⟨max a s.length, le_max_left _ _, Or.inr (le_max_right _ _)⟩

noncomputable def nextStep (s : BlowupSeq X) (a : ℕ) : ℕ :=
  @Nat.find _ (fun _ => Classical.propDecidable _) (s.exists_nextStep a)

theorem nextStep_spec (s : BlowupSeq X) (a : ℕ) :
    a ≤ s.nextStep a ∧ (s.center (s.nextStep a) ≠ ⊤ ∨ s.length ≤ s.nextStep a) :=
  @Nat.find_spec _ (fun _ => Classical.propDecidable _) (s.exists_nextStep a)

theorem le_nextStep (s : BlowupSeq X) (a : ℕ) : a ≤ s.nextStep a :=
  (s.nextStep_spec a).1

theorem nextStep_dichotomy (s : BlowupSeq X) (a : ℕ) :
    s.center (s.nextStep a) ≠ ⊤ ∨ s.length ≤ s.nextStep a :=
  (s.nextStep_spec a).2

theorem nextStep_le (s : BlowupSeq X) {a i : ℕ} (hi : a ≤ i)
    (h : s.center i ≠ ⊤ ∨ s.length ≤ i) : s.nextStep a ≤ i :=
  @Nat.find_min' _ (fun _ => Classical.propDecidable _) (s.exists_nextStep a) i ⟨hi, h⟩

theorem nextStep_le_length (s : BlowupSeq X) {a : ℕ} (h : a ≤ s.length) :
    s.nextStep a ≤ s.length :=
  s.nextStep_le h (Or.inr le_rfl)

theorem center_eq_top_of_lt_nextStep (s : BlowupSeq X) {a i : ℕ} (hai : a ≤ i)
    (h : i < s.nextStep a) : s.center i = ⊤ := by
  by_contra hc
  exact absurd (s.nextStep_le hai (Or.inl hc)) (not_le.mpr h)

noncomputable def retained (s : BlowupSeq X) (j : ℕ) : ℕ :=
  Nat.rec (motive := fun _ => ℕ) (s.nextStep 0) (fun _ ih => s.nextStep (ih + 1)) j

@[simp] theorem retained_zero (s : BlowupSeq X) : s.retained 0 = s.nextStep 0 := rfl

@[simp] theorem retained_succ (s : BlowupSeq X) (j : ℕ) :
    s.retained (j + 1) = s.nextStep (s.retained j + 1) := rfl

theorem retained_lt_succ (s : BlowupSeq X) (j : ℕ) : s.retained j < s.retained (j + 1) := by
  have h := s.le_nextStep (s.retained j + 1)
  rw [retained_succ]
  exact h

theorem succ_le_retained_succ (s : BlowupSeq X) (j : ℕ) :
    s.retained j + 1 ≤ s.retained (j + 1) :=
  s.retained_lt_succ j

theorem retained_strictMono (s : BlowupSeq X) : StrictMono s.retained :=
  strictMono_nat_of_lt_succ s.retained_lt_succ

theorem retained_monotone (s : BlowupSeq X) : Monotone s.retained :=
  s.retained_strictMono.monotone

theorem le_retained (s : BlowupSeq X) (j : ℕ) : j ≤ s.retained j :=
  s.retained_strictMono.le_apply

theorem retained_dichotomy (s : BlowupSeq X) (j : ℕ) :
    s.center (s.retained j) ≠ ⊤ ∨ s.length ≤ s.retained j := by
  cases j with
  | zero => exact s.nextStep_dichotomy 0
  | succ j => exact s.nextStep_dichotomy (s.retained j + 1)

theorem center_eq_top_of_lt_retained_zero (s : BlowupSeq X) {i : ℕ} (h : i < s.retained 0) :
    s.center i = ⊤ :=
  s.center_eq_top_of_lt_nextStep (Nat.zero_le i) h

theorem center_eq_top_of_retained_lt (s : BlowupSeq X) {i j : ℕ} (h1 : s.retained j < i)
    (h2 : i < s.retained (j + 1)) : s.center i = ⊤ :=
  s.center_eq_top_of_lt_nextStep h1 h2

theorem exists_length_le_retained (s : BlowupSeq X) : ∃ j, s.length ≤ s.retained j :=
  ⟨s.length, s.le_retained s.length⟩

noncomputable def prunedLength (s : BlowupSeq X) : ℕ :=
  @Nat.find _ (fun _ => Classical.propDecidable _) s.exists_length_le_retained

theorem length_le_retained_prunedLength (s : BlowupSeq X) :
    s.length ≤ s.retained s.prunedLength :=
  @Nat.find_spec _ (fun _ => Classical.propDecidable _) s.exists_length_le_retained

private theorem retained_le_length_of_forall_lt (s : BlowupSeq X) (j : ℕ)
    (h : ∀ i, i < j → s.retained i < s.length) : s.retained j ≤ s.length := by
  cases j with
  | zero =>
      show s.nextStep 0 ≤ s.length
      exact s.nextStep_le_length (Nat.zero_le _)
  | succ j =>
      have hj : s.retained j < s.length := h j (Nat.lt_succ_self j)
      show s.nextStep (s.retained j + 1) ≤ s.length
      exact s.nextStep_le_length hj

theorem retained_prunedLength (s : BlowupSeq X) : s.retained s.prunedLength = s.length := by
  refine le_antisymm (retained_le_length_of_forall_lt s s.prunedLength ?_)
    s.length_le_retained_prunedLength
  intro i hi
  have hmin := @Nat.find_min _ (fun _ => Classical.propDecidable _)
    s.exists_length_le_retained i hi
  exact not_le.mp hmin

theorem retained_lt_length (s : BlowupSeq X) {j : ℕ} (h : j < s.prunedLength) :
    s.retained j < s.length := by
  have h' : ¬ (s.length ≤ s.retained j) :=
    @Nat.find_min _ (fun _ => Classical.propDecidable _) s.exists_length_le_retained j h
  exact not_le.mp h'

theorem retained_le_length (s : BlowupSeq X) {j : ℕ} (h : j ≤ s.prunedLength) :
    s.retained j ≤ s.length := by
  cases j with
  | zero => exact s.nextStep_le_length (Nat.zero_le _)
  | succ i =>
    have hi : i < s.prunedLength := lt_of_lt_of_le (Nat.lt_succ_self i) h
    have hlt : s.retained i + 1 ≤ s.length := s.retained_lt_length hi
    exact s.nextStep_le_length hlt

theorem center_ne_top_of_lt_prunedLength (s : BlowupSeq X) {j : ℕ} (h : j < s.prunedLength) :
    s.center (s.retained j) ≠ ⊤ := by
  rcases s.retained_dichotomy j with hc | hc
  · exact hc
  · exact absurd hc (not_le.mpr (s.retained_lt_length h))

theorem isIso_down_retained_zero (s : BlowupSeq X) :
    IsIso (s.down (Nat.zero_le (s.retained 0))) := by
  refine s.isIso_down_of_center_eq_top (Nat.zero_le (s.retained 0)) ?_ ?_
  · exact s.nextStep_le_length (Nat.zero_le _)
  · intro i _ hi
    exact s.center_eq_top_of_lt_retained_zero hi

theorem isIso_down_retained_succ (s : BlowupSeq X) {j : ℕ} (h : j < s.prunedLength) :
    IsIso (s.down (s.succ_le_retained_succ j)) := by
  refine s.isIso_down_of_center_eq_top (s.succ_le_retained_succ j)
    (s.retained_le_length (Nat.succ_le_of_lt h)) ?_
  intro i hi hib
  exact s.center_eq_top_of_retained_lt (Nat.lt_of_succ_le hi) hib

noncomputable def prunedIsoZero (s : BlowupSeq X) : s.obj (s.retained 0) ≅ X :=
  haveI : IsIso (s.down (Nat.zero_le (s.retained 0))) := s.isIso_down_retained_zero
  (asIso (s.down (Nat.zero_le (s.retained 0)))).trans s.isoZero

theorem prunedIsoZero_hom (s : BlowupSeq X) :
    s.prunedIsoZero.hom = s.structMap (s.retained 0) := by
  rw [structMap_def]
  rfl

noncomputable def pruneTower (s : BlowupSeq X) : ℕᵒᵖ ⥤ Scheme.{u} :=
  (Monotone.functor s.retained_monotone).op ⋙ s.tower

private theorem prune_isBlowup_aux (s : BlowupSeq X) (i : ℕ) (hi : i < s.prunedLength) :
    IsBlowup (s.pruneTower.map (homOfLE (Nat.le_succ i)).op) (s.center (s.retained i)) := by
  have : IsIso (s.down (s.succ_le_retained_succ i)) := s.isIso_down_retained_succ hi
  have hB : IsBlowup (s.blowupMap (s.retained i)) (s.center (s.retained i)) :=
    s.isBlowup_blowupMap (s.retained i) (s.retained_lt_length hi)
  have hcomp := hB.comp_iso (asIso (s.down (s.succ_le_retained_succ i)))
  have heq : (asIso (s.down (s.succ_le_retained_succ i))).hom ≫ s.blowupMap (s.retained i)
      = s.down (s.retained_monotone (Nat.le_succ i)) := by
    rw [BlowupSeq.blowupMap_eq_down]
    exact s.down_trans (Nat.le_succ (s.retained i)) (s.succ_le_retained_succ i)
  rw [heq] at hcomp
  show IsBlowup (s.down (s.retained_monotone (Nat.le_succ i))) (s.center (s.retained i))
  exact hcomp

noncomputable def prune (s : BlowupSeq X) : BlowupSeq X where
  length := s.prunedLength
  tower := s.pruneTower
  isoZero := s.prunedIsoZero
  center := fun j => s.center (s.retained j)
  isBlowup := s.prune_isBlowup_aux

@[simp] theorem prune_length (s : BlowupSeq X) : s.prune.length = s.prunedLength := rfl

@[simp] theorem prune_obj (s : BlowupSeq X) (j : ℕ) :
    s.prune.obj j = s.obj (s.retained j) := rfl

@[simp] theorem prune_center (s : BlowupSeq X) (j : ℕ) :
    s.prune.center j = s.center (s.retained j) := rfl

theorem prune_isoZero (s : BlowupSeq X) : s.prune.isoZero = s.prunedIsoZero := rfl

theorem prune_down (s : BlowupSeq X) {j j' : ℕ} (h : j ≤ j') :
    s.prune.down h = s.down (s.retained_monotone h) := by
  rw [BlowupSeq.down_def, BlowupSeq.down_def]
  rfl

theorem prune_blowupMap (s : BlowupSeq X) (j : ℕ) :
    s.prune.blowupMap j = s.down (s.retained_monotone (Nat.le_succ j)) := by
  rw [BlowupSeq.blowupMap_eq_down, prune_down]

theorem prune_center_ne_top (s : BlowupSeq X) {j : ℕ} (h : j < s.prune.length) :
    s.prune.center j ≠ ⊤ := by
  exact s.center_ne_top_of_lt_prunedLength h

theorem prune_top (s : BlowupSeq X) : s.prune.top = s.top :=
  congrArg s.obj s.retained_prunedLength

private theorem structMap_eq_eqToHom_comp (s : BlowupSeq X) {a b : ℕ} (h : a = b) :
    s.structMap a = eqToHom (congrArg s.obj h) ≫ s.structMap b := by
  subst h
  simp

theorem prune_structMap_eq (s : BlowupSeq X) (j : ℕ) :
    s.prune.structMap j = s.structMap (s.retained j) := by
  have h0 : s.prune.isoZero.hom = s.structMap (s.retained 0) := s.prunedIsoZero_hom
  rw [structMap_def, prune_down, h0]
  exact s.structMap_down _

theorem prune_topMap (s : BlowupSeq X) :
    s.prune.topMap = eqToHom s.prune_top ≫ s.topMap := by
  have h0 : s.prune.isoZero.hom = s.structMap (s.retained 0) := s.prunedIsoZero_hom
  have h1 : s.prune.topMap = s.structMap (s.retained s.prune.length) := by
    rw [topMap_eq_structMap, structMap_def, prune_down, h0]
    exact s.structMap_down _
  rw [h1, topMap_eq_structMap]
  exact structMap_eq_eqToHom_comp s s.retained_prunedLength

theorem prune_topMap_eq_structMap (s : BlowupSeq X) :
    s.prune.topMap = s.structMap (s.retained s.prunedLength) := by
  rw [topMap_eq_structMap]
  exact s.prune_structMap_eq _

theorem eqToHom_prune_topMap (s : BlowupSeq X) :
    eqToHom s.prune_top.symm ≫ s.prune.topMap = s.topMap := by
  rw [prune_topMap, ← Category.assoc, eqToHom_trans, eqToHom_refl, Category.id_comp]

theorem prune_centersOver (s : BlowupSeq X) {S : Set X} (h : s.CentersOver S) :
    s.prune.CentersOver S := by
  intro j hj x hx
  have hx' : x ∈ (s.center (s.retained j)).support := hx
  have h2 := h (s.retained j) (s.retained_lt_length hj) x hx'
  rw [prune_structMap_eq]
  exact h2

end BlowupSeq

end Hironaka
