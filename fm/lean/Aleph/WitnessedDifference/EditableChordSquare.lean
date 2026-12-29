import WitnessedDifference.ChordSquareRepairPrice

/-!
# Editable edges on the binary chord-square

The fixed graph and natural-section criterion are those of DER-133 at Omega Codex
revision `9297a5b31b0753e3445125f261b3ecadcf39946c`. DER-133 records its legacy
source at 19L57G1 revision `217130a61a1c591d42f746f7508ffa27b6f7b03b`.
This slice adds binary edit permissions and the corresponding exact minimum. Each edge
has a binary label and an independent permission to flip it. The task is to
obtain a natural section. The comparison class is all edits supported on the
permitted edges, and the cost counts the edges flipped. A change of labels by
a vertex coboundary preserves the two face defects. An allowed edit can change them.
-/

namespace WitnessedDifference.EditableChordSquare

open ChordSquareRepairPrice FamilyClosureNaturality NaturalSectionHolonomy

def binaryGroup : Grp Bool where
  op := Bool.xor
  e := false
  inv := id
  assoc := by decide
  e_op := by decide
  op_e := by decide
  op_inv := by decide
  inv_op := by decide

structure EdgeBits where
  e01 : Bool
  e13 : Bool
  e32 : Bool
  e20 : Bool
  e03 : Bool
  deriving DecidableEq

def EdgeBits.at (w : EdgeBits) : E5 → Bool
  | .e01 => w.e01
  | .e13 => w.e13
  | .e32 => w.e32
  | .e20 => w.e20
  | .e03 => w.e03

def applyEdit (w edit : EdgeBits) : EdgeBits :=
  ⟨w.e01 ^^ edit.e01, w.e13 ^^ edit.e13, w.e32 ^^ edit.e32,
    w.e20 ^^ edit.e20, w.e03 ^^ edit.e03⟩

private def bit (b : Bool) : Nat := if b then 1 else 0

def editCost (edit : EdgeBits) : Nat :=
  bit edit.e01 + bit edit.e13 + bit edit.e32 + bit edit.e20 + bit edit.e03

private def permitsBit (permission flip : Bool) : Bool := !flip || permission

def permits (mask edit : EdgeBits) : Bool :=
  permitsBit mask.e01 edit.e01 && permitsBit mask.e13 edit.e13 &&
  permitsBit mask.e32 edit.e32 && permitsBit mask.e20 edit.e20 &&
  permitsBit mask.e03 edit.e03

def Assembles (w : EdgeBits) : Prop :=
  ∃ s : HSec (family (chord binaryGroup w.at)), HIsNatural (family (chord binaryGroup w.at)) s

def Repairs (mask w edit : EdgeBits) : Prop :=
  permits mask edit = true ∧ Assembles (applyEdit w edit)

/-- The three edge types contribute `(1,0)`, `(0,1)` and `(1,1)`. -/
structure EdgeTypes where
  first : Bool
  second : Bool
  chord : Bool

def available (mask : EdgeBits) : EdgeTypes :=
  ⟨mask.e01 || mask.e13, mask.e32 || mask.e20, mask.e03⟩

private def profile (edit : EdgeBits) : EdgeTypes :=
  ⟨edit.e01 ^^ edit.e13, edit.e32 ^^ edit.e20, edit.e03⟩

private def typeDefect (t : EdgeTypes) : Bool × Bool :=
  (t.first ^^ t.chord, t.second ^^ t.chord)

def faceDefect (w : EdgeBits) : Bool × Bool := typeDefect (profile w)

theorem faceDefect_eq_flux (w : EdgeBits) :
    faceDefect w = (flux1 binaryGroup w.at, flux2 binaryGroup w.at) := by
  change (w.e01 ^^ w.e13 ^^ w.e03, w.e32 ^^ w.e20 ^^ w.e03) =
    (w.e01 ^^ w.e13 ^^ w.e03, w.e03 ^^ w.e32 ^^ w.e20)
  simp only [Bool.xor_comm (w.e32 ^^ w.e20) w.e03, Bool.xor_assoc]

theorem assembles_iff (w : EdgeBits) : Assembles w ↔ faceDefect w = (false, false) := by
  rw [faceDefect_eq_flux]
  exact (section_iff_faces_flat binaryGroup w.at).trans (by simp [binaryGroup])

/-- The direct search uses vertex labels and the existing five edge differences. -/
theorem assembles_iff_vertex_labels (w : EdgeBits) :
    Assembles w ↔ ∃ θ : V4 → Bool, ∀ e, w.at e = d0 binaryGroup θ e := by
  rw [assembles_iff, faceDefect_eq_flux]
  constructor
  · intro h
    exact ⟨thetaOf binaryGroup w.at,
      coboundary_of_flat binaryGroup w.at (congrArg Prod.fst h) (congrArg Prod.snd h)⟩
  · rintro ⟨θ, hθ⟩
    have he : w.at = d0 binaryGroup θ := funext hθ
    rw [he, flux1_d0, flux2_d0]
    rfl

theorem faceDefect_applyEdit (w edit : EdgeBits) :
    faceDefect (applyEdit w edit) =
      ((faceDefect w).1 ^^ (faceDefect edit).1, (faceDefect w).2 ^^ (faceDefect edit).2) := by
  simp only [faceDefect, typeDefect, profile, applyEdit,
    Bool.xor_left_comm, Bool.xor_comm]

private theorem edited_defect_zero_iff (a b c d : Bool) :
    (a ^^ c, b ^^ d) = (false, false) ↔ (c, d) = (a, b) := by
  cases a <;> cases b <;> cases c <;> cases d <;> decide

theorem repair_iff (mask w edit : EdgeBits) :
    Repairs mask w edit ↔ permits mask edit = true ∧ faceDefect edit = faceDefect w := by
  unfold Repairs
  rw [assembles_iff, faceDefect_applyEdit, edited_defect_zero_iff]

/-- For a nonzero defect, first try its own type, then the other two together. -/
private def nonzeroPrice (same other₁ other₂ : Bool) : Option Nat :=
  if same then some 1 else if other₁ && other₂ then some 2 else none

def classifiedCost (defect : Bool × Bool) (types : EdgeTypes) : Option Nat :=
  match defect with
  | (false, false) => some 0
  | (true, false) => nonzeroPrice types.first types.second types.chord
  | (false, true) => nonzeroPrice types.second types.first types.chord
  | (true, true) => nonzeroPrice types.chord types.first types.second

private def permitsTypes (allowed edit : EdgeTypes) : Bool :=
  permitsBit allowed.first edit.first && permitsBit allowed.second edit.second &&
  permitsBit allowed.chord edit.chord

private def typeCost (t : EdgeTypes) : Nat := bit t.first + bit t.second + bit t.chord

private theorem pair_permission (a b x y : Bool) :
    (permitsBit a x && permitsBit b y) = true → permitsBit (a || b) (x ^^ y) = true := by
  cases a <;> cases b <;> cases x <;> cases y <;> decide

private theorem profile_permitted (mask edit : EdgeBits) (h : permits mask edit = true) :
    permitsTypes (available mask) (profile edit) = true := by
  simp only [permits, Bool.and_eq_true] at h
  rcases h with ⟨⟨⟨⟨h01, h13⟩, h32⟩, h20⟩, h03⟩
  simp only [permitsTypes, available, profile, Bool.and_eq_true]
  exact ⟨⟨pair_permission _ _ _ _ (by simpa only [Bool.and_eq_true] using And.intro h01 h13),
    pair_permission _ _ _ _ (by simpa only [Bool.and_eq_true] using And.intro h32 h20)⟩, h03⟩

private theorem bit_xor_le (a b : Bool) : bit (a ^^ b) ≤ bit a + bit b := by
  cases a <;> cases b <;> decide

private theorem profile_cost_le (edit : EdgeBits) : typeCost (profile edit) ≤ editCost edit := by
  have h₁ := bit_xor_le edit.e01 edit.e13
  have h₂ := bit_xor_le edit.e32 edit.e20
  simp only [typeCost, profile, editCost]
  omega

private def realize (mask : EdgeBits) (t : EdgeTypes) : EdgeBits :=
  ⟨t.first && mask.e01, t.first && !mask.e01, t.second && mask.e32,
    t.second && !mask.e32, t.chord⟩

private theorem realize_profile (mask : EdgeBits) (t : EdgeTypes) :
    profile (realize mask t) = t := by
  have h (x m : Bool) : ((x && m) ^^ (x && !m)) = x := by
    cases x <;> cases m <;> decide
  cases t
  simp only [profile, realize, h]

private theorem realize_cost (mask : EdgeBits) (t : EdgeTypes) :
    editCost (realize mask t) = typeCost t := by
  have h (x m : Bool) : bit (x && m) + bit (x && !m) = bit x := by
    cases x <;> cases m <;> decide
  have h₁ := h t.first mask.e01
  have h₂ := h t.second mask.e32
  simp only [editCost, realize, typeCost]
  omega

private theorem realize_permitted (mask : EdgeBits) (t : EdgeTypes)
    (h : permitsTypes (available mask) t = true) : permits mask (realize mask t) = true := by
  have splitPermission (a b x : Bool) : permitsBit (a || b) x = true →
      (permitsBit a (x && a) && permitsBit b (x && !a)) = true := by
    cases a <;> cases b <;> cases x <;> decide
  simp only [permitsTypes, available, Bool.and_eq_true] at h
  obtain ⟨⟨h₁, h₂⟩, h₃⟩ := h
  obtain ⟨ha, hb⟩ := show permitsBit mask.e01 (t.first && mask.e01) = true ∧ permitsBit mask.e13 (t.first && !mask.e01) = true by
    simpa only [Bool.and_eq_true] using splitPermission _ _ _ h₁
  obtain ⟨hc, hd⟩ := show permitsBit mask.e32 (t.second && mask.e32) = true ∧ permitsBit mask.e20 (t.second && !mask.e32) = true by
    simpa only [Bool.and_eq_true] using splitPermission _ _ _ h₂
  simp only [permits, realize, Bool.and_eq_true]
  exact ⟨⟨⟨⟨ha, hb⟩, hc⟩, hd⟩, h₃⟩

-- The finite table concerns only three binary edge types and two face bits.
private theorem reduced_lower_bound : ∀ a b p q r x y z : Bool,
    permitsTypes ⟨p, q, r⟩ ⟨x, y, z⟩ = true → typeDefect ⟨x, y, z⟩ = (a, b) →
    match classifiedCost (a, b) ⟨p, q, r⟩ with
    | none => False
    | some n => n ≤ typeCost ⟨x, y, z⟩ := by
  intro a b p q r x y z
  cases a <;> cases b <;> cases p <;> cases q <;> cases r <;>
    cases x <;> cases y <;> cases z <;>
    simp [classifiedCost, nonzeroPrice, permitsTypes, permitsBit, typeDefect, typeCost, bit]

private theorem reduced_attains : ∀ a b p q r : Bool,
    match classifiedCost (a, b) ⟨p, q, r⟩ with
    | none => True
    | some n => ∃ x y z : Bool,
        permitsTypes ⟨p, q, r⟩ ⟨x, y, z⟩ = true ∧
        typeDefect ⟨x, y, z⟩ = (a, b) ∧ typeCost ⟨x, y, z⟩ = n := by
  intro a b p q r
  cases a <;> cases b <;> cases p <;> cases q <;> cases r <;>
    simp only [classifiedCost, nonzeroPrice, Bool.true_and, Bool.false_and,
      Bool.false_eq_true, if_true, if_false] <;>
    first
    | trivial
    | exact ⟨false, false, false, by decide⟩
    | exact ⟨true, false, false, by decide⟩
    | exact ⟨false, true, false, by decide⟩
    | exact ⟨false, false, true, by decide⟩
    | exact ⟨true, true, false, by decide⟩
    | exact ⟨true, false, true, by decide⟩
    | exact ⟨false, true, true, by decide⟩

def minimumCost (mask w : EdgeBits) : Option Nat :=
  classifiedCost (faceDefect w) (available mask)

/-- The classifier returns an attained lower bound, or rules out all permitted edits. -/
theorem minimumCost_spec (mask w : EdgeBits) :
    match minimumCost mask w with
    | none => ∀ edit, ¬ Repairs mask w edit
    | some n => (∃ edit, Repairs mask w edit ∧ editCost edit = n) ∧
        ∀ edit, Repairs mask w edit → n ≤ editCost edit := by
  cases hw : faceDefect w with
  | mk a b =>
    cases hm : available mask with
    | mk p q r =>
      have hl (edit : EdgeBits) (h : Repairs mask w edit) :
          match classifiedCost (a, b) ⟨p, q, r⟩ with
          | none => False
          | some n => n ≤ typeCost (profile edit) := by
        obtain ⟨hp, hd⟩ := (repair_iff mask w edit).mp h
        have ht := profile_permitted mask edit hp
        rw [hm] at ht
        change typeDefect (profile edit) = faceDefect w at hd
        rw [hw] at hd
        cases he : profile edit with
        | mk x y z =>
          rw [he] at ht hd
          exact reduced_lower_bound a b p q r x y z ht hd
      have ha := reduced_attains a b p q r
      rw [minimumCost, hw, hm]
      cases hprice : classifiedCost (a, b) ⟨p, q, r⟩ with
      | none =>
        intro edit h
        have hbound := hl edit h
        simp only [hprice] at hbound
      | some n =>
        rw [hprice] at ha
        obtain ⟨x, y, z, hpermit, hdefect, hcost⟩ := ha
        let t : EdgeTypes := ⟨x, y, z⟩
        refine ⟨⟨realize mask t, ?_, (realize_cost mask t).trans hcost⟩, ?_⟩
        · apply (repair_iff mask w _).mpr
          refine ⟨realize_permitted mask t (hm.symm ▸ hpermit), ?_⟩
          change typeDefect (profile (realize mask t)) = faceDefect w
          rw [realize_profile, hw]
          exact hdefect
        · intro edit h
          have hbound := hl edit h
          rw [hprice] at hbound
          exact Nat.le_trans hbound (profile_cost_le edit)

def LocallyRepairable (mask w : EdgeBits) : Prop :=
  ((faceDefect w).1 = false ∨ (available mask).first = true ∨ mask.e03 = true) ∧
  ((faceDefect w).2 = false ∨ (available mask).second = true ∨ mask.e03 = true)

private def faceBit (second : Bool) (defect : Bool × Bool) : Bool :=
  if second then defect.2 else defect.1

private theorem can_flatten_face (second target : Bool) (types : EdgeTypes) :
    (target = false ∨ (if second then types.second else types.first) = true ∨
      types.chord = true) ↔
      ∃ t, permitsTypes types t = true ∧ faceBit second (typeDefect t) = target := by
  constructor
  · intro h
    rcases types with ⟨p, q, r⟩
    cases second <;> cases target <;> cases p <;> cases q <;> cases r <;>
      first
      | exact ⟨⟨false, false, false⟩, by decide⟩
      | exact ⟨⟨true, false, false⟩, by decide⟩
      | exact ⟨⟨false, true, false⟩, by decide⟩
      | exact ⟨⟨false, false, true⟩, by decide⟩
      | exfalso; revert h; decide
  · rintro ⟨⟨x, y, z⟩, hp, hd⟩
    rcases types with ⟨p, q, r⟩
    cases second <;> cases target <;> cases p <;> cases q <;> cases r <;>
      cases x <;> cases y <;> cases z <;>
      simp_all [permitsTypes, permitsBit, faceBit, typeDefect]

private theorem xor_zero_iff (a b : Bool) : (a ^^ b) = false ↔ b = a := by
  cases a <;> cases b <;> decide

private theorem face_edit (second : Bool) (mask w : EdgeBits) :
    (faceBit second (faceDefect w) = false ∨
      (if second then (available mask).second else (available mask).first) = true ∨
      mask.e03 = true) ↔
      ∃ edit, permits mask edit = true ∧ faceBit second (faceDefect (applyEdit w edit)) = false := by
  change (faceBit second (faceDefect w) = false ∨
    (if second then (available mask).second else (available mask).first) = true ∨
    (available mask).chord = true) ↔ _
  rw [can_flatten_face]
  have hzero (edit : EdgeBits) :
      faceBit second (faceDefect (applyEdit w edit)) = false ↔
        faceBit second (typeDefect (profile edit)) = faceBit second (faceDefect w) := by
    rw [faceDefect_applyEdit]
    change _ ↔ faceBit second (faceDefect edit) = faceBit second (faceDefect w)
    cases second <;> exact xor_zero_iff _ _
  constructor
  · rintro ⟨t, hp, hd⟩
    refine ⟨realize mask t, realize_permitted mask t hp, (hzero _).mpr ?_⟩
    simpa only [realize_profile] using hd
  · rintro ⟨edit, hp, hd⟩
    exact ⟨profile edit, profile_permitted mask edit hp, (hzero _).mp hd⟩

/-- Each face can choose an independent edit, including a choice about the shared chord. -/
theorem locallyRepairable_iff_separate_edits (mask w : EdgeBits) :
    LocallyRepairable mask w ↔
      (∃ edit, permits mask edit = true ∧ (faceDefect (applyEdit w edit)).1 = false) ∧
      (∃ edit, permits mask edit = true ∧ (faceDefect (applyEdit w edit)).2 = false) :=
  and_congr (face_edit false mask w) (face_edit true mask w)
private theorem local_false_green_table : ∀ a b p q r : Bool,
    (((a = false ∨ p = true ∨ r = true) ∧ (b = false ∨ q = true ∨ r = true)) ∧
      classifiedCost (a, b) ⟨p, q, r⟩ = none) ↔
      (p = false ∧ q = false ∧ r = true ∧ a ≠ b) := by decide

/-- Both faces can be repaired separately and global repair fails exactly in the
chord-only case with unequal face defects. -/
theorem local_false_green_iff (mask w : EdgeBits) :
    (LocallyRepairable mask w ∧ ¬ ∃ edit, Repairs mask w edit) ↔
      ((available mask).first = false ∧ (available mask).second = false ∧
        mask.e03 = true ∧ (faceDefect w).1 ≠ (faceDefect w).2) := by
  have hn : (¬ ∃ edit, Repairs mask w edit) ↔ minimumCost mask w = none := by
    have hs := minimumCost_spec mask w
    cases h : minimumCost mask w with
    | none =>
      rw [h] at hs
      exact ⟨fun _ => rfl, fun _ ⟨edit, hr⟩ => hs edit hr⟩
    | some n =>
      rw [h] at hs
      obtain ⟨edit, hr, _⟩ := hs.1
      exact ⟨fun no => False.elim (no ⟨edit, hr⟩), fun no => by contradiction⟩
  rw [hn]
  exact local_false_green_table (faceDefect w).1 (faceDefect w).2
    (available mask).first (available mask).second mask.e03

private def firstOuterFlip : EdgeBits := ⟨true, false, false, false, false⟩
private def secondOuterFlip : EdgeBits := ⟨false, false, true, false, false⟩
private def chordFlip : EdgeBits := ⟨false, false, false, false, true⟩
private def twoEdgeMask : EdgeBits := applyEdit chordFlip secondOuterFlip

/-- With only the chord and a second-face outer edge editable, every permitted
first flip breaks the initially flat second face. The two flips together repair it. -/
theorem repair_requires_breaking_flat_face :
    faceDefect firstOuterFlip = (true, false) ∧
    (∀ edit, permits twoEdgeMask edit = true → editCost edit = 1 →
      (faceDefect (applyEdit firstOuterFlip edit)).2 = true) ∧
    minimumCost twoEdgeMask firstOuterFlip = some 2 ∧
    Repairs twoEdgeMask firstOuterFlip twoEdgeMask := by
  refine ⟨rfl, ?_, rfl, (repair_iff _ _ _).mpr (by decide)⟩
  rintro ⟨a, b, c, d, e⟩
  cases a <;> cases b <;> cases c <;> cases d <;> cases e <;> decide

end WitnessedDifference.EditableChordSquare
