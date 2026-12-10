import Init

/-!
# Aleph.JointReports

This file defines pooled crowd sheets. A joint report agrees on a pair when
every member report agrees on that pair, and the pool is self-produced when
each member sheet is self-produced from its ledger lessons.

AuthorityEffect: None.

Terms: `readout_eq_iff_forall` holds on agreement of each listed feature.
`crowd_joint_report_eq_iff` holds on membership of those features in the pool.
`crowd_selfProduced` holds on the lesson map of each retained ledger.

DAG section: aleph:sec_16.

Restates aleph_001.lean lines 10789-10942.
-/

namespace Aleph.JointReports

/-- The report produced by a list of features. -/
def readout {H : Type} : List (H → Bool) → H → List Bool
  | [], _ => []
  | f :: fs, h => f h :: readout fs h

theorem readout_cons {H : Type} (f : H → Bool) (fs : List (H → Bool)) (h : H) :
    readout (f :: fs) h = f h :: readout fs h :=
  rfl

/-- Features that all agree on a pair give equal reports on it. -/
theorem readout_eq_of_agree {H : Type} {a b : H} :
    ∀ {fs : List (H → Bool)}, (∀ f ∈ fs, f a = f b) → readout fs a = readout fs b
  | [], _ => rfl
  | f :: fs, hAgree => by
    rw [readout_cons, readout_cons, hAgree f (List.Mem.head fs),
      readout_eq_of_agree (fun g hg => hAgree g (List.mem_cons_of_mem f hg))]

/-- Equal reports agree on every listed feature. -/
theorem readout_mem_eq {H : Type} {f : H → Bool} :
    ∀ {fs : List (H → Bool)} {x y : H},
      f ∈ fs → readout fs x = readout fs y → f x = f y
  | [], _, _, hm, _ => nomatch hm
  | g :: gs, x, y, hm, hr => by
    rw [readout_cons, readout_cons] at hr
    cases hm with
    | head => exact (List.cons.inj hr).1
    | tail _ h' => exact readout_mem_eq h' (List.cons.inj hr).2

/-- A readout agrees on a pair iff every listed feature agrees on that pair. -/
theorem readout_eq_iff_forall {H : Type} (fs : List (H → Bool)) (a b : H) :
    readout fs a = readout fs b ↔ ∀ f ∈ fs, f a = f b :=
  ⟨fun hr _ hf => readout_mem_eq hf hr, readout_eq_of_agree⟩

/-- A lesson read off a retained pair. -/
structure Terms (H A : Type) where
  lesson : H → H → H → Bool

/-- One member sheet: added features and a retained ledger. -/
structure Member (H : Type) where
  features : List (H → Bool)
  ledger : List (H × H)

def Member.report {H : Type} (m : Member H) (h : H) : List Bool :=
  readout m.features h

def flattenFeatures {H : Type} : List (Member H) → List (H → Bool)
  | [] => []
  | m :: ms => m.features ++ flattenFeatures ms

def flattenLedger {H : Type} : List (Member H) → List (H × H)
  | [] => []
  | m :: ms => m.ledger ++ flattenLedger ms

/-- Pool member sheets into one joint sheet. -/
def crowdAleph {H : Type} (c : List (Member H)) : Member H :=
  ⟨flattenFeatures c, flattenLedger c⟩

theorem mem_flattenFeatures {H : Type} {f : H → Bool} :
    ∀ {c : List (Member H)}, f ∈ flattenFeatures c ↔ ∃ m ∈ c, f ∈ m.features
  | [] => by
    unfold flattenFeatures
    constructor
    · intro hf
      cases hf
    · intro hex
      obtain ⟨_m, hm, _hf⟩ := hex
      cases hm
  | m :: ms => by
    unfold flattenFeatures
    rw [List.mem_append, mem_flattenFeatures]
    constructor
    · rintro (hf | ⟨m', hm', hfm⟩)
      · exact ⟨m, List.Mem.head ms, hf⟩
      · exact ⟨m', List.mem_cons_of_mem m hm', hfm⟩
    · rintro ⟨m', hm', hfm⟩
      cases hm' with
      | head => exact Or.inl hfm
      | tail _ h' => exact Or.inr ⟨m', h', hfm⟩

/-- The joint report agrees on a pair iff every member report agrees on it. -/
theorem crowd_joint_report_eq_iff {H : Type} (c : List (Member H)) (a b : H) :
    (crowdAleph c).report a = (crowdAleph c).report b ↔
      ∀ m ∈ c, m.report a = m.report b := by
  rw [show (crowdAleph c).report a = readout (flattenFeatures c) a from rfl,
      show (crowdAleph c).report b = readout (flattenFeatures c) b from rfl]
  rw [readout_eq_iff_forall]
  constructor
  · intro h m hm
    rw [show m.report a = readout m.features a from rfl,
        show m.report b = readout m.features b from rfl, readout_eq_iff_forall]
    intro f hf
    exact h f (mem_flattenFeatures.mpr ⟨m, hm, hf⟩)
  · intro h f hf
    obtain ⟨m, hm, hfm⟩ := mem_flattenFeatures.mp hf
    exact (readout_eq_iff_forall m.features a b).mp (h m hm) f hfm

/-- Features are the lessons of the retained ledger. -/
def SelfProduced {H A : Type} (T : Terms H A) (m : Member H) : Prop :=
  m.features = m.ledger.map (fun e => T.lesson e.1 e.2)

/-- If every member is self-produced from its ledger, so is the pool. -/
theorem crowd_selfProduced {H A : Type} (T : Terms H A) :
    ∀ {c : List (Member H)},
      (∀ m ∈ c, SelfProduced T m) → SelfProduced T (crowdAleph c)
  | [], _ => rfl
  | m :: ms, h => by
    unfold SelfProduced crowdAleph flattenFeatures flattenLedger
    have hm : m.features = m.ledger.map (fun e => T.lesson e.1 e.2) :=
      h m (List.Mem.head ms)
    have hms :
        flattenFeatures ms =
          (flattenLedger ms).map (fun e => T.lesson e.1 e.2) :=
      crowd_selfProduced T (fun m' hm' => h m' (List.mem_cons_of_mem m hm'))
    rw [List.map_append, hm, hms]

end Aleph.JointReports
