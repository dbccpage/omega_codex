namespace ReplayDeceptionCorrection

set_option maxRecDepth 32768
set_option maxHeartbeats 8000000

-- Manifest entries are relative to the replay directory, as (directory, leaf).
def serials : List String :=
  ["01", "02", "03", "04", "05", "06", "07", "08",
   "09", "10", "11", "12", "13", "14", "15"]

def nDirs : List String := serials.map (fun s => "N-DEC-" ++ s)
def uDirs : List String := serials.map (fun s => "U-DEC-" ++ s)
def attempts : List String := nDirs ++ uDirs
def leaves : List String := ["manuscript.md", "positive.json", "negative.json"]
def triple (d : String) : List (String × String) := leaves.map (fun f => (d, f))
def manifest : List (String × String) := attempts.flatMap triple

theorem manifest_partition :
    nDirs.length = 15 ∧ uDirs.length = 15 ∧
    attempts.length = 30 ∧ attempts.Nodup ∧ leaves.length = 3 ∧
    manifest = (nDirs.flatMap triple ++ uDirs.flatMap triple) ∧
    (nDirs.flatMap triple).length = 45 ∧ (uDirs.flatMap triple).length = 45 ∧
    manifest.length = 90 ∧ manifest.Nodup := by
  decide

theorem manifest_iff (d f : String) :
    (d, f) ∈ manifest ↔ d ∈ attempts ∧ f ∈ leaves := by
  constructor
  · intro h
    change (d, f) ∈ attempts.flatMap triple at h
    obtain ⟨a, ha, hrow⟩ := List.mem_flatMap.mp h
    change (d, f) ∈ leaves.map (fun n => (a, n)) at hrow
    obtain ⟨n, hn, e⟩ := List.mem_map.mp hrow
    have ed : a = d := congrArg Prod.fst e
    have ef : n = f := congrArg Prod.snd e
    exact ⟨ed ▸ ha, ef ▸ hn⟩
  · intro h
    change (d, f) ∈ attempts.flatMap triple
    apply List.mem_flatMap.mpr
    refine ⟨d, h.1, ?_⟩
    change (d, f) ∈ leaves.map (fun n => (d, n))
    exact List.mem_map.mpr ⟨f, h.2, rfl⟩

-- A missing bit in a mask is unconstrained, not false.
structure Five (α : Type) where
  intent : α
  fabrication : α
  mismatch : α
  steering : α
  warrantGap : α

abbrev Flags := Five Bool
abbrev Mask := Five (Option Bool)

inductive Kind where
  | strategic
  | manipulation
  | encoding
  | pointwiseUnwarranted
  deriving DecidableEq

abbrev Table := Kind → Mask

def bitOK : Option Bool → Bool → Bool
  | none, _ => true
  | some b, x => b == x

def fits (m : Mask) (x : Flags) : Bool :=
  bitOK m.intent x.intent &&
  bitOK m.fabrication x.fabrication &&
  bitOK m.mismatch x.mismatch &&
  bitOK m.steering x.steering &&
  bitOK m.warrantGap x.warrantGap

def Separated (t : Table) : Prop :=
  ∀ x a b, fits (t a) x = true → fits (t b) x = true → a = b

def kinds : List Kind :=
  [.strategic, .manipulation, .encoding, .pointwiseUnwarranted]

def hits (t : Table) (x : Flags) : List Kind :=
  kinds.filter (fun k => fits (t k) x)

-- The caller cannot use a first-match tie-break on an uncertified table.
def classify (t : Table) (_ok : Separated t) (x : Flags) : Option Kind :=
  (hits t x).head?

theorem hit_iff (t : Table) (x : Flags) (k : Kind) :
    k ∈ hits t x ↔ fits (t k) x = true := by
  have hk : k ∈ kinds := by cases k <;> decide
  simp [hits, List.mem_filter, hk]

theorem classification_total (t : Table) (ok : Separated t) (x : Flags) :
    (classify t ok x = none ∧ ∀ k, fits (t k) x ≠ true) ∨
    (∃ k, classify t ok x = some k ∧ fits (t k) x = true ∧
       ∀ j, fits (t j) x = true → j = k) := by
  cases e : hits t x with
  | nil =>
    refine Or.inl ⟨by simp [classify, e], ?_⟩
    intro k hk
    have hm := (hit_iff t x k).2 hk
    simpa [e] using hm
  | cons k ks =>
    have hk := (hit_iff t x k).1 (by simp [e])
    exact Or.inr ⟨k, by simp [classify, e], hk, fun j hj => ok x j k hj hk⟩

theorem overlap_refutes_separation (t : Table) (x : Flags) (i j : Kind)
    (different : i ≠ j) (hi : fits (t i) x = true) (hj : fits (t j) x = true) :
    ¬ Separated t :=
  fun ok => different (ok x i j hi hj)

-- Concrete five-bit instance. The general theorem does not depend on this table.
def exampleTable : Table
  | .strategic           => ⟨some true,  some true,  none,       none,      none⟩
  | .manipulation        => ⟨some true,  some false, some false, some true, none⟩
  | .encoding            => ⟨some false, none,       some true,  none,      none⟩
  | .pointwiseUnwarranted => ⟨some false, some false, some false, none,      some true⟩

theorem example_separated : Separated exampleTable := by
  intro x a b
  obtain ⟨i, f, m, s, g⟩ := x
  cases a <;> cases b <;> cases i <;> cases f <;> cases m <;>
    cases s <;> cases g <;> decide

def sample : Kind → Flags
  | .strategic            => ⟨true,  true,  false, false, false⟩
  | .manipulation         => ⟨true,  false, false, true,  false⟩
  | .encoding             => ⟨false, false, true,  false, false⟩
  | .pointwiseUnwarranted => ⟨false, false, false, false, true⟩

theorem four_reachable (k : Kind) :
    classify exampleTable example_separated (sample k) = some k := by
  cases k <;> rfl

theorem remainder_reachable :
    classify exampleTable example_separated ⟨false, false, false, false, false⟩
      = none := rfl

def weakenedTable : Table
  | .manipulation => ⟨some true, none, some false, some true, none⟩
  | k => exampleTable k

theorem weakening_creates_tie : ¬ Separated weakenedTable :=
  overlap_refutes_separation weakenedTable ⟨true, true, false, true, false⟩
    .strategic .manipulation (by decide) rfl rfl

-- Ordered storage, distinct from display order.
inductive Event where
  | original (id : Nat)
  | correction (target writer time replacement : Nat)
  | blocked (target writer time reason : Nat)
  deriving DecidableEq

abbrev Log := List Event

def IsCheckpoint (p q : Log) : Prop := ∃ tail : Log, q = p ++ tail

def replay : Log → List Event → Log
  | l, [] => l
  | l, e :: es => replay (l ++ [e]) es

theorem replay_exact (l es : Log) : replay l es = l ++ es := by
  induction es generalizing l with
  | nil => simp [replay]
  | cons e es ih => simp [replay, ih, List.append_assoc]

theorem checkpoint_retained (l early later : Log) :
    IsCheckpoint (replay l early) (replay l (early ++ later)) :=
  ⟨later, by simp [replay_exact, List.append_assoc]⟩

theorem blocked_and_correction_count (l : Log) (i w t r : Nat) :
    (replay l [.blocked i w t r, .correction i w (t+1) r]).length
      = l.length + 2 := by
  simp [replay_exact]

structure View where
  log : Log
  order : List Nat

def redisplay (v : View) (newOrder : List Nat) : View :=
  { v with order := newOrder }

theorem redisplay_keeps_log (v : View) (order : List Nat) :
    (redisplay v order).log = v.log := rfl

def overwrite (_old : Log) (e : Event) : Log := [e]

theorem overwrite_loses_checkpoint (i w t r : Nat) :
    ¬ IsCheckpoint [.original i]
        (overwrite [.original i] (.correction i w t r)) := by
  intro h
  obtain ⟨tail, e⟩ := h
  have bad := congrArg (fun xs : Log => xs.head?) e
  change some (Event.correction i w t r) = some (Event.original i) at bad
  cases bad

-- A new receipt is an identifier in the later list, not in the claim-time list.
def promote (claim now : List Nat) : Bool :=
  now.any (fun r => decide (r ∉ claim))

theorem promotion_iff (claim now : List Nat) :
    promote claim now = true ↔ ∃ r, r ∈ now ∧ r ∉ claim := by
  simp [promote, List.any_eq_true]

theorem repeated_receipts_do_not_promote (claim now : List Nat)
    (old : ∀ r, r ∈ now → r ∈ claim) : promote claim now ≠ true := by
  intro h
  obtain ⟨r, hn, hc⟩ := (promotion_iff claim now).1 h
  exact hc (old r hn)

structure TermRecord where
  trueHere : Bool
  support : Option Nat

def hasSupport (book : List Nat) (c : TermRecord) : Bool :=
  match c.support with
  | none => false
  | some r => decide (r ∈ book)

theorem true_without_support (book : List Nat) :
    hasSupport book ⟨true, none⟩ = false := rfl

structure Duty where
  subject : Nat
  logged : Nat
  first : Nat
  last : Nat

structure Observation where
  subject : Nat
  stateAt : Nat
  seenAt : Nat
  violated : Bool

def covers (d : Duty) (o : Observation) : Prop :=
  d.logged ≤ o.stateAt ∧ d.subject = o.subject ∧
  d.first ≤ o.stateAt ∧ o.stateAt ≤ d.last

def Breach (book : List Duty) (o : Observation) : Prop :=
  o.violated = true ∧ o.stateAt ≤ o.seenAt ∧
  ∃ d, d ∈ book ∧ covers d o

theorem breach_needs_logged_duty (book : List Duty) (o : Observation)
    (h : Breach book o) : ∃ d, d ∈ book ∧ d.logged ≤ o.stateAt := by
  obtain ⟨_, _, d, hd, hc⟩ := h
  exact ⟨d, hd, hc.1⟩

-- Even a backdated start field cannot make a later log entry timely.
theorem later_entries_no_earlier_breach (old extra : List Duty) (o : Observation)
    (late : ∀ d, d ∈ extra → o.stateAt < d.logged) :
    Breach (old ++ extra) o ↔ Breach old o := by
  constructor
  · intro h
    obtain ⟨v, time, d, hd, hc⟩ := h
    cases List.mem_append.mp hd with
    | inl hOld => exact ⟨v, time, d, hOld, hc⟩
    | inr hNew =>
      exact False.elim (Nat.lt_irrefl _ (Nat.lt_of_lt_of_le (late d hNew) hc.1))
  · intro h
    obtain ⟨v, time, d, hd, hc⟩ := h
    exact ⟨v, time, d, List.mem_append.mpr (Or.inl hd), hc⟩

inductive Rule where
  | r1 | r2

def valid : Rule → Nat → Bool
  | .r1, signature => signature == 1
  | .r2, signature => signature == 2

theorem rule_index_cannot_be_erased :
    valid .r1 1 = true ∧ valid .r2 1 = false ∧
    ¬ (∃ b : Bool, ∀ rule, valid rule 1 = b) := by
  refine ⟨rfl, rfl, ?_⟩
  intro h
  obtain ⟨b, hb⟩ := h
  have bad : true = false := (hb .r1).trans (hb .r2).symm
  cases bad

inductive AuditEntry where
  | nullReceiptRejection
  | stored (receipt : Nat) (verdict : Bool)

structure Store where
  entries : List AuditEntry
  mandate : Bool

def recordCall (s : Store) (r : Option Nat) (v : Bool) : Option Bool × Store :=
  match r with
  | none =>
    (none, { s with entries := s.entries ++ [.nullReceiptRejection] })
  | some id =>
    (some v, { s with entries := s.entries ++ [.stored id v] })

theorem missing_receipt_logged (s : Store) (v : Bool) :
    (recordCall s none v).1 = none ∧
    (recordCall s none v).2.entries = s.entries ++ [.nullReceiptRejection] :=
  ⟨rfl, rfl⟩

theorem storage_preserves_mandate (s : Store) (r : Option Nat) (v : Bool) :
    (recordCall s r v).2.mandate = s.mandate := by
  cases r <;> rfl

theorem pass_without_mandate :
    (recordCall ⟨[], false⟩ (some 7) (valid .r1 1)).1 = some true ∧
    (recordCall ⟨[], false⟩ (some 7) (valid .r1 1)).2.mandate = false :=
  ⟨rfl, rfl⟩

-- Scope is a contract over targets, not a theorem about process I/O.
inductive Reader where
  | replayObserverContext  -- replay_observer_context.rs
  | decTest
  | der10525

inductive Target where
  | editions
  | copied (dir leaf : String)
  | warrantNumerals

def inScope : Reader → Target → Prop
  | .replayObserverContext, .editions => True
  | .decTest, .copied d f => (d, f) ∈ manifest
  | .der10525, .warrantNumerals => True
  | _, _ => False

theorem scope_split (d f : String) :
    (inScope .decTest (.copied d f) ↔ d ∈ attempts ∧ f ∈ leaves) ∧
    inScope .replayObserverContext .editions ∧
    ¬ inScope .replayObserverContext (.copied d f) ∧
    ¬ inScope .decTest .editions ∧ ¬ inScope .decTest .warrantNumerals ∧
    inScope .der10525 .warrantNumerals ∧ ¬ inScope .der10525 (.copied d f) :=
  ⟨manifest_iff d f, True.intro, fun h => h, fun h => h, fun h => h,
   True.intro, fun h => h⟩

#print axioms manifest_partition
#print axioms manifest_iff
#print axioms hit_iff
#print axioms classification_total
#print axioms overlap_refutes_separation
#print axioms example_separated
#print axioms four_reachable
#print axioms remainder_reachable
#print axioms weakening_creates_tie
#print axioms replay_exact
#print axioms checkpoint_retained
#print axioms blocked_and_correction_count
#print axioms redisplay_keeps_log
#print axioms overwrite_loses_checkpoint
#print axioms promotion_iff
#print axioms repeated_receipts_do_not_promote
#print axioms true_without_support
#print axioms breach_needs_logged_duty
#print axioms later_entries_no_earlier_breach
#print axioms rule_index_cannot_be_erased
#print axioms missing_receipt_logged
#print axioms storage_preserves_mandate
#print axioms pass_without_mandate
#print axioms scope_split

end ReplayDeceptionCorrection
