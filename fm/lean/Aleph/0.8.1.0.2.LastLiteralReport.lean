import Aleph.«0.8.1.0.0.FiniteReportIR»

/-!
# Last-literal report normal form

`canonicalLabels` classifies `SameKernelOn` on a supplied enumeration.
Equal words identify reports that induce the same partition. They do not
retain the reported literals. `same_word_has_no_shared_value_decoder` is
that gap for the constants `7` and `8`.

A last-literal certificate is the pair `(word, dict)`. `word` is
`canonicalLabels`. `dict[c]` is the payload of class `c` in the
last-occurrence class list, so `dict[word]` rebuilds the value column.

The equivalence it classifies is pointwise agreement on the enumeration.
The `Bool` checker is `llrCheck`, beside `check`. Acceptance implies
`check` on the word. An inconsistent duplicate source is rejected.
A demand may share the kernel word and still fail to factor `Nat.succ`.
-/

namespace Aleph.FiniteReport.IR

open Reasoning.ObserverResolution

set_option autoImplicit false

/-- A demand factors through a report on `D` when some `g` recovers it
at every listed source. This is the same predicate as
`Compression.FactorsOn`. -/
def FactorsOn (D : List Nat) (p q : Nat → Nat) : Prop :=
  ∃ g : Nat → Nat, ∀ x, x ∈ D → g (p x) = q x

/-- Last-literal certificate. `word` carries one class index per listed
source. `dict` carries the report literal of each class. -/
structure LLR where
  word : List Nat
  dict : List Nat
  deriving DecidableEq, Repr

def payload (signature : List Nat) : Nat :=
  signature.headD 0

/-- Literals in last-occurrence class order. -/
def dictOfClasses (D : List Nat) (p : Presentation) : List Nat :=
  (classList D p).map payload

def llrOfPresentation (D : List Nat) (p : Presentation) : LLR where
  word := canonicalLabels D p
  dict := dictOfClasses D p

def llrOfRows (rows : Rows) : LLR :=
  llrOfPresentation (domain rows) (read rows)

/-- Accept a certificate only for a consistent table, and only when the
certificate is the last-literal form of that table. -/
def llrCheck (rows : Rows) (cert : LLR) : Bool :=
  consistent rows && decide (cert = llrOfRows rows)

theorem posOf_get {s : List Nat} :
    ∀ {l : List (List Nat)}, s ∈ l → l[posOf s l]? = some s := by
  intro l
  induction l with
  | nil =>
    intro h
    cases h
  | cons a t ih =>
    intro h
    rw [posOf_cons]
    by_cases hsa : s = a
    · simp [hsa]
    · rw [if_neg hsa]
      have hs : s ∈ t := (List.mem_cons.mp h).resolve_left hsa
      rw [List.getElem?_cons_succ]
      exact ih hs

theorem dict_read {D : List Nat} {p : Presentation} {x : Nat} (hx : x ∈ D) :
    (dictOfClasses D p)[fiberIdx D p x]? = some (p x) := by
  unfold dictOfClasses fiberIdx
  rw [List.getElem?_map, posOf_get (mem_classList_of_mem D p hx)]
  simp [payload, sigList_single]

theorem dict_length (D : List Nat) (p : Presentation) :
    (dictOfClasses D p).length = classCount D [p] := by
  simp [dictOfClasses, classCount, classList]

theorem llr_bounded (D : List Nat) (p : Presentation) {x : Nat} (hx : x ∈ D) :
    fiberIdx D p x < (llrOfPresentation D p).dict.length := by
  simpa [llrOfPresentation, dict_length] using fiberIdx_lt D p hx

/-- Equal last-literal certificates are pointwise agreement on `D`. -/
theorem llr_classifies_pointwise (D : List Nat) (p q : Presentation) :
    llrOfPresentation D p = llrOfPresentation D q ↔ ∀ x, x ∈ D → p x = q x := by
  constructor
  · intro h x hx
    obtain ⟨n, hn, hxval⟩ := List.mem_iff_getElem.mp hx
    have hword := congrArg LLR.word h
    have hdict := congrArg LLR.dict h
    simp [llrOfPresentation] at hword hdict
    have hidx : fiberIdx D p x = fiberIdx D q x := by
      have hpos := congrArg (fun w : List Nat => w[n]?) hword
      simp [canonicalLabels, List.getElem?_map, List.getElem?_eq_getElem hn, hxval] at hpos
      exact hpos
    have hp := dict_read (p := p) hx
    have hq := dict_read (p := q) hx
    rw [hidx, hdict] at hp
    exact Option.some.inj (hp.symm.trans hq)
  · intro agree
    have hkernel : SameKernelOn D p q := by
      intro x hx y hy
      constructor
      · intro hxy
        rw [← agree x hx, ← agree y hy, hxy]
      · intro hxy
        rw [agree x hx, agree y hy, hxy]
    have hword := (canonicalLabels_eq_iff D p q).mpr hkernel
    have hmap : D.map (sigList [p]) = D.map (sigList [q]) :=
      List.map_congr_left fun x hx => by
        rw [sigList_single, sigList_single, agree x hx]
    have hdict : dictOfClasses D p = dictOfClasses D q := by
      simp [dictOfClasses, classList, hmap]
    simp [llrOfPresentation, hword, hdict]

/-- Reading the certificate on `D` returns the report that produced it. -/
def reembed (D : List Nat) (p : Presentation) : Presentation :=
  fun x => (dictOfClasses D p)[fiberIdx D p x]?.getD 0

theorem reembed_on (D : List Nat) (p : Presentation) {x : Nat} (hx : x ∈ D) :
    reembed D p x = p x := by
  simp [reembed, dict_read hx]

theorem llr_idempotent (D : List Nat) (p : Presentation) :
    llrOfPresentation D (reembed D p) = llrOfPresentation D p :=
  (llr_classifies_pointwise D (reembed D p) p).mpr (fun _ hx => reembed_on D p hx)

theorem nat_bbq_self (a : Nat) : (a == a) = true :=
  of_decide_eq_self_eq_true a

theorem list_beq_self : ∀ l : List Nat, List.beq l l = true
  | [] => rfl
  | a :: t => by
    rw [List.beq_cons_cons, nat_bbq_self a, list_beq_self t]
    rfl

theorem llrCheck_exact (rows : Rows) (cert : LLR) :
    llrCheck rows cert = true ↔
      consistent rows = true ∧ cert = llrOfRows rows := by
  unfold llrCheck
  constructor
  · intro h
    cases hcon : consistent rows with
    | false =>
      rw [hcon] at h
      exact absurd h Bool.noConfusion
    | true =>
      rw [hcon] at h
      exact ⟨rfl, of_decide_eq_true h⟩
  · rintro ⟨hcon, he⟩
    rw [hcon, he]
    exact decide_eq_true rfl

/-- A certificate paired with a caller-supplied input identity and the ordered
source occurrences to which it applies. -/
structure BoundLLR (InputId : Type) where
  inputId : InputId
  sources : List Nat
  cert : LLR

/-- Verify the supplied identity and exact source list before checking the LLR.
The caller supplies the expected identity. -/
def boundLLRCheck {InputId : Type} [DecidableEq InputId]
    (expected : InputId) (rows : Rows) (bound : BoundLLR InputId) : Bool :=
  decide (bound.inputId = expected ∧ bound.sources = domain rows) &&
    llrCheck rows bound.cert

theorem boundLLRCheck_exact {InputId : Type} [DecidableEq InputId]
    (expected : InputId) (rows : Rows) (bound : BoundLLR InputId) :
    boundLLRCheck expected rows bound = true ↔
      bound.inputId = expected ∧ bound.sources = domain rows ∧
      consistent rows = true ∧ bound.cert = llrOfRows rows := by
  simp [boundLLRCheck, llrCheck_exact, and_assoc]

theorem llrCheck_implies_check {rows : Rows} {cert : LLR}
    (h : llrCheck rows cert = true) : check rows cert.word = true := by
  unfold llrCheck at h
  cases hcon : consistent rows with
  | false =>
    rw [hcon] at h
    exact absurd h Bool.noConfusion
  | true =>
    rw [hcon] at h
    have he : cert = llrOfRows rows := of_decide_eq_true h
    rw [check, hcon, he, llrOfRows, llrOfPresentation, labels]
    exact list_beq_self (labels rows)

theorem llr_reconstructs_row {rows : Rows} (h : consistent rows = true)
    {r : Nat × Nat} (hr : r ∈ rows) :
    (llrOfRows rows).dict[fiberIdx (domain rows) (read rows) r.1]? = some r.2 := by
  have hx : r.1 ∈ domain rows := List.mem_map.mpr ⟨r, hr, rfl⟩
  have hd := dict_read (D := domain rows) (p := read rows) hx
  simpa [llrOfRows, llrOfPresentation, read_row h hr] using hd

/-- Values `[7, 9, 7]` in list order. Last-occurrence classes are `9`, then `7`. -/
theorem replay_seven_nine_seven :
    llrOfRows [(0, 7), (1, 9), (2, 7)] = ⟨[1, 0, 1], [9, 7]⟩ ∧
      check [(0, 7), (1, 9), (2, 7)] [1, 0, 1] = true := by
  decide

/-- Two stored values for one source identifier. The checker rejects every certificate. -/
theorem holdout_duplicate_rejected (cert : LLR) :
    consistent [(0, 7), (0, 9)] = false ∧
      llrCheck [(0, 7), (0, 9)] cert = false ∧
      check [(0, 7), (0, 9)] cert.word = false := by
  have hc : consistent [(0, 7), (0, 9)] = false := by decide
  refine ⟨hc, ?_, ?_⟩
  · rw [llrCheck, hc]; rfl
  · rw [check, hc]; rfl

/-- The zero-status demand is constantly `1` on `{0, 1}`. -/
def zeroStatus (x : Nat) : Nat :=
  if x + 1 = 0 then 0 else 1

theorem zeroStatus_on_unit_interval {x : Nat} (hx : x ∈ [0, 1]) : zeroStatus x = 1 := by
  simp [List.mem_cons] at hx
  rcases hx with rfl | rfl
  · decide
  · decide

/-- The constant report and `zeroStatus` share a kernel word. Their literals differ.
`zeroStatus` factors through the constant report. `Nat.succ` does not. -/
theorem holdout_shared_kernel_blocks_succ :
    canonicalLabels [0, 1] (fun _ : Nat => 0) = canonicalLabels [0, 1] zeroStatus ∧
      llrOfPresentation [0, 1] (fun _ : Nat => 0) = ⟨[0, 0], [0]⟩ ∧
      llrOfPresentation [0, 1] zeroStatus = ⟨[0, 0], [1]⟩ ∧
      FactorsOn [0, 1] (fun _ : Nat => 0) zeroStatus ∧
      ¬ FactorsOn [0, 1] (fun _ : Nat => 0) Nat.succ := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · apply (canonicalLabels_eq_iff [0, 1] _ _).mpr
    intro x hx y hy
    constructor
    · intro _
      rw [zeroStatus_on_unit_interval hx, zeroStatus_on_unit_interval hy]
    · intro _
      rfl
  · decide
  · decide
  · refine ⟨fun _ => 1, ?_⟩
    intro x hx
    simp [zeroStatus_on_unit_interval hx]
  · intro ⟨g, hg⟩
    have h0 := hg 0 (by simp)
    have h1 := hg 1 (by simp)
    simp at h0 h1
    omega

#print axioms llr_classifies_pointwise
#print axioms llr_idempotent
#print axioms llrCheck_implies_check
#print axioms replay_seven_nine_seven
#print axioms holdout_duplicate_rejected
#print axioms holdout_shared_kernel_blocks_succ

end Aleph.FiniteReport.IR
