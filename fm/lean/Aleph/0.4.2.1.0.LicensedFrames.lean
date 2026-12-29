import Aleph.«0.0.2.1.4.OccurrenceSupport»

/-!
# Licensed byte frames and indexed observations

Receiving a frame produces a receipt. A matching scope and exactly one endpoint in each
Boolean fiber license the supplied observation. The unordered endpoint quotient, indexed
checker, malformed controls and finite history reconstruction retain their original domains.
-/

namespace Aleph.LicensedFrames

open Aleph.PointedRelations (Receipt markBytes receive receive_exact Ends TwoPointCarrier floor_has_two_ends inscription_underdetermines_floor PtdRel Hom hom_ext idH comp Initial D2 S2 d2 s2 loop Irrefl d2_initial initial_unique initial_unique_endo d2_unique_endo d2_map_injective s2_no_hom_to_d2 d2_map_not_injective_into_loop)
open WitnessedDifference.PointingFloor (qRel quiver_token quiver_irrefl_iff endS endT own_ends_noloop glue)
open WitnessedDifference.Beginning (IsEnd Supported oneOcc oneOcc_initial oneOcc_iso_d2 twoOcc twoOccA twoOccB twoOcc_not_initial Forced beginningBill oneOcc_bill ne_forced beginning_embeds step_oneway step_carries_beginning)

def malformedBytes : List UInt8 := [0x3C, 0x3F]

theorem refused_frame_none {frame : List UInt8} (h : frame ≠ markBytes) :
    receive frame = none := by
  unfold receive
  rw [if_neg h]


def inscription : String := "<>"

structure Unpointed where
  H : Type
  ends : Ends H

structure PairLabel (X : Type) where
  a : X
  b : X
  distinct : a ≠ b
  covers : ∀ x : X, x = a ∨ x = b

def SamePair {X : Type} (p q : PairLabel X) : Prop :=
  (p.a = q.a ∧ p.b = q.b) ∨ (p.a = q.b ∧ p.b = q.a)

def UnorderedOccurrence (X : Type) := Quot (@SamePair X)

def endsOfLabel {X : Type} [DecidableEq X] (p : PairLabel X) : Ends X := by
  let s (x : X) := if x = p.a then p.b else p.a
  have ha : s p.a = p.b := if_pos rfl
  have hb : s p.b = p.a := if_neg (Ne.symm p.distinct)
  refine ⟨s, ?_, ?_, ⟨p.a, fun x => (p.covers x).imp_right (fun hx => hx.trans ha.symm)⟩⟩
  · intro x
    rcases p.covers x with h | h
    · rw [h, ha, hb]
    · rw [h, hb, ha]
  · intro x
    rcases p.covers x with h | h
    · rw [h, ha]
      exact Ne.symm p.distinct
    · rw [h, hb]
      exact p.distinct

def boolModel : Unpointed :=
  ⟨Bool, ⟨Bool.not, by decide, by decide, ⟨false, by decide⟩⟩⟩


theorem decidable_two_ends_supply_floor {X : Type} [DecidableEq X]
    (two : TwoPointCarrier X) : Nonempty (Ends X) := by
  obtain ⟨a, b, distinct, cover⟩ := two
  exact ⟨endsOfLabel ⟨a, b, distinct, cover⟩⟩

theorem carrier_pair_has_unique_occurrence {X : Type} (two : TwoPointCarrier X) :
    ∃ occurrence : UnorderedOccurrence X, ∀ other, other = occurrence := by
  obtain ⟨a, b, distinct, cover⟩ := two
  let label : PairLabel X := ⟨a, b, distinct, cover⟩
  refine ⟨Quot.mk _ label, fun other => Quot.inductionOn other ?_⟩
  intro p
  apply Quot.sound
  change SamePair p label
  rcases cover p.a with ha | ha <;> rcases cover p.b with hb | hb
  · exact False.elim (p.distinct (ha.trans hb.symm))
  · exact Or.inl ⟨ha, hb⟩
  · exact Or.inr ⟨ha, hb⟩
  · exact False.elim (p.distinct (ha.trans hb.symm))


def Denotes {Occurrence : Type} (text : String) (occurrence : Occurrence) : Prop :=
  text = inscription ∧ ∀ other : Occurrence, other = occurrence

theorem interpreted_pair_seed_has_unique_occurrence {X : Type} (two : TwoPointCarrier X) :
    ∃ occurrence : UnorderedOccurrence X, Denotes inscription occurrence ∧
      ∀ other, Denotes inscription other → other = occurrence := by
  obtain ⟨occurrence, unique⟩ := carrier_pair_has_unique_occurrence two
  exact ⟨occurrence, ⟨rfl, unique⟩, fun other _ => unique other⟩

theorem literal_does_not_denote_on_bool :
    ¬ ∃ occurrence : Bool, Denotes inscription occurrence := by
  rintro ⟨occurrence, _, unique⟩
  cases occurrence
  · exact Bool.noConfusion (unique true)
  · exact Bool.noConfusion (unique false)

def UniqueFibers {X : Type} (report : X → Bool) : Prop :=
  ∀ bit, ∃ endPoint, report endPoint = bit ∧ ∀ x, report x = bit → x = endPoint

def Licensed {X : Type} (frame : List UInt8) (receiptScope reportScope : Nat)
    (report : X → Bool) : Prop :=
  receive frame = some .mark ∧ receiptScope = reportScope ∧ UniqueFibers report

theorem licensed_iff_received_scope_and_unique_fibers {X : Type} (frame : List UInt8)
    (receiptScope reportScope : Nat) (report : X → Bool) :
    Licensed frame receiptScope reportScope report ↔
      frame = markBytes ∧ receiptScope = reportScope ∧ UniqueFibers report := by
  constructor
  · rintro ⟨received, scope, fibers⟩
    exact ⟨(receive_exact frame).mp received, scope, fibers⟩
  · rintro ⟨bytes, scope, fibers⟩
    exact ⟨(receive_exact frame).mpr bytes, scope, fibers⟩

theorem licensed_has_unique_occurrence {X : Type} {frame : List UInt8}
    {receiptScope reportScope : Nat} {report : X → Bool}
    (h : Licensed frame receiptScope reportScope report) :
    ∃ occurrence : UnorderedOccurrence X, Denotes inscription occurrence ∧
      ∀ other, Denotes inscription other → other = occurrence := by
  obtain ⟨a, ha, uniqueA⟩ := h.2.2 false
  obtain ⟨b, hb, uniqueB⟩ := h.2.2 true
  apply interpreted_pair_seed_has_unique_occurrence
  refine ⟨a, b, ?_, ?_⟩
  · intro same
    exact Bool.noConfusion (ha.symm.trans ((congrArg report same).trans hb))
  · intro x
    cases observed : report x
    · exact Or.inl (uniqueA x observed)
    · exact Or.inr (uniqueB x observed)

theorem flip_preserves_license {X : Type} (frame : List UInt8)
    (receiptScope reportScope : Nat) (report : X → Bool) :
    Licensed frame receiptScope reportScope (fun x => !(report x)) ↔
      Licensed frame receiptScope reportScope report := by
  have transport (readout : X → Bool) (h : UniqueFibers readout) :
      UniqueFibers (fun x => !(readout x)) := by
    intro bit
    obtain ⟨a, ha, uniqueA⟩ := h (!bit)
    refine ⟨a, ?_, ?_⟩
    · change (!(readout a)) = bit
      rw [ha, Bool.not_not]
    · intro x hx
      exact uniqueA x (by simpa only [Bool.not_not] using congrArg Bool.not hx)
  constructor
  · rintro ⟨received, scope, fibers⟩
    exact ⟨received, scope, by simpa only [Bool.not_not] using transport _ fibers⟩
  · rintro ⟨received, scope, fibers⟩
    exact ⟨received, scope, transport _ fibers⟩

def acceptsIndexed (frame : List UInt8) (receiptScope : Nat)
    (offered : Option (Nat × List Bool)) : Bool :=
  match offered with
  | none => false
  | some (reportScope, bits) =>
    decide (receive frame = some .mark ∧ receiptScope = reportScope ∧
      ∀ bit : Bool, ∃ endPoint : Fin bits.length, bits.get endPoint = bit ∧
        ∀ x : Fin bits.length, bits.get x = bit → x = endPoint)

theorem check_indexed_iff_licensed (frame : List UInt8) (receiptScope reportScope : Nat)
    (bits : List Bool) :
    acceptsIndexed frame receiptScope (some (reportScope, bits)) = true ↔
      Licensed frame receiptScope reportScope bits.get :=
  decide_eq_true_iff

/-- Induced oriented binary relation from a Boolean report: `false`-fiber to `true`-fiber. -/
def inducedRel {X : Type} (report : X → Bool) : X → X → Prop :=
  fun a b => report a = false ∧ report b = true

theorem inducedRel_irrefl {X : Type} (report : X → Bool) : Irrefl (inducedRel report) := by
  intro x ⟨hf, ht⟩
  exact Bool.noConfusion (hf.symm.trans ht)

/-- Pointed witnessed relation induced by a Boolean report and fiber witnesses `a, b`. -/
def inducedPtdRel {X : Type} (report : X → Bool) (a b : X)
    (ha : report a = false) (hb : report b = true) : PtdRel :=
  ⟨X, inducedRel report, a, b, ⟨ha, hb⟩⟩

theorem uniqueFibers_twoPointCarrier {X : Type} {report : X → Bool}
    (h : UniqueFibers report) : TwoPointCarrier X := by
  obtain ⟨a, ha, uniqueA⟩ := h false
  obtain ⟨b, hb, uniqueB⟩ := h true
  refine ⟨a, b, ?_, ?_⟩
  · intro same
    exact Bool.noConfusion (ha.symm.trans ((congrArg report same).trans hb))
  · intro x
    cases observed : report x
    · exact Or.inl (uniqueA x observed)
    · exact Or.inr (uniqueB x observed)

theorem licensed_induced_initial {X : Type} {frame : List UInt8}
    {rScope repScope : Nat} {report : X → Bool}
    (hLic : Licensed frame rScope repScope report)
    (a b : X) (ha : report a = false) (hb : report b = true) :
    Initial (inducedPtdRel report a b ha hb) := by
  intro T
  obtain ⟨a', ha', uniqueA⟩ := hLic.2.2 false
  obtain ⟨b', hb', uniqueB⟩ := hLic.2.2 true
  have hEqA : a = a' := uniqueA a ha
  have hEqB : b = b' := uniqueB b hb
  refine ⟨⟨fun x => cond (report x) T.b T.a, ?_, ?_, ?_⟩, ?_⟩
  · show cond (report a) T.b T.a = T.a
    rw [ha]
    rfl
  · show cond (report b) T.b T.a = T.b
    rw [hb]
    rfl
  · intro x y hxy
    show T.r (cond (report x) T.b T.a) (cond (report y) T.b T.a)
    rw [hxy.1, hxy.2]
    exact T.w
  · intro h'
    apply hom_ext
    funext x
    cases hrx : report x
    · have hxa : x = a := (uniqueA x hrx).trans hEqA.symm
      have h1 : h'.f x = T.a := (congrArg h'.f hxa).trans h'.ha
      have h2 : cond (report x) T.b T.a = T.a := by rw [hrx]; rfl
      exact h1.trans h2.symm
    · have hxb : x = b := (uniqueB x hrx).trans hEqB.symm
      have h1 : h'.f x = T.b := (congrArg h'.f hxb).trans h'.hb
      have h2 : cond (report x) T.b T.a = T.b := by rw [hrx]; rfl
      exact h1.trans h2.symm

theorem licensed_induced_iso_oneOcc_and_d2 {X : Type} {frame : List UInt8}
    {rScope repScope : Nat} {report : X → Bool}
    (hLic : Licensed frame rScope repScope report)
    (a b : X) (ha : report a = false) (hb : report b = true) :
    let P := inducedPtdRel report a b ha hb
    beginningBill P ∧
      Initial P ∧
      (∃ (f : Hom P oneOcc) (g : Hom oneOcc P), comp g f = idH P ∧ comp f g = idH oneOcc) ∧
      (∃ (f : Hom P d2) (g : Hom d2 P), comp g f = idH P ∧ comp f g = idH d2) := by
  intro P
  have hInit : Initial P := licensed_induced_initial hLic a b ha hb
  obtain ⟨fOne, _⟩ := hInit oneOcc
  obtain ⟨gOne, _⟩ := oneOcc_initial P
  obtain ⟨fD2, _⟩ := hInit d2
  obtain ⟨gD2, _⟩ := d2_initial P
  exact ⟨inducedRel_irrefl report, hInit,
    ⟨fOne, gOne, initial_unique hInit _ _, initial_unique oneOcc_initial _ _⟩,
    ⟨fD2, gD2, initial_unique hInit _ _, initial_unique d2_initial _ _⟩⟩

theorem licensed_models_beginning_and_iso_oneOcc {X : Type} {frame : List UInt8}
    {rScope repScope : Nat} {report : X → Bool}
    (hLic : Licensed frame rScope repScope report) :
    (∃ (a b : X) (ha : report a = false) (hb : report b = true),
      let P := inducedPtdRel report a b ha hb
      beginningBill P ∧
      Initial P ∧
      (∃ (f : Hom P oneOcc) (g : Hom oneOcc P), comp g f = idH P ∧ comp f g = idH oneOcc) ∧
      (∃ (f : Hom P d2) (g : Hom d2 P), comp g f = idH P ∧ comp f g = idH d2)) ∧
    (∃ occurrence : UnorderedOccurrence X, Denotes inscription occurrence ∧
      ∀ other, Denotes inscription other → other = occurrence) := by
  obtain ⟨a, ha, _⟩ := hLic.2.2 false
  obtain ⟨b, hb, _⟩ := hLic.2.2 true
  exact ⟨⟨a, b, ha, hb, licensed_induced_iso_oneOcc_and_d2 hLic a b ha hb⟩,
    licensed_has_unique_occurrence hLic⟩

theorem acceptsIndexed_models_beginning {frame : List UInt8} {rScope repScope : Nat}
    {bits : List Bool}
    (hAcc : acceptsIndexed frame rScope (some (repScope, bits)) = true) :
    Licensed frame rScope repScope bits.get ∧
      TwoPointCarrier (Fin bits.length) ∧
      (∃ (a b : Fin bits.length) (ha : bits.get a = false) (hb : bits.get b = true),
        beginningBill (inducedPtdRel bits.get a b ha hb) ∧
        (∃ (f : Hom (inducedPtdRel bits.get a b ha hb) oneOcc)
           (g : Hom oneOcc (inducedPtdRel bits.get a b ha hb)),
          comp g f = idH _ ∧ comp f g = idH oneOcc)) := by
  have hLic : Licensed frame rScope repScope bits.get :=
    (check_indexed_iff_licensed frame rScope repScope bits).mp hAcc
  obtain ⟨⟨a, b, ha, hb, hBill, _, hIso, _⟩, _⟩ :=
    licensed_models_beginning_and_iso_oneOcc hLic
  exact ⟨hLic, uniqueFibers_twoPointCarrier hLic.2.2, ⟨a, b, ha, hb, hBill, hIso⟩⟩

theorem indexed_unit_relation_and_profile_irrefl_obstruction
    {I : Type} (R : I → Unit → Unit → Bool) (obs : I → Unit → Bool)
    (u1 u2 : Unit) :
    ((∀ i : I, R i () () = false) → (∀ i : I, R i u1 u2 = false)) ∧
    (∀ i : I, ((!R i () ()) && R i u1 u2) = false) ∧
    (∀ i : I, (obs i u1 != obs i u2) = false) := by
  cases u1
  cases u2
  refine ⟨?_, ?_, ?_⟩
  · intro hirr i
    exact hirr i
  · intro i
    cases R i () () <;> decide
  · intro i
    cases obs i () <;> decide

theorem bytes_underdetermine_occurrence :
    (receive markBytes = some .mark ∧ inscription = "<>") ∧
    (¬ ∃ classify : String → Bool,
      ∀ X : Type, classify inscription = true ↔ Nonempty (Ends X)) ∧
    (∀ r : Unit → Unit → Prop, Irrefl r → ∀ u v : Unit, ¬ r u v) ∧
    (¬ ∃ P : PtdRel, P.X = Unit ∧ beginningBill P) := by
  refine ⟨⟨rfl, rfl⟩, inscription_underdetermines_floor, ?_, ?_⟩
  · intro r hr u v
    cases u
    cases v
    exact hr ()
  · rintro ⟨P, hX, hBill⟩
    have hneq : P.a ≠ P.b := ne_forced P hBill
    have heq : P.a = P.b := by
      have : ∀ x y : P.X, x = y := by
        rw [hX]
        intro x y
        cases x
        cases y
        rfl
      exact this P.a P.b
    exact hneq heq

theorem dropping_unique_fibers_collapses_relation :
    let constFalse : Bool → Bool := fun _ => false
    (receive markBytes = some .mark ∧ (0 : Nat) = 0) ∧
    ¬ UniqueFibers constFalse ∧
    ¬ Licensed markBytes 0 0 constFalse ∧
    (∀ x y : Bool, ¬ inducedRel constFalse x y) ∧
    (acceptsIndexed markBytes 0 (some (0, [false, false])) = false) ∧
    (acceptsIndexed markBytes 0 (some (0, [false, true, false])) = false) := by
  intro constFalse
  refine ⟨⟨rfl, rfl⟩, ?_, ?_, ?_, ?_, ?_⟩
  · intro h
    obtain ⟨e, he, _⟩ := h true
    exact Bool.noConfusion he
  · intro hLic
    obtain ⟨e, he, _⟩ := hLic.2.2 true
    exact Bool.noConfusion he
  · intro x y hxy
    exact Bool.noConfusion hxy.2
  · decide
  · decide

/-- Packaged Pre-Genesis offer carrying raw frame, scope, carrier, and Boolean report. -/
structure PreGenesisOffer where
  frame : List UInt8
  receiptScope : Nat
  reportScope : Nat
  X : Type
  report : X → Bool

/-- Running Pre-Genesis history `x = ("<>", Bool, id)`. -/
def preGenesisHistoryX : PreGenesisOffer :=
  ⟨markBytes, 0, 0, Bool, fun b => b⟩

/-- Running Pre-Genesis history `y = ("<>", Unit, const false)`. -/
def preGenesisHistoryY : PreGenesisOffer :=
  ⟨markBytes, 0, 0, Unit, fun _ => false⟩

/-- Running Pre-Genesis pair `(x, y)`: both produce identical raw frame receipt
`markBytes`, yet `x` satisfies `Licensed` and induces a `beginningBill` model
isomorphic to `oneOcc` and `d2`, whereas `y` fails `Licensed` and supports no
`beginningBill` model on `Unit`. -/
theorem pregenesis_running_pair :
    (preGenesisHistoryX.frame = markBytes ∧
      preGenesisHistoryY.frame = markBytes ∧
      receive preGenesisHistoryX.frame = receive preGenesisHistoryY.frame ∧
      receive preGenesisHistoryX.frame = some .mark) ∧
    (Licensed preGenesisHistoryX.frame preGenesisHistoryX.receiptScope
        preGenesisHistoryX.reportScope preGenesisHistoryX.report ∧
      (∃ (a b : Bool) (ha : preGenesisHistoryX.report a = false)
          (hb : preGenesisHistoryX.report b = true),
        beginningBill (inducedPtdRel preGenesisHistoryX.report a b ha hb) ∧
        (∃ (f : Hom (inducedPtdRel preGenesisHistoryX.report a b ha hb) oneOcc)
           (g : Hom oneOcc (inducedPtdRel preGenesisHistoryX.report a b ha hb)),
          comp g f = idH _ ∧ comp f g = idH oneOcc))) ∧
    (¬ Licensed preGenesisHistoryY.frame preGenesisHistoryY.receiptScope
        preGenesisHistoryY.reportScope preGenesisHistoryY.report ∧
      ¬ ∃ P : PtdRel, P.X = preGenesisHistoryY.X ∧ beginningBill P) ∧
    receive malformedBytes = none := by
  have hLicX : Licensed preGenesisHistoryX.frame preGenesisHistoryX.receiptScope
      preGenesisHistoryX.reportScope preGenesisHistoryX.report := by
    refine ⟨rfl, rfl, ?_⟩
    intro bit
    refine ⟨bit, rfl, fun z hz => hz⟩
  obtain ⟨⟨a, b, ha, hb, hBill, _, hIso, _⟩, _⟩ :=
    licensed_models_beginning_and_iso_oneOcc hLicX
  refine ⟨⟨rfl, rfl, rfl, rfl⟩, ⟨hLicX, ⟨a, b, ha, hb, hBill, hIso⟩⟩, ⟨?_, ?_⟩, ?_⟩
  · intro hLicY
    obtain ⟨_, hu, _⟩ := hLicY.2.2 true
    exact Bool.noConfusion hu
  · exact bytes_underdetermine_occurrence.2.2.2
  · decide

/-- Difference kernel: a carrier equipped with an irreflexive difference relation. -/
structure DiffKernel (H : Type) where
  rel : H → H → Prop
  irrefl : Irrefl rel

/-- Every Boolean report induces a two-fiber difference kernel via `inducedRel`. -/
def kernelOfReport {H : Type} (report : H → Bool) : DiffKernel H :=
  ⟨inducedRel report, inducedRel_irrefl report⟩

theorem unit_diffKernel_empty (K : DiffKernel Unit) (u v : Unit) : ¬ K.rel u v := by
  cases u
  cases v
  exact K.irrefl ()

theorem licensed_nonempty_diffKernel {X : Type} {frame : List UInt8}
    {rScope repScope : Nat} {report : X → Bool}
    (hLic : Licensed frame rScope repScope report) :
    ∃ a b : X, a ≠ b ∧ (kernelOfReport report).rel a b := by
  obtain ⟨a, ha, _⟩ := hLic.2.2 false
  obtain ⟨b, hb, _⟩ := hLic.2.2 true
  refine ⟨a, b, ?_, ⟨ha, hb⟩⟩
  intro hEq
  exact Bool.noConfusion (ha.symm.trans ((congrArg report hEq).trans hb))

/-! ### Choice-free listed-history reconstruction (`ListedHistorySummary.lean`) -/

section ListedHistory

variable {H V S : Type}

def FiberConstantOn (hs : List H) (report : H → V) (answer : H → S) : Prop :=
  ∀ h ∈ hs, ∀ h' ∈ hs, report h = report h' → answer h = answer h'

instance [DecidableEq V] [DecidableEq S] (hs : List H) (report : H → V)
    (answer : H → S) : Decidable (FiberConstantOn hs report answer) :=
  inferInstanceAs
    (Decidable (∀ h ∈ hs, ∀ h' ∈ hs, report h = report h' → answer h = answer h'))

def recon [DecidableEq V] (hs : List H) (report : H → V) (answer : H → S)
    (v : V) : Option S :=
  (hs.find? (fun h => decide (report h = v))).map answer

def ReportImage (report : H → V) := {v : V // ∃ h, report h = v}

theorem find?_cons_true {p : H → Bool} {a : H} {t : List H} (ha : p a = true) :
    (a :: t).find? p = some a := by
  show (match p a with | true => some a | false => t.find? p) = some a
  rw [ha]

theorem find?_cons_false {p : H → Bool} {a : H} {t : List H} (ha : p a = false) :
    (a :: t).find? p = t.find? p := by
  show (match p a with | true => some a | false => t.find? p) = t.find? p
  rw [ha]

theorem find?_of_mem {p : H → Bool} :
    ∀ {hs : List H} {h : H}, h ∈ hs → p h = true →
      ∃ h₀, hs.find? p = some h₀ ∧ h₀ ∈ hs ∧ p h₀ = true := by
  intro hs
  induction hs with
  | nil => intro h hmem; exact absurd hmem (List.not_mem_nil)
  | cons a t ih =>
    intro h hmem hp
    cases ha : p a with
    | true => exact ⟨a, find?_cons_true ha, List.mem_cons_self, ha⟩
    | false =>
      have hmem' : h ∈ t := by
        cases hmem with
        | head => exact absurd hp (by rw [ha]; exact Bool.false_ne_true)
        | tail _ ht => exact ht
      obtain ⟨h₀, hfind, hmem₀, hp₀⟩ := ih hmem' hp
      refine ⟨h₀, ?_, List.mem_cons_of_mem a hmem₀, hp₀⟩
      rw [find?_cons_false ha]
      exact hfind

theorem find?_eq_none_iff' {p : H → Bool} :
    ∀ {hs : List H}, hs.find? p = none ↔ ∀ h ∈ hs, p h = false := by
  intro hs
  induction hs with
  | nil =>
    constructor
    · intro _ h hmem; exact absurd hmem (List.not_mem_nil)
    · intro _; rfl
  | cons a t ih =>
    constructor
    · intro hnone h hmem
      cases ha : p a with
      | true =>
        rw [find?_cons_true ha] at hnone
        exact nomatch hnone
      | false =>
        rw [find?_cons_false ha] at hnone
        cases hmem with
        | head => exact ha
        | tail _ hmem' => exact ih.mp hnone h hmem'
    · intro hall
      have ha : p a = false := hall a List.mem_cons_self
      rw [find?_cons_false ha]
      exact ih.mpr (fun h hmem => hall h (List.mem_cons_of_mem a hmem))

theorem option_get_of_eq_some {α : Type} {o : Option α} {a : α}
    (e : o = some a) (hs : o.isSome = true) : o.get hs = a := by
  subst e
  rfl

theorem recon_of_fiberConstant [DecidableEq V]
    (hs : List H) (report : H → V) (answer : H → S)
    (hc : FiberConstantOn hs report answer) :
    ∀ h ∈ hs, recon hs report answer (report h) = some (answer h) := by
  intro h hmem
  have hp : decide (report h = report h) = true := decide_eq_true rfl
  obtain ⟨h₀, hfind, hmem₀, hp₀⟩ :=
    find?_of_mem (p := fun h' => decide (report h' = report h)) hmem hp
  have heq : report h₀ = report h := of_decide_eq_true hp₀
  unfold recon
  rw [hfind]
  show some (answer h₀) = some (answer h)
  rw [hc h₀ hmem₀ h hmem heq]

theorem fiberConstant_of_recon [DecidableEq V]
    (hs : List H) (report : H → V) (answer : H → S)
    (hr : ∀ h ∈ hs, recon hs report answer (report h) = some (answer h)) :
    FiberConstantOn hs report answer := by
  intro h hmem h' hmem' heq
  have e1 := hr h hmem
  have e2 := hr h' hmem'
  rw [heq] at e1
  rw [e1] at e2
  exact Option.some.inj e2

theorem listed_history_report_criterion [DecidableEq V]
    (hs : List H) (report : H → V) (answer : H → S) :
    (∀ h ∈ hs, recon hs report answer (report h) = some (answer h)) ↔
      FiberConstantOn hs report answer :=
  ⟨fiberConstant_of_recon hs report answer, recon_of_fiberConstant hs report answer⟩

theorem recon_eq_none_iff [DecidableEq V]
    (hs : List H) (report : H → V) (answer : H → S) (v : V) :
    recon hs report answer v = none ↔ ∀ h ∈ hs, report h ≠ v := by
  unfold recon
  constructor
  · intro hnone h hmem hv
    cases hfind : hs.find? (fun h => decide (report h = v)) with
    | none =>
      have hall := find?_eq_none_iff'.mp hfind h hmem
      have : decide (report h = v) = true := decide_eq_true hv
      rw [this] at hall
      exact Bool.noConfusion hall
    | some h₀ =>
      rw [hfind] at hnone
      exact nomatch hnone
  · intro hne
    have hnone : hs.find? (fun h => decide (report h = v)) = none :=
      find?_eq_none_iff'.mpr (fun h hmem => decide_eq_false (hne h hmem))
    rw [hnone]
    rfl

theorem recon_eq_none_of_off_image [DecidableEq V]
    (hs : List H) (report : H → V) (answer : H → S) (v : V)
    (hne : ∀ h ∈ hs, report h ≠ v) : recon hs report answer v = none :=
  (recon_eq_none_iff hs report answer v).mpr hne

theorem off_image_of_recon_eq_none [DecidableEq V]
    (hs : List H) (report : H → V) (answer : H → S) (v : V)
    (hnone : recon hs report answer v = none) : ∀ h ∈ hs, report h ≠ v :=
  (recon_eq_none_iff hs report answer v).mp hnone

theorem recon_unique [DecidableEq V]
    (hs : List H) (report : H → V) (answer : H → S)
    (f : V → Option S) (hf : ∀ h ∈ hs, f (report h) = some (answer h)) :
    ∀ h ∈ hs, recon hs report answer (report h) = f (report h) := by
  intro h hmem
  have hp : decide (report h = report h) = true := decide_eq_true rfl
  obtain ⟨h₀, hfind, hmem₀, hp₀⟩ :=
    find?_of_mem (p := fun h' => decide (report h' = report h)) hmem hp
  have heq : report h₀ = report h := of_decide_eq_true hp₀
  unfold recon
  rw [hfind]
  show some (answer h₀) = f (report h)
  rw [← hf h₀ hmem₀, heq]

theorem listed_factor_exists [DecidableEq V]
    (hs : List H) (report : H → V) (answer : H → S)
    (complete : ∀ h, h ∈ hs)
    (hc : ∀ h h', report h = report h' → answer h = answer h') :
    ∃ factor : ReportImage report → S,
      ∀ h, factor ⟨report h, ⟨h, rfl⟩⟩ = answer h := by
  have hc' : FiberConstantOn hs report answer :=
    fun h _ h' _ heq => hc h h' heq
  have hsome : ∀ v : ReportImage report,
      (recon hs report answer v.val).isSome = true := by
    intro v
    obtain ⟨h, hh⟩ := v.property
    rw [← hh, recon_of_fiberConstant hs report answer hc' h (complete h)]
    rfl
  refine ⟨fun v => (recon hs report answer v.val).get (hsome v), ?_⟩
  intro h
  exact option_get_of_eq_some
    (recon_of_fiberConstant hs report answer hc' h (complete h))
    (hsome ⟨report h, ⟨h, rfl⟩⟩)

theorem listed_receipt_check_examples :
    recon [0, 1, 2] (fun h : Nat => h % 2) (fun h : Nat => h % 2) 0 = some 0 ∧
    recon [0, 1, 2] (fun h : Nat => h % 2) (fun h : Nat => h % 2) 2 = none ∧
    FiberConstantOn [0, 1, 2] (fun h : Nat => h % 2) (fun h : Nat => h % 2) ∧
    ¬ FiberConstantOn [0, 1, 2] (fun h : Nat => h % 2) (fun h : Nat => h) := by
  decide

end ListedHistory

#print axioms licensed_induced_initial
#print axioms bytes_underdetermine_occurrence

end Aleph.LicensedFrames
