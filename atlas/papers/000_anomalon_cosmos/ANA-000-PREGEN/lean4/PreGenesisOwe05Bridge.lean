/-!
# Pre-Genesis `<>` -> `OWE-05` <-> `Beginning.lean` Self-Contained Bridge

Milestone 1 Init-only Lean 4.33.0 bridge connecting the raw mark frame (`<>` / `[0x3C, 0x3E]`)
and scoped fiber license (`OWE-05`) to the pointed one-occurrence beginning model (`oneOcc` / `d2` /
`beginningBill`).

Provenance (faithfully mirrored from pinned checkout files without Mathlib, `sorry`, or custom axioms):
- `fm/lean/AnomalonCosmos/loose_files/BoundaryReceipt.lean` (lines 8-53):
  `Receipt`, `markBytes`, `receive`, `receive_exact`, `refused_frame_none`.
- `fm/lean/AnomalonCosmos/Research/UnnamedStructure.lean` (lines 12-39, 119-120):
  `Ends`, `U0`, `PairLabel`, `SamePair`, `UnorderedOccurrence`, `Ends.ofLabel`, `boolModel`.
- `fm/lean/AnomalonCosmos/WitnessedDifference/FirstThings.lean` (lines 7-91):
  `inscription`, `TwoPointCarrier`, `floor_has_two_ends`, `decidable_two_ends_supply_floor`,
  `carrier_pair_has_unique_occurrence`, `inscription_underdetermines_floor`, `Denotes`,
  `interpreted_pair_seed_has_unique_occurrence`, `literal_does_not_denote_on_bool`.
- `fm/lean/AnomalonCosmos/WitnessedDifference/ReceiptAdmission.lean` (lines 8-73):
  `UniqueFibers`, `Licensed`, `licensed_iff_received_scope_and_unique_fibers`,
  `licensed_has_unique_occurrence`, `flip_preserves_license`, `acceptsIndexed`,
  `check_indexed_iff_licensed`.
- `fm/lean/AnomalonCosmos/loose_files/PointedInitiality.lean` (lines 99-219):
  `PtdRel`, `Hom`, `hom_ext`, `idH`, `comp`, `Initial`, `D2`, `S2`, `d2`, `s2`, `loop`, `Irrefl`,
  `d2_initial`, `initial_unique`, `initial_unique_endo`, `d2_unique_endo`,
  `d2_map_injective`, `s2_no_hom_to_d2`, `d2_map_not_injective_into_loop`.
- `fm/lean/Math/WitnessedDifference/PointingFloor.lean` (lines 215-270) &
  `fm/lean/AnomalonCosmos/Beginning.lean` (lines 73-392):
  `qRel`, `quiver_token`, `quiver_irrefl_iff`, `endS`, `endT`, `own_ends_noloop`, `glue`,
  `IsEnd`, `Supported`, `oneOcc`, `twoOcc`, `oneOcc_initial`, `oneOcc_iso_d2`,
  `twoOcc_not_initial`, `Forced`, `beginningBill`, `oneOcc_bill`, `ne_forced`,
  `beginning_embeds`, `step_oneway`, `step_carries_beginning`.
- `fm/lean/AnomalonCosmos/WitnessedDifference/BridgeObligationReductions.lean` (lines 915-929):
  `indexed_unit_relation_and_profile_irrefl_obstruction`.

Layer separation:
- Formal distinction: `PtdRel`, `Hom`, `Initial`, `oneOcc`, `d2`, `beginningBill`.
- Structural obstruction: `inscription_underdetermines_floor`, `bytes_underdetermine_occurrence`,
  `dropping_unique_fibers_collapses_relation`.
- Operational specification: `receive`, `acceptsIndexed`, `Licensed` (conditional on supplied `Terms`).
- External license (`OWE-05`): supplying `(X, report, UniqueFibers report)` from raw bytes `<>`
  remains explicitly OPEN; this file constructs the conditional bridge once those terms are supplied.
-/

namespace PreGenesisOwe05Bridge

/-! ## Part 1: Boundary Receipt (`BoundaryReceipt.lean`, lines 8-53) -/

inductive Receipt where
  | mark
  deriving DecidableEq, Repr

def markBytes : List UInt8 := [0x3C, 0x3E]

def malformedBytes : List UInt8 := [0x3C, 0x3F]

def receive (frame : List UInt8) : Option Receipt :=
  if frame = markBytes then some .mark else none

theorem receive_exact (frame : List UInt8) :
    receive frame = some .mark ↔ frame = markBytes := by
  unfold receive
  by_cases h : frame = markBytes
  · rw [if_pos h]
    exact ⟨fun _ => h, fun _ => rfl⟩
  · rw [if_neg h]
    constructor
    · intro bad
      nomatch bad
    · intro eq
      exact False.elim (h eq)

theorem refused_frame_none {frame : List UInt8} (h : frame ≠ markBytes) :
    receive frame = none := by
  unfold receive
  rw [if_neg h]

theorem malformed_bytes_refused : receive malformedBytes = none := by
  decide

/-! ## Part 2: Unnamed Structure & First Things (`UnnamedStructure.lean`, `FirstThings.lean`) -/

def inscription : String := "<>"

structure Ends (X : Type) where
  swap : X → X
  invol : ∀ x, swap (swap x) = x
  free : ∀ x, swap x ≠ x
  oneOrbit : ∃ a, ∀ x, x = a ∨ x = swap a

structure U0 where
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

def Ends.ofLabel {X : Type} [DecidableEq X] (p : PairLabel X) : Ends X := by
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

def boolModel : U0 :=
  ⟨Bool, ⟨Bool.not, by decide, by decide, ⟨false, by decide⟩⟩⟩

def TwoPointCarrier (X : Type) : Prop :=
  ∃ a b : X, a ≠ b ∧ ∀ x : X, x = a ∨ x = b

theorem floor_has_two_ends {X : Type} (ends : Ends X) : TwoPointCarrier X := by
  obtain ⟨a, cover⟩ := ends.oneOrbit
  exact ⟨a, ends.swap a, (ends.free a).symm, cover⟩

theorem decidable_two_ends_supply_floor {X : Type} [DecidableEq X]
    (two : TwoPointCarrier X) : Nonempty (Ends X) := by
  obtain ⟨a, b, distinct, cover⟩ := two
  exact ⟨Ends.ofLabel ⟨a, b, distinct, cover⟩⟩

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

theorem inscription_underdetermines_floor :
    ¬ ∃ classify : String → Bool,
      ∀ X : Type, classify inscription = true ↔ Nonempty (Ends X) := by
  rintro ⟨classify, correct⟩
  have yes := (correct Bool).mpr ⟨boolModel.ends⟩
  obtain ⟨ends⟩ := (correct Unit).mp yes
  exact ends.free () (Subsingleton.elim _ _)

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

/-! ## Part 3: Scoped Receipt Admission (`ReceiptAdmission.lean`, lines 8-73) -/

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

/-! ## Part 4: Pointed Initiality & Beginning (`PointedInitiality.lean`, `PointingFloor.lean`, `Beginning.lean`) -/

structure PtdRel where
  X : Type
  r : X → X → Prop
  a : X
  b : X
  w : r a b

structure Hom (P Q : PtdRel) where
  f : P.X → Q.X
  ha : f P.a = Q.a
  hb : f P.b = Q.b
  hr : ∀ x y, P.r x y → Q.r (f x) (f y)

theorem hom_ext {P Q : PtdRel} {h k : Hom P Q} (e : h.f = k.f) : h = k := by
  cases h
  cases k
  cases e
  rfl

def idH (P : PtdRel) : Hom P P := ⟨fun x => x, rfl, rfl, fun _ _ h => h⟩

def comp {P Q R : PtdRel} (g : Hom Q R) (h : Hom P Q) : Hom P R :=
  ⟨fun x => g.f (h.f x), (congrArg g.f h.ha).trans g.ha, (congrArg g.f h.hb).trans g.hb,
    fun x y hxy => g.hr _ _ (h.hr x y hxy)⟩

def Initial (P : PtdRel) : Prop :=
  ∀ T : PtdRel, ∃ h : Hom P T, ∀ h' : Hom P T, h' = h

def D2 (x y : Bool) : Prop := x = false ∧ y = true

def S2 (x y : Bool) : Prop := (x = false ∧ y = true) ∨ (x = true ∧ y = false)

def d2 : PtdRel := ⟨Bool, D2, false, true, ⟨rfl, rfl⟩⟩

def s2 : PtdRel := ⟨Bool, S2, false, true, Or.inl ⟨rfl, rfl⟩⟩

def loop : PtdRel := ⟨Unit, fun _ _ => True, (), (), trivial⟩

def Irrefl {X : Type} (r : X → X → Prop) : Prop := ∀ x, ¬ r x x

theorem d2_initial : Initial d2 := by
  intro T
  refine ⟨⟨fun t => cond t T.b T.a, rfl, rfl, ?_⟩, ?_⟩
  · intro x y hxy
    obtain ⟨hx, hy⟩ := hxy
    subst hx
    subst hy
    exact T.w
  · intro h'
    apply hom_ext
    funext t
    cases t with
    | false => exact h'.ha
    | true => exact h'.hb

theorem initial_unique {P : PtdRel} (hP : Initial P) {T : PtdRel} (h k : Hom P T) :
    h = k := by
  obtain ⟨u, hu⟩ := hP T
  exact (hu h).trans (hu k).symm

theorem initial_unique_endo {P : PtdRel} (hP : Initial P) (h : Hom P P) : h = idH P :=
  initial_unique hP h (idH P)

theorem d2_unique_endo (h : Hom d2 d2) : h = idH d2 := initial_unique_endo d2_initial h

theorem d2_map_injective {T : PtdRel} (hT : Irrefl T.r) (h : Hom d2 T) :
    ∀ x y : Bool, h.f x = h.f y → x = y := by
  have hne : T.a ≠ T.b := fun e => hT T.a (e ▸ T.w)
  intro x y hxy
  cases x <;> cases y
  · rfl
  · exact absurd ((h.ha.symm.trans hxy).trans h.hb) hne
  · exact absurd ((h.hb.symm.trans hxy).trans h.ha) (fun e => hne e.symm)
  · rfl

theorem s2_no_hom_to_d2 : ¬ Nonempty (Hom s2 d2) := by
  intro ⟨h⟩
  have hedge : D2 (h.f true) (h.f false) := h.hr true false (Or.inr ⟨rfl, rfl⟩)
  have h1 : h.f true = false := hedge.1
  have h2 : h.f true = true := h.hb
  rw [h1] at h2
  exact Bool.noConfusion h2

theorem d2_map_not_injective_into_loop :
    ∃ h : Hom d2 loop, (∀ h' : Hom d2 loop, h' = h) ∧ ∃ x y : Bool, h.f x = h.f y ∧ x ≠ y := by
  obtain ⟨h, hu⟩ := d2_initial loop
  exact ⟨h, hu, false, true, rfl, by decide⟩

def qRel {Oc V : Type} (s t : Oc → V) : V → V → Prop := fun x y => ∃ o, s o = x ∧ t o = y

theorem quiver_token {Oc V : Type} (s t : Oc → V) (o : Oc) : qRel s t (s o) (t o) :=
  ⟨o, rfl, rfl⟩

theorem quiver_irrefl_iff {Oc V : Type} (s t : Oc → V) :
    Irrefl (qRel s t) ↔ ∀ o, s o ≠ t o :=
  ⟨fun h o e => h (s o) ⟨o, rfl, e.symm⟩,
    fun h _ k => k.elim fun o ho => h o (ho.1.trans ho.2.symm)⟩

def endS {Oc : Type} (o : Oc) : Oc × Bool := (o, false)

def endT {Oc : Type} (o : Oc) : Oc × Bool := (o, true)

theorem own_ends_noloop {Oc : Type} (o : Oc) : endS o ≠ endT o :=
  fun e => Bool.noConfusion (congrArg Prod.snd e)

def glue {Oc V : Type} (s t : Oc → V) (p : Oc × Bool) : V := cond p.2 (t p.1) (s p.1)

def IsEnd {Oc V : Type} (s t : Oc → V) (v : V) : Prop := ∃ o, s o = v ∨ t o = v

def Supported {Oc V : Type} (s t : Oc → V) : Prop := ∀ v, IsEnd s t v

def oneOcc : PtdRel := ⟨Unit × Bool, qRel endS endT, endS (), endT (), quiver_token endS endT ()⟩

theorem oneOcc_initial : Initial oneOcc := by
  intro T
  refine ⟨⟨fun p => cond p.2 T.b T.a, rfl, rfl, ?_⟩, ?_⟩
  · rintro x y ⟨o, hs, ht⟩
    subst hs
    subst ht
    exact T.w
  · intro h'
    apply hom_ext
    funext p
    obtain ⟨u, b⟩ := p
    cases u
    cases b
    · exact h'.ha
    · exact h'.hb

theorem oneOcc_iso_d2 :
    ∃ (f : Hom oneOcc d2) (g : Hom d2 oneOcc), comp g f = idH oneOcc ∧ comp f g = idH d2 := by
  obtain ⟨f, _⟩ := oneOcc_initial d2
  obtain ⟨g, _⟩ := d2_initial oneOcc
  exact ⟨f, g, initial_unique oneOcc_initial _ _, initial_unique d2_initial _ _⟩

def twoOcc : PtdRel :=
  ⟨Bool × Bool, qRel endS endT, endS false, endT false, quiver_token endS endT false⟩

def twoOccA : Hom twoOcc s2 :=
  ⟨fun p => p.2, rfl, rfl, by
    rintro x y ⟨o, hs, ht⟩
    subst hs
    subst ht
    exact Or.inl ⟨rfl, rfl⟩⟩

def twoOccB : Hom twoOcc s2 :=
  ⟨fun p => cond p.1 (!p.2) p.2, rfl, rfl, by
    rintro x y ⟨o, hs, ht⟩
    subst hs
    subst ht
    cases o
    · exact Or.inl ⟨rfl, rfl⟩
    · exact Or.inr ⟨rfl, rfl⟩⟩

theorem twoOcc_not_initial : ¬ Initial twoOcc := by
  intro h
  obtain ⟨u, hu⟩ := h s2
  have eqAB : twoOccA = twoOccB := (hu twoOccA).trans (hu twoOccB).symm
  have hval : twoOccA.f (true, false) = twoOccB.f (true, false) := by rw [eqAB]
  exact Bool.noConfusion hval

def Forced {M : Type 1} (bill fact : M → Prop) : Prop := ∀ m, bill m → fact m

def beginningBill (P : PtdRel) : Prop := Irrefl P.r

theorem oneOcc_bill : beginningBill oneOcc :=
  fun x => (quiver_irrefl_iff endS endT).mpr own_ends_noloop x

theorem ne_forced : Forced beginningBill (fun P => P.a ≠ P.b) :=
  fun P hP e => hP P.a (e ▸ P.w)

theorem beginning_embeds (T : PtdRel) (hT : beginningBill T) (h : Hom oneOcc T) :
    ∀ x y : oneOcc.X, h.f x = h.f y → x = y := by
  have hne : T.a ≠ T.b := ne_forced T hT
  rintro ⟨u, b⟩ ⟨u', b'⟩ e
  cases u
  cases u'
  cases b <;> cases b'
  · rfl
  · exact absurd ((h.ha.symm.trans e).trans h.hb) hne
  · exact absurd ((h.hb.symm.trans e).trans h.ha) (fun k => hne k.symm)
  · rfl

theorem step_oneway {S : Type} (step : S → S → Prop) (mu : S → Nat)
    (hmu : ∀ x y, step x y → mu x < mu y) :
    (∀ x, ¬ step x x) ∧ (∀ x y, step x y → ¬ step y x) :=
  ⟨fun x h => Nat.lt_irrefl _ (hmu x x h),
   fun x y h h' => Nat.lt_irrefl _ (Nat.lt_trans (hmu x y h) (hmu y x h'))⟩

theorem step_carries_beginning {S : Type} (step : S → S → Prop) (mu : S → Nat)
    (hmu : ∀ x y, step x y → mu x < mu y) (s s' : S) (h : step s s') :
    beginningBill ⟨S, step, s, s', h⟩ ∧
      ∀ k : Hom oneOcc ⟨S, step, s, s', h⟩, ∀ x y, k.f x = k.f y → x = y :=
  ⟨(step_oneway step mu hmu).1,
   fun k => beginning_embeds ⟨S, step, s, s', h⟩ (step_oneway step mu hmu).1 k⟩

/-! ## Part 5: Exact Bridge (`OWE-05` Supplied `Terms` -> `beginningBill` + `oneOcc` / `d2`) -/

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

/-- Under `UniqueFibers`, any `false`/`true` endpoints yield an initial `PtdRel` without
needing `DecidableEq X` or `Classical.choice`: `report` itself routes `cond (report x)`. -/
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

/-- Data-level bridge theorem: given supplied `Terms` `(frame = markBytes, rScope = repScope,
report, UniqueFibers report)` and endpoints `(a, b)`, `inducedPtdRel report a b ha hb` models
`beginningBill`, has an explicit isomorphism in `PtdRel` to `oneOcc` and `d2`, and embeds
injectively from `oneOcc`. -/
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

/-- Exact Prop-level bridge theorem directly from `Licensed frame rScope repScope report`:
supplied `Terms` alone construct a `beginningBill` model isomorphic to `oneOcc` and `d2`
and yield the unique `Denotes inscription` occurrence in `UnorderedOccurrence X`. -/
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

/-- Indexed finite-table bridge: when `acceptsIndexed` accepts `(repScope, bits)`, the table
induces a `beginningBill` model on `Fin bits.length` isomorphic to `oneOcc` and `d2`. -/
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

/-! ## Part 6: Negative Witnesses, Open-Bridge Boundaries & Running Pair `(x, y)` -/

/-- `Unit`-carrier irreflexive obstruction (faithful mirror of
`indexed_unit_relation_and_profile_irrefl_obstruction` in `BridgeObligationReductions.lean`). -/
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

/-- Negative witness 1: raw bytes `markBytes` (`"<>"`) underdetermine an occurrence and
cannot yield a `Unit`-carrier model of `beginningBill`. -/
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

/-- Negative witness 2: dropping `UniqueFibers` (e.g., constant report `fun _ => false` on
`Bool`) passes frame and scope checks yet collapses the induced relation to everywhere-false,
and is rejected by `acceptsIndexed` on both `[false, false]` and duplicate-fiber `[false, true, false]`. -/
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
`R(x) = R(y) = some .mark` (`markBytes`), yet `x` satisfies `Licensed` and induces a
`beginningBill` model isomorphic to `oneOcc` and `d2` (`A(x) = true`), whereas `y` fails
`Licensed` and admits no `beginningBill` model on `Unit` (`A(y) = false`). -/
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

end PreGenesisOwe05Bridge

/-! ## Axiom Audit (`#print axioms`) -/

#print axioms PreGenesisOwe05Bridge.receive_exact
#print axioms PreGenesisOwe05Bridge.inscription_underdetermines_floor
#print axioms PreGenesisOwe05Bridge.licensed_has_unique_occurrence
#print axioms PreGenesisOwe05Bridge.oneOcc_iso_d2
#print axioms PreGenesisOwe05Bridge.licensed_induced_initial
#print axioms PreGenesisOwe05Bridge.licensed_induced_iso_oneOcc_and_d2
#print axioms PreGenesisOwe05Bridge.licensed_models_beginning_and_iso_oneOcc
#print axioms PreGenesisOwe05Bridge.acceptsIndexed_models_beginning
#print axioms PreGenesisOwe05Bridge.bytes_underdetermine_occurrence
#print axioms PreGenesisOwe05Bridge.dropping_unique_fibers_collapses_relation
#print axioms PreGenesisOwe05Bridge.pregenesis_running_pair
