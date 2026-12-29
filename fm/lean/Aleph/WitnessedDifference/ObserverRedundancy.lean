/-!
# Seat redundancy: how many seats separate a pair, and how many may fail

Source: 19L57G1 at revision 217130a61a1c591d42f746f7508ffa27b6f7b03b, paths
`research/institution_forces/lean/ResearchInstitutionForces/Joint.lean`
(`redundancy`, `redundancy_append`, `redundancy_symm`, `redundancy_le_length`,
`knows_iff_redundancy`, `duplicate_counts_twice`),
`research/institution_forces/lean/ResearchInstitutionForces/Robust.lean`
(`Repl`, `Del`, `robust_iff`, `deletion_robust_iff`, `robust_parity_half`) and
`research/institution_forces/lean/ResearchInstitutionForces/Staleness.lean`
(`removal_iff`, `extension_iff`, `extension_breaks`, `relabel_can_be_harmless`,
`relabel_can_break`, `removal_count_not_necessary`). The sources import the legacy
`Compression` and `ResearchTwoTheorems.Institution` libraries; this module is a Lean 4.33
core-only reconstruction with no import, defining the minimal local `SigEq` and `Knows`.

Provenance. The carried declarations and their proofs follow the legacy ones closely
(mostly the same statements and proof structure, with the local definitions substituted for
the legacy imports). New here: the local `SigEq`, `Knows`, `sigList`, `knows_iff_factors`,
the fixtures `parity_replaced_breaks`, `deletion_parity_half`, `removal_count_not_necessary`
in its stated-reading form and `relabel_not_decided_by_counts`, the threshold statement
below, and this header. This is not an independent rebuild.

Omega neighbours not imported. `ObserverResolution` (kernel preorder, pigeonhole limits) and
`ObserverAdapterCompleteness` (`faithful_completion_iff_joint_fiber_constancy`, joint-report
fiber constancy) are neighbours but neither is imported: their statements carry no seat
counts, and `faithful_completion_iff_joint_fiber_constancy` is not equivalent to
`knows_iff_redundancy` (it has no separating-seat count and no replacement or deletion
grammar). Nothing here uses them, so no import is needed.

Layer: formal distinction. A finite, decidable count (the number of seats that separate two
points) is shown to be exactly the threshold for a stated robustness property. It is not a
statement about any real institution, committee or physical apparatus, not an
operational specification, and not a performed witnessing.

Setting. The carrier is `D : List Nat`; a seat is a position in a list `Q` of presentations
`Nat → Nat`. `Knows D Q q` says that `q` is determined on `D` by the joint answers of the
seats of `Q` (`SigEq`: all seats agree on the pair). `knows_iff_factors` states that this is
a factoring reading: `q` factors through `sigList Q`, the joint answer list (a `List Nat`),
with an explicit factoring map built by list search. This is not the legacy factoring
through `pQ : Nat → Nat`, the joint presentation; no `pQ` is defined here.

Overlap note. A sibling module `WitnessedDifference.FamilyKnowledge` is built in parallel
with overlapping vocabulary (`Knows`, `SigEq`). This module imports nothing from it; the
two sets of definitions are local and separate, and agreement of the two is not stated here.

Content.
* `redundancy Q x y` counts the seats of `Q` separating `x` from `y`: additive over append
  (`redundancy_append`), symmetric (`redundancy_symm`), at most the number of seats
  (`redundancy_le_length`), positive exactly when some member separates
  (`redundancy_pos_iff`, `redundancy_pos_iff_not_sigEq`).
* `knows_iff_redundancy`: `Knows D Q q` iff every `q`-separated pair of `D` has positive
  redundancy.
* `Repl k Q Q'` (at most `k` seats replaced, any presentation allowed) and `Del k Q K`
  (at most `k` seats deleted) are the two grammars; the count `k` is their only cost.
  `robust_iff` and `deletion_robust_iff` state that every family reachable within the
  grammar still knows `q` iff every `q`-separated pair of `D` has at least `k + 1`
  separating seats.
* `removal_iff`: the kept seats `K` of `K ++ R` know `q` iff each separated pair has more
  separating seats in `K ++ R` than in `R`. `extension_iff`: given `Knows D Q q`, knowledge
  survives adding the point `x` to the carrier iff `q` is constant on the `Q`-class of `x`.
* Relabel witnesses on `[0, 1, 2, 3]` with seats `[parity, half]`: the bijection `swap02`
  applied to the parity seat keeps knowledge of the identity, `swap12` breaks it, with the
  same seat count and the same length (`relabel_can_be_harmless`, `relabel_can_break`,
  `relabel_not_decided_by_counts`, which also equates the per-seat separated-pair counts).

Threshold statement (the minimum). Task: keep `Knows D · q` for a fixed question `q` and
carrier `D`. Comparison class: every family `Q'` with `Repl k Q Q'` (same length, at most
`k` positions changed, each to an arbitrary `Nat → Nat`), respectively every `K` with
`Del k Q K`. Cost measure: the number of changed or deleted seats, each costing `1`; no
other cost. Under this comparison class and cost, the least number of seat changes that can
break knowledge is the least redundancy over `q`-separated pairs of `D`: `k` changes are
survivable for all choices iff that least redundancy is at least `k + 1`. The least
breaking cost is exact for this grammar only; it says nothing about other cost measures
(weighted seats, correlated failures, changes that must be consistent across seats).

Admissions, by name:
* `S0_lean_core_host`: Lean 4.33 core as host logic.
* Chosen carrier `List Nat`, presentations `Nat → Nat`: the quantifiers over `Nat → Nat`
  (replacement ranges over all of them) are the metatheory's.
* Seats are list positions; a duplicated presentation is two seats and counts twice
  (`duplicate_counts_twice`). Knowledge does not see the duplication
  (`duplicate_knows_inert`). Robustness counts therefore assume duplicated seats fail
  independently; one source feeding both copies would make the count overstate robustness.
* Chosen readout: `Knows` is determination of `q` by the seat answers on `D`
  (`knows_iff_factors` for the factoring form). `DecidableEq Nat` is used throughout.

Restated against the legacy sources. The legacy `Knows` is `FactorsOn D (pQ D Q) q` with
the joint presentation `pQ`; here it is defined by determination and tied back by
`knows_iff_factors`. The legacy `robustB` Boolean and its correctness theorem are not
carried; the fixtures instead use `decide` on the proposition directly. The legacy
`knows_family_iff_joint`, `seat_corruption_iff`, target admission (`target_member_preserves`)
and ballot compression are not carried. The legacy `robust_iff` necessity direction builds
the replacement by a constant `0` on each separating seat (`blunt`); the same construction
is used here, with `agreeing` (drop the separating seats) for deletion.

Negative fixtures, decided or closed by explicit witnesses: `robust_parity_half` (the
family `[parity, half]` has threshold exactly `0` for the identity: it knows it, one
replaced seat can break it; duplicated, threshold exactly `1`), `parity_replaced_breaks`
(an explicit replacement of the parity seat by a constant that breaks knowledge),
`deletion_parity_half` (the deletion analogue), `removal_count_not_necessary` (the count
is sufficient for every removal of that size, not necessary for a given one),
`extension_breaks` (carrier extension can break knowledge), and the relabel pair.

OPEN/OWED: no cost model other than the seat count is treated; no probabilistic or
correlated failure model; no link to the sibling module is stated; the legacy ballot,
target and corruption results are left out.
-/

namespace WitnessedDifference.ObserverRedundancy

/-- A seat's presentation. -/
abbrev Pres := Nat → Nat

/-- Two points are `Q`-equivalent when every seat of `Q` gives them the same answer. -/
def SigEq (Q : List Pres) (x y : Nat) : Prop := ∀ m, m ∈ Q → m x = m y

instance (Q : List Pres) (x y : Nat) : Decidable (SigEq Q x y) :=
  inferInstanceAs (Decidable (∀ m, m ∈ Q → m x = m y))

/-- `Q` knows `q` on `D`: `q` is determined on `D` by the joint answers of the seats. -/
def Knows (D : List Nat) (Q : List Pres) (q : Pres) : Prop :=
  ∀ x, x ∈ D → ∀ y, y ∈ D → SigEq Q x y → q x = q y

instance (D : List Nat) (Q : List Pres) (q : Pres) : Decidable (Knows D Q q) :=
  inferInstanceAs (Decidable (∀ x, x ∈ D → ∀ y, y ∈ D → SigEq Q x y → q x = q y))

/-- The joint answer list of the seats at a point. -/
def sigList (Q : List Pres) (x : Nat) : List Nat := Q.map (fun m => m x)

theorem sigEq_iff_sigList (Q : List Pres) (x y : Nat) :
    SigEq Q x y ↔ sigList Q x = sigList Q y := by
  induction Q with
  | nil => exact ⟨fun _ => rfl, fun _ m hm => by cases hm⟩
  | cons m Q ih =>
    unfold SigEq sigList at *
    simp only [List.map_cons, List.cons.injEq, List.mem_cons]
    constructor
    · intro h
      exact ⟨h m (Or.inl rfl), ih.mp (fun p hp => h p (Or.inr hp))⟩
    · rintro ⟨h1, h2⟩ p (hp | hp)
      · rw [hp]; exact h1
      · exact ih.mpr h2 p hp

/-- Knowledge is factoring through `sigList Q`, the joint answer list (a `List Nat`), not
through the legacy joint presentation `pQ : Nat → Nat`. The factoring map is explicit (a list
search over `D`, no choice principle). -/
theorem knows_iff_factors (D : List Nat) (Q : List Pres) (q : Pres) :
    Knows D Q q ↔ ∃ f : List Nat → Nat, ∀ x, x ∈ D → f (sigList Q x) = q x := by
  constructor
  · intro h
    refine ⟨fun s => match D.find? (fun x => decide (sigList Q x = s)) with
      | some x => q x
      | none => 0, ?_⟩
    intro x hx
    have hex : (D.find? (fun z => decide (sigList Q z = sigList Q x))).isSome = true :=
      List.find?_isSome.mpr ⟨x, hx, by simp⟩
    cases hf : D.find? (fun z => decide (sigList Q z = sigList Q x)) with
    | none => rw [hf] at hex; cases hex
    | some x' =>
      have h1 := List.find?_some hf
      have h2 := List.mem_of_find?_eq_some hf
      dsimp only
      rw [hf]
      exact h x' h2 x hx ((sigEq_iff_sigList Q x' x).mpr (of_decide_eq_true h1))
  · rintro ⟨f, hf⟩ x hx y hy hs
    rw [← hf x hx, ← hf y hy, (sigEq_iff_sigList Q x y).mp hs]

/-! ## Redundancy -/

/-- One seat's contribution: `1` when the seat tells `x` from `y`. -/
def sepCount (m : Pres) (x y : Nat) : Nat := if m x = m y then 0 else 1

/-- The number of seats of `Q` that tell `x` from `y`, counted by position. -/
def redundancy : List Pres → Nat → Nat → Nat
  | [], _, _ => 0
  | m :: Q, x, y => sepCount m x y + redundancy Q x y

theorem sepCount_le_one (m : Pres) (x y : Nat) : sepCount m x y ≤ 1 := by
  unfold sepCount
  split <;> omega

theorem sepCount_eq_zero {m : Pres} {x y : Nat} (h : m x = m y) : sepCount m x y = 0 := by
  unfold sepCount; rw [if_pos h]

theorem sepCount_eq_one {m : Pres} {x y : Nat} (h : m x ≠ m y) : sepCount m x y = 1 := by
  unfold sepCount; rw [if_neg h]

theorem redundancy_cons (m : Pres) (Q : List Pres) (x y : Nat) :
    redundancy (m :: Q) x y = sepCount m x y + redundancy Q x y := rfl

/-- Redundancy is additive over append. -/
theorem redundancy_append (Q R : List Pres) (x y : Nat) :
    redundancy (Q ++ R) x y = redundancy Q x y + redundancy R x y := by
  induction Q with
  | nil => simp [redundancy]
  | cons m Q ih =>
    rw [List.cons_append, redundancy_cons, redundancy_cons, ih, Nat.add_assoc]

/-- Redundancy is at most the number of seats. -/
theorem redundancy_le_length (Q : List Pres) (x y : Nat) : redundancy Q x y ≤ Q.length := by
  induction Q with
  | nil => exact Nat.le_refl 0
  | cons m Q ih =>
    have := sepCount_le_one m x y
    rw [redundancy_cons, List.length_cons]
    omega

/-- Redundancy is symmetric in the pair. -/
theorem redundancy_symm (Q : List Pres) (x y : Nat) : redundancy Q x y = redundancy Q y x := by
  induction Q with
  | nil => rfl
  | cons m Q ih =>
    rw [redundancy_cons, redundancy_cons, ih]
    unfold sepCount
    by_cases h : m x = m y
    · rw [if_pos h, if_pos h.symm]
    · rw [if_neg h, if_neg (fun e => h e.symm)]

/-- A pair has a separating seat exactly when some member separates it. -/
theorem redundancy_pos_iff (Q : List Pres) (x y : Nat) :
    0 < redundancy Q x y ↔ ∃ m, m ∈ Q ∧ m x ≠ m y := by
  induction Q with
  | nil =>
    constructor
    · intro h; exact absurd h (Nat.lt_irrefl 0)
    · rintro ⟨m, hm, _⟩; cases hm
  | cons m Q ih =>
    rw [redundancy_cons]
    constructor
    · intro h
      by_cases e : m x = m y
      · rw [sepCount_eq_zero e, Nat.zero_add] at h
        obtain ⟨m', hm', hne⟩ := ih.mp h
        exact ⟨m', List.mem_cons_of_mem _ hm', hne⟩
      · exact ⟨m, List.mem_cons_self, e⟩
    · rintro ⟨m', hm', hne⟩
      cases hm' with
      | head =>
        rw [sepCount_eq_one hne]
        omega
      | tail _ hm'' =>
        have := ih.mpr ⟨m', hm'', hne⟩
        omega

/-- Positive redundancy is failure of `SigEq`. -/
theorem redundancy_pos_iff_not_sigEq (Q : List Pres) (x y : Nat) :
    0 < redundancy Q x y ↔ ¬ SigEq Q x y := by
  rw [redundancy_pos_iff]
  constructor
  · rintro ⟨m, hm, hne⟩ hs
    exact hne (hs m hm)
  · intro h
    by_cases hex : ∃ m, m ∈ Q ∧ m x ≠ m y
    · exact hex
    · exact absurd (fun m hm => by
        by_cases e : m x = m y
        · exact e
        · exact absurd ⟨m, hm, e⟩ hex) h

/-- Knowledge as a seat count: every `q`-separated pair of `D` has a separating seat. -/
theorem knows_iff_redundancy (D : List Nat) (Q : List Pres) (q : Pres) :
    Knows D Q q ↔ ∀ x, x ∈ D → ∀ y, y ∈ D → q x ≠ q y → 0 < redundancy Q x y := by
  constructor
  · intro h x hx y hy hne
    exact (redundancy_pos_iff_not_sigEq Q x y).mpr (fun hs => hne (h x hx y hy hs))
  · intro h x hx y hy hs
    by_cases e : q x = q y
    · exact e
    · exact absurd hs ((redundancy_pos_iff_not_sigEq Q x y).mp (h x hx y hy e))

/-- A duplicated separating member is two seats: it raises the count by one. -/
theorem duplicate_counts_twice (m : Pres) (Q : List Pres) {x y : Nat} (h : m x ≠ m y) :
    redundancy (m :: m :: Q) x y = redundancy (m :: Q) x y + 1 := by
  rw [redundancy_cons, redundancy_cons, sepCount_eq_one h]
  omega

/-- Knowledge does not see the duplicate. -/
theorem duplicate_knows_inert (D : List Nat) (m : Pres) (Q : List Pres) (q : Pres) :
    Knows D (m :: m :: Q) q ↔ Knows D (m :: Q) q := by
  have key : ∀ x y, SigEq (m :: m :: Q) x y ↔ SigEq (m :: Q) x y := by
    intro x y
    constructor
    · intro h p hp
      apply h
      rcases List.mem_cons.mp hp with e | e
      · rw [e]; exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ e)
    · intro h p hp
      rcases List.mem_cons.mp hp with e | e
      · exact h p (by rw [e]; exact List.mem_cons_self)
      · exact h p e
  unfold Knows
  constructor
  · intro h x hx y hy hs; exact h x hx y hy ((key x y).mpr hs)
  · intro h x hx y hy hs; exact h x hx y hy ((key x y).mp hs)

/-! ## Replacement grammar -/

/-- `Repl k Q Q'`: `Q'` is `Q` with at most `k` seats replaced. Same length; a replaced seat
may receive any presentation, including its own. One constructor per seat, so "at most `k`"
is a count of constructors. -/
inductive Repl : Nat → List Pres → List Pres → Prop
  | nil (k : Nat) : Repl k [] []
  | keep {k : Nat} {Q Q' : List Pres} (m : Pres) : Repl k Q Q' → Repl k (m :: Q) (m :: Q')
  | swap {k : Nat} {Q Q' : List Pres} (m m' : Pres) :
      Repl k Q Q' → Repl (k + 1) (m :: Q) (m' :: Q')

/-- A budget bound can be raised. -/
theorem repl_mono {k : Nat} {Q Q' : List Pres} (h : Repl k Q Q') :
    ∀ k', k ≤ k' → Repl k' Q Q' := by
  induction h with
  | nil _ => intro k' _; exact Repl.nil k'
  | keep m _ ih => intro k' hk; exact Repl.keep m (ih k' hk)
  | @swap j _ _ m m' _ ih =>
    intro k' hk
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hk
    have e : j + 1 + d = (j + d) + 1 := by omega
    rw [e]
    exact Repl.swap m m' (ih (j + d) (Nat.le_add_right j d))

/-- Replacing at most `k` seats lowers any redundancy by at most `k`. -/
theorem redundancy_le_repl {k : Nat} {Q Q' : List Pres} (h : Repl k Q Q') (x y : Nat) :
    redundancy Q x y ≤ k + redundancy Q' x y := by
  induction h with
  | nil k => exact Nat.zero_le _
  | keep m _ ih =>
    rw [redundancy_cons, redundancy_cons]
    omega
  | swap m m' _ ih =>
    have := sepCount_le_one m x y
    rw [redundancy_cons, redundancy_cons]
    omega

/-- Replace every seat that separates `x` from `y` by the constant `0`. -/
def blunt (x y : Nat) : List Pres → List Pres
  | [] => []
  | m :: Q => (if m x = m y then m else fun _ => 0) :: blunt x y Q

theorem repl_blunt (x y : Nat) :
    ∀ Q : List Pres, Repl (redundancy Q x y) Q (blunt x y Q) := by
  intro Q
  induction Q with
  | nil => exact Repl.nil 0
  | cons m Q ih =>
    show Repl (sepCount m x y + redundancy Q x y) (m :: Q)
      ((if m x = m y then m else fun _ => 0) :: blunt x y Q)
    by_cases e : m x = m y
    · rw [if_pos e, sepCount_eq_zero e, Nat.zero_add]
      exact Repl.keep m ih
    · rw [if_neg e, sepCount_eq_one e, Nat.add_comm]
      exact Repl.swap m _ ih

theorem sigEq_blunt (x y : Nat) : ∀ Q : List Pres, SigEq (blunt x y Q) x y := by
  intro Q
  induction Q with
  | nil => intro p hp; cases hp
  | cons m Q ih =>
    intro p hp
    rcases List.mem_cons.mp hp with h | h
    · rw [h]
      by_cases e : m x = m y
      · rw [if_pos e]; exact e
      · rw [if_neg e]
    · exact ih p h

/-- Robustness threshold for replacement. Task: keep `Knows D · q`. Comparison class: all
`Q'` with at most `k` seats replaced by any presentation. Cost: the count `k`. Every such
`Q'` knows `q` iff every `q`-separated pair of `D` has at least `k + 1` separating seats. -/
theorem robust_iff (D : List Nat) (Q : List Pres) (q : Pres) (k : Nat) :
    (∀ Q', Repl k Q Q' → Knows D Q' q) ↔
      ∀ x, x ∈ D → ∀ y, y ∈ D → q x ≠ q y → k + 1 ≤ redundancy Q x y := by
  constructor
  · intro h x hx y hy hne
    by_cases hle : k + 1 ≤ redundancy Q x y
    · exact hle
    · exfalso
      have hk := h (blunt x y Q) (repl_mono (repl_blunt x y Q) k (by omega))
      exact hne (hk x hx y hy (sigEq_blunt x y Q))
  · intro h Q' hr x hx y hy hs
    by_cases e : q x = q y
    · exact e
    · exfalso
      have h1 := h x hx y hy e
      have h2 := redundancy_le_repl hr x y
      have h3 := (redundancy_pos_iff_not_sigEq Q' x y).mp (by omega)
      exact h3 hs

/-! ## Deletion grammar -/

/-- `Del k Q K`: `K` is `Q` with at most `k` seats deleted. -/
inductive Del : Nat → List Pres → List Pres → Prop
  | nil (k : Nat) : Del k [] []
  | keep {k : Nat} {Q K : List Pres} (m : Pres) : Del k Q K → Del k (m :: Q) (m :: K)
  | drop {k : Nat} {Q K : List Pres} (m : Pres) : Del k Q K → Del (k + 1) (m :: Q) K

/-- A budget bound can be raised. -/
theorem del_mono {k : Nat} {Q K : List Pres} (h : Del k Q K) :
    ∀ k', k ≤ k' → Del k' Q K := by
  induction h with
  | nil _ => intro k' _; exact Del.nil k'
  | keep m _ ih => intro k' hk; exact Del.keep m (ih k' hk)
  | @drop j _ _ m _ ih =>
    intro k' hk
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hk
    have e : j + 1 + d = (j + d) + 1 := by omega
    rw [e]
    exact Del.drop m (ih (j + d) (Nat.le_add_right j d))

/-- Deleting at most `k` seats lowers any redundancy by at most `k`. -/
theorem redundancy_le_del {k : Nat} {Q K : List Pres} (h : Del k Q K) (x y : Nat) :
    redundancy Q x y ≤ k + redundancy K x y := by
  induction h with
  | nil k => exact Nat.zero_le _
  | keep m _ ih =>
    rw [redundancy_cons, redundancy_cons]
    omega
  | drop m _ ih =>
    have := sepCount_le_one m x y
    rw [redundancy_cons]
    omega

/-- Keep only the seats that do not separate `x` from `y`. -/
def agreeing (x y : Nat) : List Pres → List Pres
  | [] => []
  | m :: Q => if m x = m y then m :: agreeing x y Q else agreeing x y Q

theorem del_agreeing (x y : Nat) :
    ∀ Q : List Pres, Del (redundancy Q x y) Q (agreeing x y Q) := by
  intro Q
  induction Q with
  | nil => exact Del.nil 0
  | cons m Q ih =>
    show Del (sepCount m x y + redundancy Q x y) (m :: Q)
      (if m x = m y then m :: agreeing x y Q else agreeing x y Q)
    by_cases e : m x = m y
    · rw [if_pos e, sepCount_eq_zero e, Nat.zero_add]
      exact Del.keep m ih
    · rw [if_neg e, sepCount_eq_one e, Nat.add_comm]
      exact Del.drop m ih

theorem sigEq_agreeing (x y : Nat) : ∀ Q : List Pres, SigEq (agreeing x y Q) x y := by
  intro Q
  induction Q with
  | nil => intro p hp; cases hp
  | cons m Q ih =>
    intro p hp
    have hp' : p ∈ (if m x = m y then m :: agreeing x y Q else agreeing x y Q) := hp
    by_cases e : m x = m y
    · rw [if_pos e] at hp'
      rcases List.mem_cons.mp hp' with h | h
      · rw [h]; exact e
      · exact ih p h
    · rw [if_neg e] at hp'
      exact ih p hp'

/-- Robustness threshold for deletion. Task: keep `Knows D · q`. Comparison class: all `K`
obtained by deleting at most `k` seats. Cost: the count `k`. The threshold is the same
`k + 1` as for replacement. -/
theorem deletion_robust_iff (D : List Nat) (Q : List Pres) (q : Pres) (k : Nat) :
    (∀ K, Del k Q K → Knows D K q) ↔
      ∀ x, x ∈ D → ∀ y, y ∈ D → q x ≠ q y → k + 1 ≤ redundancy Q x y := by
  constructor
  · intro h x hx y hy hne
    by_cases hle : k + 1 ≤ redundancy Q x y
    · exact hle
    · exfalso
      have hk := h (agreeing x y Q) (del_mono (del_agreeing x y Q) k (by omega))
      exact hne (hk x hx y hy (sigEq_agreeing x y Q))
  · intro h K hd x hx y hy hs
    by_cases e : q x = q y
    · exact e
    · exfalso
      have h1 := h x hx y hy e
      have h2 := redundancy_le_del hd x y
      have h3 := (redundancy_pos_iff_not_sigEq K x y).mp (by omega)
      exact h3 hs

/-! ## Removal and carrier extension -/

/-- Removal: the kept seats `K` of `K ++ R` know `q` iff every `q`-separated pair has more
separating seats in `K ++ R` than in the removed seats `R`. -/
theorem removal_iff (D : List Nat) (K R : List Pres) (q : Pres) :
    Knows D K q ↔
      ∀ x, x ∈ D → ∀ y, y ∈ D → q x ≠ q y →
        redundancy R x y < redundancy (K ++ R) x y := by
  rw [knows_iff_redundancy]
  constructor
  · intro h x hx y hy hne
    have h1 := h x hx y hy hne
    rw [redundancy_append]
    omega
  · intro h x hx y hy hne
    have h1 := h x hx y hy hne
    rw [redundancy_append] at h1
    omega

theorem sigEq_symm {Q : List Pres} {x y : Nat} (h : SigEq Q x y) : SigEq Q y x :=
  fun p hp => (h p hp).symm

/-- Carrier extension: given `Knows D Q q`, knowledge on `D ++ [x]` holds iff `q` is constant
on the `Q`-class of `x` inside `D ++ [x]`. The hypothesis is used: it supplies the pairs
inside `D`. -/
theorem extension_iff (D : List Nat) (Q : List Pres) (q : Pres) (x : Nat)
    (h : Knows D Q q) :
    Knows (D ++ [x]) Q q ↔ ∀ y, y ∈ D ++ [x] → SigEq Q x y → q x = q y := by
  have hxD : x ∈ D ++ [x] := List.mem_append_right D (List.mem_singleton_self x)
  constructor
  · intro hk y hy hs
    exact hk x hxD y hy hs
  · intro hc a ha b hb hs
    rcases List.mem_append.mp ha with ha' | ha' <;>
      rcases List.mem_append.mp hb with hb' | hb'
    · exact h a ha' b hb' hs
    · rw [List.mem_singleton.mp hb'] at hs ⊢
      exact (hc a ha (sigEq_symm hs)).symm
    · rw [List.mem_singleton.mp ha'] at hs ⊢
      exact hc b hb hs
    · rw [List.mem_singleton.mp ha', List.mem_singleton.mp hb']

/-! ## Fixtures on the four-point carrier -/

/-- The parity seat. -/
def parity (x : Nat) : Nat := x % 2

/-- The half seat. -/
def half (x : Nat) : Nat := x / 2

/-- Threshold fixtures. `[parity, half]` knows the identity on `[0..3]` with no slack
(threshold `0`: one replaced seat can break it); duplicated, every identity-separated pair has
at least two seats, so one replacement cannot break it and two can. -/
theorem robust_parity_half :
    (∀ Q', Repl 0 [parity, half] Q' → Knows [0, 1, 2, 3] Q' (fun x => x)) ∧
    ¬ (∀ Q', Repl 1 [parity, half] Q' → Knows [0, 1, 2, 3] Q' (fun x => x)) ∧
    (∀ Q', Repl 1 [parity, half, parity, half] Q' → Knows [0, 1, 2, 3] Q' (fun x => x)) ∧
    ¬ (∀ Q', Repl 2 [parity, half, parity, half] Q' → Knows [0, 1, 2, 3] Q' (fun x => x)) := by
  refine ⟨(robust_iff _ _ _ 0).mpr (by unfold parity half; decide), ?_,
    (robust_iff _ _ _ 1).mpr (by unfold parity half; decide), ?_⟩
  · intro h
    have := (robust_iff _ _ _ 1).mp h
    revert this; unfold parity half; decide
  · intro h
    have := (robust_iff _ _ _ 2).mp h
    revert this; unfold parity half; decide

/-- Explicit break: replacing the parity seat by the constant `0` is one replacement and
destroys knowledge of the identity. -/
theorem parity_replaced_breaks :
    Repl 1 [parity, half] [fun _ => 0, half] ∧
    ¬ Knows [0, 1, 2, 3] [fun _ => 0, half] (fun x => x) := by
  refine ⟨Repl.swap parity _ (Repl.keep half (Repl.nil 0)), ?_⟩
  unfold half
  decide

/-- The deletion thresholds on the same families agree with the replacement thresholds. -/
theorem deletion_parity_half :
    (∀ K, Del 0 [parity, half] K → Knows [0, 1, 2, 3] K (fun x => x)) ∧
    ¬ (∀ K, Del 1 [parity, half] K → Knows [0, 1, 2, 3] K (fun x => x)) ∧
    (∀ K, Del 1 [parity, half, parity, half] K → Knows [0, 1, 2, 3] K (fun x => x)) ∧
    ¬ (∀ K, Del 2 [parity, half, parity, half] K → Knows [0, 1, 2, 3] K (fun x => x)) := by
  refine ⟨(deletion_robust_iff _ _ _ 0).mpr (by unfold parity half; decide), ?_,
    (deletion_robust_iff _ _ _ 1).mpr (by unfold parity half; decide), ?_⟩
  · intro h
    have := (deletion_robust_iff _ _ _ 1).mp h
    revert this; unfold parity half; decide
  · intro h
    have := (deletion_robust_iff _ _ _ 2).mp h
    revert this; unfold parity half; decide

/-- The `k + 1` count (here `k = 1` removed seat) is not necessary for a particular removal:
removing the constant seat from `[id, const]` leaves `[id]`, which knows the identity on
`[0, 1]`, while the count condition for one removal fails (the pair `0, 1` has only one
separating seat). -/
theorem removal_count_not_necessary :
    Knows [0, 1] [fun x => x] (fun x => x) ∧
    ¬ (∀ x, x ∈ [0, 1] → ∀ y, y ∈ [0, 1] → x ≠ y →
        1 + 1 ≤ redundancy ([fun x => x] ++ [fun _ => 0]) x y) := by
  decide

/-- Extension can break knowledge: on `[0, 2]`, `[half]` knows `parity` (constant there);
adding `1`, which `half` puts with `0`, breaks it. -/
theorem extension_breaks :
    Knows [0, 2] [half] parity ∧ ¬ Knows ([0, 2] ++ [1]) [half] parity := by
  unfold half parity
  decide

/-- Swap of `0` and `2`. -/
def swap02 (x : Nat) : Nat := if x = 0 then 2 else if x = 2 then 0 else x

/-- Swap of `1` and `2`. -/
def swap12 (x : Nat) : Nat := if x = 1 then 2 else if x = 2 then 1 else x

/-- A bijective relabelling of one seat can be harmless where the count says nothing: `half`
alone does not know the identity, yet relabelling the parity seat by `swap02` keeps it. -/
theorem relabel_can_be_harmless :
    (∀ x, x ∈ [0, 1, 2, 3] → swap02 (swap02 x) = x) ∧
    Knows [0, 1, 2, 3] [parity, half] (fun x => x) ∧
    Knows [0, 1, 2, 3] [fun x => parity (swap02 x), half] (fun x => x) ∧
    ¬ Knows [0, 1, 2, 3] [half] (fun x => x) := by
  unfold swap02 parity half
  decide

/-- Another bijective relabelling of the same seat destroys the decision. -/
theorem relabel_can_break :
    (∀ x, x ∈ [0, 1, 2, 3] → swap12 (swap12 x) = x) ∧
    Knows [0, 1, 2, 3] [parity, half] (fun x => x) ∧
    ¬ Knows [0, 1, 2, 3] [fun x => parity (swap12 x), half] (fun x => x) := by
  unfold swap12 parity half
  decide

/-- Total number of ordered pairs of `D` that the seat `m` separates. -/
def pairSepTotal (D : List Nat) (m : Pres) : Nat :=
  (D.map (fun x => (D.map (fun y => sepCount m x y)).sum)).sum

/-- Bijective relabelling is not decided by counts: the two relabelled families have the same
number of seats, the relabelled seats separate the same number of ordered pairs of `[0..3]`
(and the other seat is shared), yet one family knows the identity and the other does not. -/
theorem relabel_not_decided_by_counts :
    [fun x => parity (swap02 x), half].length = [fun x => parity (swap12 x), half].length ∧
    pairSepTotal [0, 1, 2, 3] (fun x => parity (swap02 x)) =
      pairSepTotal [0, 1, 2, 3] (fun x => parity (swap12 x)) ∧
    0 < pairSepTotal [0, 1, 2, 3] (fun x => parity (swap02 x)) ∧
    Knows [0, 1, 2, 3] [fun x => parity (swap02 x), half] (fun x => x) ∧
    ¬ Knows [0, 1, 2, 3] [fun x => parity (swap12 x), half] (fun x => x) := by
  refine ⟨rfl, ?_, ?_, relabel_can_be_harmless.2.2.1, relabel_can_break.2.2⟩
  · unfold pairSepTotal sepCount swap02 swap12 parity; decide
  · unfold pairSepTotal sepCount swap02 parity; decide

end WitnessedDifference.ObserverRedundancy
