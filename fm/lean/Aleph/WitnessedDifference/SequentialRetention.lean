/-!
# Sequential retention: a summary read together with a later report

Source: new statements, written for the Omega Engine synthesis of 2026-11-16 (project thread
"Prove the booked-phase certificate kernel"; research notes in the repository
`booked_phase_round0`, directory `omega_engine_synthesis/final`, document 01 section 3.3, Theorem
F4). The statement was proposed by a reviewer of that synthesis and checked there by an exhaustive
script; nothing is copied from a legacy repository. Lean 4.33 core only.

Neighbouring results on main, cited and not rebuilt:
* DER-209 `SideRecordMinimum` (`code_count_minimum`): the one-shot case. A summary that must
  answer the query alone needs as many codes as the query has values.
* DER-101 `WitnessedDifference.FamilyKnowledge` (`Knows`): determination of a query by a joint
  signature.
* DER-158 `WitnessedDifference.KernelJoin`: common invariants of two observers.
This module carries the case those do not: the record is summarised NOW, and the summary is read
LATER together with a second report that had not arrived when the summary was made.

Layer: formal distinction (the equivalences) and an operational specification (the lookup
decoder). No performed witnessing, and no statement about any institution, model or ledger
implementation.

Setting. `X : List α` is the supplied finite carrier of states. `O₁ : α → β` is the record held
now, `O₂ : α → γ` a report that arrives later, `q : α → δ` the query, and `τ : β → ζ` a summary
of the record.
* `JointlyDetermined X O₁ O₂ q`: listed states with equal record and equal later report have
  equal query values.
* `Adequate X O₁ O₂ q τ`: the same with the record replaced by its summary. This says the query
  is still determined once the summary and the later report are both in hand.
* `Conflict X O₁ O₂ q b b'`: two listed states with records `b` and `b'`, equal later reports and
  different query values. This is the edge relation of the conflict graph on record values.
* `Proper X O₁ O₂ q τ`: the summary gives different values to the two ends of every conflict.

Theorems.
* `adequate_iff_proper`: a summary is adequate exactly when it is a proper colouring of the
  conflict graph. No hypothesis on `O₁`, `O₂`, `q` is needed.
* `jointlyDetermined_iff_no_loop`: joint determination holds exactly when no record value
  conflicts with itself.
* `identity_adequate_iff`: keeping the whole record is adequate exactly when the query is jointly
  determined, and `adequate_jointlyDetermined`: an adequate summary exists only then.
* `adequate_of_factor`: if `τ = σ ∘ τ'` and `τ` is adequate, so is `τ'`. A finer summary of an
  adequate one stays adequate.
* `lookup_decodes` and `adequate_of_decoder`: adequacy holds exactly when some decoder returns the
  query value from the summary and the later report on every listed state. The decoder
  `lookup` is a search of the carrier.
* `one_shot`: when the later report is constant, adequacy is the statement that the query factors
  through the summary of the record (the setting of DER-209).

Fixtures (all by `decide`).
* Parity on two bits, record the first bit, later report the second: keeping the bit is adequate,
  a constant summary is not, and no summary into one value is.
* A later report that repeats the record: the constant summary is adequate.
* Pentagon, `x` in `Fin 5` with later report `x` or `x + 1`: a three-valued summary is adequate
  and no two-valued summary is. The query alone takes five values, so the one-shot count of
  DER-209 is not the count for a summary that will be read with a later report.

Minima (TASK, COMPARISON CLASS, COST MEASURE). Task: answer `q` on every listed state from the
summary of the record together with the later report. Comparison class: every summary
`τ : β → ζ` of the record, for the fixtures `ζ = Bool` (two values) or `ζ = Unit` (one value),
with an unrestricted decoder. Cost measure: the number of summary values; the decoder table is
not priced. `adequate_iff_proper` identifies the adequate summaries with the proper colourings of
the conflict graph, so the least count is that graph's chromatic number. That last sentence is the
definition of the chromatic number and is not a Lean statement here; only the fixture values
(2, 1 and 3) are carried.

Not carried. The count against every later report at once (pure and mixed fibres), any bound on
the cost of finding a least colouring, and any reading of a ledger or a review seat.

Admissions, by name.
* `S0_lean_core_host`: Lean 4.33 core as host logic.
* Chosen list carrier: the states are a supplied `List α`; duplicates change nothing.
* Supplied maps `O₁`, `O₂`, `q`, `τ`, and `DecidableEq` on the report, summary and query types
  where a statement decides or searches.
* The later report is a function of the same state as the record: a correspondence between the
  two is supplied, not derived.
-/

namespace WitnessedDifference.SequentialRetention

variable {α β γ δ ζ : Type}

/-- Listed states with equal record and equal later report have equal query values. -/
def JointlyDetermined (X : List α) (O₁ : α → β) (O₂ : α → γ) (q : α → δ) : Prop :=
  ∀ x, x ∈ X → ∀ y, y ∈ X → O₁ x = O₁ y → O₂ x = O₂ y → q x = q y

/-- The query is determined by the summary of the record together with the later report. -/
def Adequate (X : List α) (O₁ : α → β) (O₂ : α → γ) (q : α → δ) (τ : β → ζ) : Prop :=
  ∀ x, x ∈ X → ∀ y, y ∈ X → τ (O₁ x) = τ (O₁ y) → O₂ x = O₂ y → q x = q y

/-- Edge relation of the conflict graph on record values. -/
def Conflict (X : List α) (O₁ : α → β) (O₂ : α → γ) (q : α → δ) (b b' : β) : Prop :=
  ∃ x, x ∈ X ∧ ∃ y, y ∈ X ∧ O₁ x = b ∧ O₁ y = b' ∧ O₂ x = O₂ y ∧ q x ≠ q y

/-- The summary separates the two ends of every conflict. -/
def Proper (X : List α) (O₁ : α → β) (O₂ : α → γ) (q : α → δ) (τ : β → ζ) : Prop :=
  ∀ b b', Conflict X O₁ O₂ q b b' → τ b ≠ τ b'

/-- A summary is adequate exactly when it properly colours the conflict graph. -/
theorem adequate_iff_proper [DecidableEq δ] (X : List α) (O₁ : α → β) (O₂ : α → γ) (q : α → δ)
    (τ : β → ζ) : Adequate X O₁ O₂ q τ ↔ Proper X O₁ O₂ q τ := by
  constructor
  · intro h b b' hc ht
    cases hc with
    | intro x hx =>
      cases hx with
      | intro hxX hy =>
        cases hy with
        | intro y hy =>
          have hyX := hy.1
          have h1 := hy.2.1
          have h2 := hy.2.2.1
          have h3 := hy.2.2.2.1
          have h4 := hy.2.2.2.2
          apply h4
          apply h x hxX y hyX _ h3
          rw [h1, h2]
          exact ht
  · intro h x hx y hy ht h2
    cases (inferInstance : Decidable (q x = q y)) with
    | isTrue he => exact he
    | isFalse hne =>
      exact absurd ht (h (O₁ x) (O₁ y) ⟨x, hx, y, hy, rfl, rfl, h2, hne⟩)

/-- Joint determination holds exactly when no record value conflicts with itself. -/
theorem jointlyDetermined_iff_no_loop [DecidableEq δ] (X : List α) (O₁ : α → β) (O₂ : α → γ)
    (q : α → δ) : JointlyDetermined X O₁ O₂ q ↔ ∀ b, ¬ Conflict X O₁ O₂ q b b := by
  constructor
  · intro h b hc
    cases hc with
    | intro x hx =>
      cases hx.2 with
      | intro y hy =>
        apply hy.2.2.2.2
        apply h x hx.1 y hy.1 _ hy.2.2.2.1
        rw [hy.2.1, hy.2.2.1]
  · intro h x hx y hy h1 h2
    cases (inferInstance : Decidable (q x = q y)) with
    | isTrue he => exact he
    | isFalse hne => exact absurd ⟨x, hx, y, hy, rfl, h1.symm, h2, hne⟩ (h (O₁ x))

/-- Keeping the whole record is adequate exactly when the query is jointly determined. -/
theorem identity_adequate_iff (X : List α) (O₁ : α → β) (O₂ : α → γ) (q : α → δ) :
    Adequate X O₁ O₂ q (fun b => b) ↔ JointlyDetermined X O₁ O₂ q :=
  Iff.rfl

/-- An adequate summary exists only for a jointly determined query. -/
theorem adequate_jointlyDetermined (X : List α) (O₁ : α → β) (O₂ : α → γ) (q : α → δ)
    (τ : β → ζ) (h : Adequate X O₁ O₂ q τ) : JointlyDetermined X O₁ O₂ q := by
  intro x hx y hy h1 h2
  apply h x hx y hy _ h2
  rw [h1]

/-- A finer summary of an adequate summary is adequate. -/
theorem adequate_of_factor {η : Type} (X : List α) (O₁ : α → β) (O₂ : α → γ) (q : α → δ)
    (τ' : β → η) (σ : η → ζ) (h : Adequate X O₁ O₂ q (fun b => σ (τ' b))) :
    Adequate X O₁ O₂ q τ' := by
  intro x hx y hy ht h2
  apply h x hx y hy _ h2
  show σ (τ' (O₁ x)) = σ (τ' (O₁ y))
  rw [ht]

/-- The lookup decoder: the query value of the first listed state with this summary and this
later report. -/
def lookup [DecidableEq ζ] [DecidableEq γ] (X : List α) (O₁ : α → β) (O₂ : α → γ) (q : α → δ)
    (τ : β → ζ) (z : ζ) (g : γ) : Option δ :=
  match X.find? (fun x => decide (τ (O₁ x) = z ∧ O₂ x = g)) with
  | some x => some (q x)
  | none => none

/-- For an adequate summary the lookup decoder returns the query value on every listed state. -/
theorem lookup_decodes [DecidableEq ζ] [DecidableEq γ] (X : List α) (O₁ : α → β) (O₂ : α → γ)
    (q : α → δ) (τ : β → ζ) (h : Adequate X O₁ O₂ q τ) :
    ∀ x, x ∈ X → lookup X O₁ O₂ q τ (τ (O₁ x)) (O₂ x) = some (q x) := by
  intro x hx
  unfold lookup
  cases hf : X.find? (fun y => decide (τ (O₁ y) = τ (O₁ x) ∧ O₂ y = O₂ x)) with
  | none =>
    have hall := List.find?_eq_none.mp hf x hx
    have : decide (τ (O₁ x) = τ (O₁ x) ∧ O₂ x = O₂ x) = true := decide_eq_true ⟨rfl, rfl⟩
    exact absurd this hall
  | some y =>
    have hp := List.find?_some hf
    have hyX := List.mem_of_find?_eq_some hf
    have hpp := of_decide_eq_true hp
    show some (q y) = some (q x)
    rw [h y hyX x hx hpp.1 hpp.2]

/-- If some decoder returns the query value from the summary and the later report on every
listed state, the summary is adequate. -/
theorem adequate_of_decoder (X : List α) (O₁ : α → β) (O₂ : α → γ) (q : α → δ) (τ : β → ζ)
    (dec : ζ → γ → Option δ) (h : ∀ x, x ∈ X → dec (τ (O₁ x)) (O₂ x) = some (q x)) :
    Adequate X O₁ O₂ q τ := by
  intro x hx y hy ht h2
  have hx' := h x hx
  have hy' := h y hy
  rw [ht, h2, hy'] at hx'
  exact (Option.some.inj hx').symm

/-- Adequacy is the existence of a decoder. -/
theorem adequate_iff_decoder [DecidableEq ζ] [DecidableEq γ] (X : List α) (O₁ : α → β)
    (O₂ : α → γ) (q : α → δ) (τ : β → ζ) :
    Adequate X O₁ O₂ q τ ↔
      ∃ dec : ζ → γ → Option δ, ∀ x, x ∈ X → dec (τ (O₁ x)) (O₂ x) = some (q x) :=
  ⟨fun h => ⟨lookup X O₁ O₂ q τ, lookup_decodes X O₁ O₂ q τ h⟩,
   fun ⟨dec, h⟩ => adequate_of_decoder X O₁ O₂ q τ dec h⟩

/-- With a constant later report, adequacy says the query factors through the summary of the
record on the listed states. -/
theorem one_shot (X : List α) (O₁ : α → β) (q : α → δ) (τ : β → ζ) (g : γ) :
    Adequate X O₁ (fun _ => g) q τ ↔
      ∀ x, x ∈ X → ∀ y, y ∈ X → τ (O₁ x) = τ (O₁ y) → q x = q y :=
  ⟨fun h x hx y hy ht => h x hx y hy ht rfl, fun h x hx y hy ht _ => h x hx y hy ht⟩

/-! ## Decidability, for the fixtures -/

instance [DecidableEq ζ] [DecidableEq γ] [DecidableEq δ] (X : List α) (O₁ : α → β) (O₂ : α → γ)
    (q : α → δ) (τ : β → ζ) : Decidable (Adequate X O₁ O₂ q τ) := by
  unfold Adequate
  exact inferInstance

/-! ## Fixture 1: parity of two bits -/

/-- All four pairs of bits. -/
def bits2 : List (Bool × Bool) := [(false, false), (false, true), (true, false), (true, true)]

/-- The query: parity of the two bits. -/
def parity (p : Bool × Bool) : Bool := xor p.1 p.2

/-- Keeping the first bit is adequate for parity once the second bit arrives. -/
theorem parity_keep_bit : Adequate bits2 Prod.fst Prod.snd parity (fun b => b) := by decide

/-- A summary that forgets the first bit is not adequate. -/
theorem parity_constant_fails : ¬ Adequate bits2 Prod.fst Prod.snd parity (fun _ => ()) := by
  decide

/-- Every adequate two-valued summary separates the two values of the first bit. -/
theorem parity_needs_two_values (τ : Bool → Bool)
    (h : Adequate bits2 Prod.fst Prod.snd parity τ) : τ false ≠ τ true := by
  intro ht
  have := h (false, false) (by decide) (true, false) (by decide) ht rfl
  exact absurd this (by decide)

/-- Parity is not determined by the first bit alone: the one-shot setting has no adequate
summary at all, while the sequential setting has one. -/
theorem parity_not_one_shot : ¬ Adequate bits2 Prod.fst (fun _ => ()) parity (fun b => b) := by
  decide

/-! ## Fixture 2: the later report repeats the record -/

/-- Three states, each reported twice. -/
def diag3 : List (Fin 3 × Fin 3) := [(0, 0), (1, 1), (2, 2)]

/-- The constant summary is adequate when the later report repeats the record. -/
theorem repeat_constant_adequate :
    Adequate diag3 Prod.fst Prod.snd Prod.fst (fun _ => ()) := by decide

/-! ## Fixture 3: the pentagon -/

/-- States `(x, y)` with `x` in `Fin 5` and `y` equal to `x` or `x + 1`. -/
def penta : List (Fin 5 × Fin 5) :=
  [(0, 0), (0, 1), (1, 1), (1, 2), (2, 2), (2, 3), (3, 3), (3, 4), (4, 4), (4, 0)]

/-- A three-valued summary of the record. -/
def pentaColour : Fin 5 → Fin 3
  | ⟨0, _⟩ => 0
  | ⟨1, _⟩ => 1
  | ⟨2, _⟩ => 0
  | ⟨3, _⟩ => 1
  | _ => 2

/-- The three-valued summary is adequate. -/
theorem penta_three_adequate : Adequate penta Prod.fst Prod.snd Prod.fst pentaColour := by decide

/-- A two-valued summary given by its five values. -/
def tau2 (a b c d e : Bool) : Fin 5 → Bool
  | ⟨0, _⟩ => a
  | ⟨1, _⟩ => b
  | ⟨2, _⟩ => c
  | ⟨3, _⟩ => d
  | _ => e

/-- No two-valued summary of the record is adequate on the pentagon. -/
theorem penta_two_fails :
    ∀ a b c d e : Bool, ¬ Adequate penta Prod.fst Prod.snd Prod.fst (tau2 a b c d e) := by decide

/-- Every two-valued summary is `tau2` of its five values. -/
theorem tau2_eta (τ : Fin 5 → Bool) : τ = tau2 (τ 0) (τ 1) (τ 2) (τ 3) (τ 4) := by
  funext x
  match x with
  | ⟨0, _⟩ => rfl
  | ⟨1, _⟩ => rfl
  | ⟨2, _⟩ => rfl
  | ⟨3, _⟩ => rfl
  | ⟨4, _⟩ => rfl

/-- No summary into two values is adequate on the pentagon, although three values suffice and
the query alone takes five. -/
theorem penta_needs_three (τ : Fin 5 → Bool) :
    ¬ Adequate penta Prod.fst Prod.snd Prod.fst τ := by
  rw [tau2_eta τ]
  exact penta_two_fails _ _ _ _ _

/-- The query takes five distinct values on the pentagon, so the one-shot count is five. -/
theorem penta_one_shot_needs_identity :
    ¬ Adequate penta Prod.fst (fun _ => ()) Prod.fst pentaColour := by decide

end WitnessedDifference.SequentialRetention
