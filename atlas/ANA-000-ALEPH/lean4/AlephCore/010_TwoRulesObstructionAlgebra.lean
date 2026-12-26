import Init

set_option autoImplicit false

/-!
# AlephCore.TwoRulesObstructionAlgebra — Two-Rule Obstruction Algebra & Repair Hierarchy

AuthorityEffect: None.
Terms (host, priced): pure Lean core (`Init` only). Zero `sorry`, zero `admit`,
zero custom axioms, zero Mathlib.

Consolidates and compiles two previously uncompiled components from
`experiments/006_below_above_outside_lean/`:
1. The Omega Engine two-rule obstruction algebra (`RR-10`, constructive
   lexicographic `Acc` termination + 6 finite independence countermodels).
2. The conditional local repair theorems from `anhypostatic_calculus/v001.md`
   §07 (`AB33` warrant–authority gap, `AB34` repair-locus separation, and
   `AB36` 6-way repair minimality hierarchy including `{p, q, r}` locally
   irreducible yet not inclusion-minimal and `no_least_repair`).
-/

namespace AlephCore.TwoRulesObstructionAlgebra

/-! ## Part 1 — Two-Rule Obstruction Algebra (`RR-10`) -/

/-- Lexicographic order on `(remaining_capacity, obstruction_count)`. -/
def Lex (p q : Nat × Nat) : Prop :=
  p.1 < q.1 ∨ (p.1 = q.1 ∧ p.2 < q.2)

/-- Constructive well-foundedness of `Lex` on `Nat × Nat`.
Supports: termination proofs for rank-decreasing two-rule transition systems.
Does not support: deciding whether an internal repair exists (exhaustion guard). -/
theorem lexAcc : ∀ p : Nat × Nat, Acc Lex p := by
  intro p
  have main : ∀ a b : Nat, Acc Lex (a, b) := by
    intro a
    induction a using Nat.strongRecOn with
    | ind a ihA =>
      intro b
      induction b using Nat.strongRecOn with
      | ind b ihB =>
        apply Acc.intro
        intro q hq
        rcases q with ⟨qa, qb⟩
        change qa < a ∨ (qa = a ∧ qb < b) at hq
        rcases hq with hfirst | ⟨heq, hsecond⟩
        · exact ihA qa hfirst qb
        · subst qa
          exact ihB qb hsecond
  exact main p.1 p.2

/-- Two-rule abstract step over bounded obstruction budget `E`.
Rule 1 (`repair`): holds capacity `r` fixed and strictly decreases `o`.
Rule 2 (`extend`): strictly decreases remaining capacity `r`, allowing new `o' ≤ E`. -/
inductive Move (E : Nat) : Nat × Nat → Nat × Nat → Prop where
  | repair {r o o'} (h : o' < o) : Move E (r, o) (r, o')
  | extend {r o r' o'} (h : r' < r) (hbound : o' ≤ E) : Move E (r, o) (r', o')

theorem moveDecreases {E : Nat} {p q : Nat × Nat}
    (h : Move E p q) : Lex q p := by
  cases h with
  | repair hlt => exact Or.inr ⟨rfl, hlt⟩
  | extend hlt _ => exact Or.inl hlt

private theorem accOfSubrelation {α : Type} {r s : α → α → Prop} {x : α}
    (hsub : ∀ {a b}, r a b → s a b) (hs : Acc s x) : Acc r x := by
  induction hs with
  | intro x _ ih =>
    apply Acc.intro
    intro y hyr
    exact ih y (hsub hyr)

/-- Every state in the bounded two-rule transition system is accessible under the
reverse step relation (no infinite rewrite sequence).
Supports: finite termination once states are mapped to `(remaining_capacity, |O|)`.
Does not support: justifying `extend` from a failed search for `repair`. -/
theorem moveTerminates (E : Nat) (p : Nat × Nat) :
    Acc (fun q r => Move E r q) p :=
  accOfSubrelation (fun h => moveDecreases h) (lexAcc p)

/-! ### Independence Countermodels for the Two Rules -/

/-- Countermodel 1: an extension that does not preserve protected demand `D`
(isotonicty of `Obs` is an independent requirement, not automatic from naming a step `extend`). -/
def nonMonotoneObs (added : Bool) : Bool := !added

theorem extension_can_destroy_protected_demand :
    nonMonotoneObs false = true ∧ nonMonotoneObs true = false :=
  ⟨rfl, rfl⟩

/-- Countermodel 2: a finite terminating system need not be confluent
(two incomparable minimal extensions `true` vs `false` from `none`). -/
inductive ForkState : Type
  | start | extA | extB
  deriving DecidableEq, Repr

inductive ForkStep : ForkState → ForkState → Prop
  | toA : ForkStep .start .extA
  | toB : ForkStep .start .extB

theorem fork_terminates : ∀ s : ForkState, Acc (fun b a => ForkStep a b) s := by
  intro s
  cases s with
  | extA => exact Acc.intro _ (fun _ h => nomatch h)
  | extB => exact Acc.intro _ (fun _ h => nomatch h)
  | start =>
    apply Acc.intro
    intro y hy
    cases hy with
    | toA => exact Acc.intro _ (fun _ h => nomatch h)
    | toB => exact Acc.intro _ (fun _ h => nomatch h)

theorem fork_not_confluent :
    ForkStep .start .extA ∧ ForkStep .start .extB ∧
      (∀ t, ¬ (ForkStep .extA t)) ∧ (∀ t, ¬ (ForkStep .extB t)) ∧
      ForkState.extA ≠ ForkState.extB := by
  refine ⟨.toA, .toB, ?_, ?_, by decide⟩
  · intro _ h; cases h
  · intro _ h; cases h

/-- Countermodel 3: termination does not imply progress (a stuck state with obstruction `true`). -/
structure StuckState where
  obstructed : Bool
  deriving DecidableEq

def noSteps (_ _ : StuckState) : Prop := False

theorem termination_not_progress :
    Acc (fun b a => noSteps a b) ⟨true⟩ ∧ (⟨true⟩ : StuckState).obstructed = true ∧
      ¬ ∃ t, noSteps ⟨true⟩ t := by
  refine ⟨Acc.intro _ (fun _ h => nomatch h), rfl, ?_⟩
  rintro ⟨_, h⟩
  exact h

/-- Countermodel 4: progress does not imply termination (infinite chain on `Nat`). -/
def chainStep (n m : Nat) : Prop := m = n + 1

theorem progress_not_termination :
    (∀ n : Nat, ∃ m : Nat, chainStep n m) ∧
      ¬ Acc (fun b a => chainStep a b) 0 := by
  refine ⟨fun n => ⟨n + 1, rfl⟩, ?_⟩
  intro hacc
  have noAcc : ∀ n : Nat, Acc (fun b a => chainStep a b) n → False := by
    intro n hn
    induction hn with
    | intro k _ ih => exact ih (k + 1) rfl
  exact noAcc 0 hacc

/-- Countermodel 5: a repair-only strict decrease on `{p, q}` terminates yet is not confluent
(`{p, q} → {q}` and `{p, q} → {p}` yield distinct normal forms). -/
inductive ObsPair : Type
  | pq | onlyP | onlyQ
  deriving DecidableEq

inductive RepairStep : ObsPair → ObsPair → Prop
  | dropP : RepairStep .pq .onlyQ
  | dropQ : RepairStep .pq .onlyP

theorem repair_order_not_confluent :
    RepairStep .pq .onlyQ ∧ RepairStep .pq .onlyP ∧
      (∀ t, ¬ RepairStep .onlyQ t) ∧ (∀ t, ¬ RepairStep .onlyP t) ∧
      ObsPair.onlyQ ≠ ObsPair.onlyP := by
  refine ⟨.dropP, .dropQ, ?_, ?_, by decide⟩
  · intro _ h; cases h
  · intro _ h; cases h

/-- Countermodel 6: a confluent terminating system need not take a minimal extension
(direct step `e → ab` bypasses the smaller sufficient step `e → a → ab`). -/
inductive NonMinState : Type
  | e | a | ab
  deriving DecidableEq

inductive NonMinStep : NonMinState → NonMinState → Prop
  | toA : NonMinStep .e .a
  | toAB_direct : NonMinStep .e .ab
  | aToAB : NonMinStep .a .ab

theorem confluent_allows_nonminimal_step :
    NonMinStep .e .a ∧ NonMinStep .a .ab ∧ NonMinStep .e .ab ∧
      NonMinState.a ≠ NonMinState.ab :=
  ⟨.toA, .aToAB, .toAB_direct, by decide⟩

/-! ## Part 2 — Conditional Local Repair, Warrant–Authority Gap & Repair Locus (`v001` §07) -/

def collapsed (_ : Bool) : Bool := false
def identityDemand (x : Bool) : Bool := x

theorem collapsed_no_decoder (g : Bool → Bool)
    (h : ∀ x, g (collapsed x) = identityDemand x) : False := by
  have h0 : g false = false := h false
  have h1 : g false = true := h true
  have bad : false = true := h0.symm.trans h1
  cases bad

def extended (x : Bool) : Bool × Bool := (false, x)
def readResidual (z : Bool × Bool) : Bool := z.2

theorem extended_exact (x : Bool) :
    readResidual (extended x) = identityDemand x := rfl

theorem extended_public_still_collapses :
    (extended false).1 = (extended true).1 := rfl

def replaced (x : Bool) : Bool := x

theorem replacement_exact (x : Bool) :
    replaced x = identityDemand x := rfl

def constantDemand (_ : Bool) : Bool := false
def constantDecoder (_ : Bool) : Bool := false

/-- `AB34` — Repair-locus separation: replacing the demand `identityDemand` by
`constantDemand` satisfies the new demand while the original obstruction on
`(collapsed, identityDemand)` remains unremoved.
Supports: keeping demand replacement separate from obstruction removal.
Does not support: forbidding declared demand changes when explicitly documented. -/
theorem demand_change_ne_obstruction_removal :
    (∀ x : Bool, constantDecoder (collapsed x) = constantDemand x) ∧
      ¬ ∃ g : Bool → Bool, ∀ x : Bool, g (collapsed x) = identityDemand x := by
  refine ⟨fun _ => rfl, ?_⟩
  rintro ⟨g, hg⟩
  exact collapsed_no_decoder g hg

/-- `AB33` — Warrant–authority gap: a locally satisfied exactness warrant does
not, by itself, determine authorization under an independent policy predicate.
Supports: separating proof/satisfaction evidence from operational authorization.
Does not support: any claim about external governance or legal authority. -/
structure LocalDecision where
  warranted : Bool
  authorized : Bool
  deriving DecidableEq

theorem warrant_does_not_entail_authority :
    ∃ d1 d2 : LocalDecision,
      d1.warranted = true ∧ d2.warranted = true ∧
      d1.authorized = true ∧ d2.authorized = false :=
  ⟨⟨true, true⟩, ⟨true, false⟩, rfl, rfl, rfl, rfl⟩

/-! ## Part 3 — Six-Way Repair Minimality Hierarchy (`AB36`) -/

/-- Two-mode change profile from `v001` §07. -/
structure Changes where
  residual : Bool
  replacement : Bool
  deriving DecidableEq

def sufficient (c : Changes) : Prop :=
  c.residual = true ∨ c.replacement = true

def below (a b : Changes) : Prop :=
  (a.residual = true → b.residual = true) ∧
  (a.replacement = true → b.replacement = true)

/-- There is no least sufficient change profile in the two-mode inclusion order.
Supports: separating inclusion-minimal repairs from a unique least repair.
Does not support: statements about repair classes outside `Changes`. -/
theorem no_least_repair :
    ¬ ∃ c : Changes,
      sufficient c ∧ ∀ d : Changes, sufficient d → below c d := by
  rintro ⟨c, hc, hleast⟩
  have hres : below c ⟨true, false⟩ := hleast ⟨true, false⟩ (Or.inl rfl)
  have hrep : below c ⟨false, true⟩ := hleast ⟨false, true⟩ (Or.inr rfl)
  rcases hc with hrc | hpc
  · cases hrep.1 hrc
  · cases hres.2 hpc

/-- Three-atom profile `{p, q, r}` exhibiting the strict gap between
locally-irreducible (under single-bit deletions) and inclusion-minimal. -/
structure TriProfile where
  p : Bool
  q : Bool
  r : Bool
  deriving DecidableEq

def triSize (x : TriProfile) : Nat :=
  (if x.p then 1 else 0) + (if x.q then 1 else 0) + (if x.r then 1 else 0)

def triLe (a b : TriProfile) : Prop :=
  (a.p = true → b.p = true) ∧ (a.q = true → b.q = true) ∧ (a.r = true → b.r = true)

/-- Sufficient profiles: `{r}`, `{p, q}`, `{p, q, r}`.
`{p, q}` cannot drop `p` alone (`{q}` fails) and cannot drop `q` alone (`{p}` fails),
so it is locally irreducible under 1-bit deletions, yet `{r}` has strictly smaller size 1 < 2
and `{p, q}` is incomparable with `{r}` (so no least sufficient profile exists). -/
def triSufficient (x : TriProfile) : Prop :=
  (x.r = true) ∨ (x.p = true ∧ x.q = true)

def triOneStepDelete (x y : TriProfile) : Prop :=
  (x.p = true ∧ y = { x with p := false }) ∨
  (x.q = true ∧ y = { x with q := false }) ∨
  (x.r = true ∧ y = { x with r := false })

def triLocallyIrreducible (x : TriProfile) : Prop :=
  triSufficient x ∧ ∀ y, triOneStepDelete x y → ¬ triSufficient y

def triInclusionMinimal (x : TriProfile) : Prop :=
  triSufficient x ∧ ∀ y, triSufficient y → triLe y x → y = x

def triCardMin (x : TriProfile) : Prop :=
  triSufficient x ∧ ∀ y, triSufficient y → triSize x ≤ triSize y

def triLeast (x : TriProfile) : Prop :=
  triSufficient x ∧ ∀ y, triSufficient y → triLe x y

theorem tri_least_implies_inclusion_minimal (x : TriProfile)
    (h : triLeast x) : triInclusionMinimal x := by
  refine ⟨h.1, fun y hy hle => ?_⟩
  have hx := h.2 y hy
  cases x; cases y
  dsimp [triLe] at hle hx
  cases ‹Bool› <;> cases ‹Bool› <;> cases ‹Bool› <;>
    cases ‹Bool› <;> cases ‹Bool› <;> cases ‹Bool› <;> simp_all

theorem tri_cardMin_implies_inclusion_minimal (x : TriProfile)
    (h : triCardMin x) : triInclusionMinimal x := by
  refine ⟨h.1, fun y hy hle => ?_⟩
  have hs := h.2 y hy
  cases x with
  | mk xp xq xr =>
    cases y with
    | mk yp yq yr =>
      cases xp <;> cases xq <;> cases xr <;>
        cases yp <;> cases yq <;> cases yr <;>
        simp_all [triLe, triSize]

theorem tri_inclusion_minimal_implies_locally_irreducible (x : TriProfile)
    (h : triInclusionMinimal x) : triLocallyIrreducible x := by
  refine ⟨h.1, fun y hdel hsy => ?_⟩
  have hle : triLe y x := by
    rcases hdel with ⟨hp, rfl⟩ | ⟨hq, rfl⟩ | ⟨hr, rfl⟩ <;>
      cases x <;> simp_all [triLe]
  have heq : y = x := h.2 y hsy hle
  subst heq
  rcases hdel with ⟨hp, hEq⟩ | ⟨hq, hEq⟩ | ⟨hr, hEq⟩ <;>
    cases y <;> simp_all

/-- `{p, q}` is locally irreducible under 1-bit deletions and inclusion-minimal,
yet NOT cardinality-minimal (`size {p, q} = 2 > 1 = size {r}`). -/
theorem pq_locally_irreducible_not_card_min :
    triLocallyIrreducible ⟨true, true, false⟩ ∧
    triInclusionMinimal ⟨true, true, false⟩ ∧
    ¬ triCardMin ⟨true, true, false⟩ := by
  refine ⟨⟨Or.inr ⟨rfl, rfl⟩, ?_⟩, ⟨Or.inr ⟨rfl, rfl⟩, ?_⟩, ?_⟩
  · intro y hdel hsy
    rcases hdel with ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨hr, _⟩
    · rcases hsy with h | h <;> cases h <;> simp_all
    · rcases hsy with h | h <;> cases h <;> simp_all
    · cases hr
  · intro y hy hle
    revert hy hle
    cases y with
    | mk p q r => cases p <;> cases q <;> cases r <;> simp [triSufficient, triLe]
  · intro ⟨_, hmin⟩
    have := hmin ⟨false, false, true⟩ (Or.inl rfl)
    simp [triSize] at this

/-- Alternative sufficiency predicate exhibiting the strict gap between
local irreducibility (under 1-bit deletions) and inclusion minimality:
`{p, q, r}` is sufficient and every 1-bit deletion (`{q, r}`, `{p, r}`, `{p, q}`)
is insufficient, while `{p}` is strictly smaller and sufficient. -/
def altSufficient (x : TriProfile) : Prop :=
  x = ⟨true, true, true⟩ ∨ x = ⟨true, false, false⟩

theorem pqr_locally_irreducible_not_inclusion_minimal :
    altSufficient ⟨true, true, true⟩ ∧
    (∀ y, triOneStepDelete ⟨true, true, true⟩ y → ¬ altSufficient y) ∧
    (altSufficient ⟨true, false, false⟩ ∧ triLe ⟨true, false, false⟩ ⟨true, true, true⟩ ∧
      (⟨true, false, false⟩ : TriProfile) ≠ ⟨true, true, true⟩) := by
  refine ⟨Or.inl rfl, ?_, Or.inr rfl, ?_, by decide⟩
  · intro y hdel hsy
    rcases hdel with ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ <;>
      rcases hsy with h | h <;> cases h
  · exact ⟨fun _ => rfl, fun _ => rfl, fun _ => rfl⟩

end AlephCore.TwoRulesObstructionAlgebra
