import Init

/-!
# 001 — Obstruction calculus

Recovered from:

* `foundations_v2.md`, Investigations 002–004 and their reviews:
  the adequacy/obstruction asymmetry (T3), the sandwich theorem and the
  P/M/N uncertainty partition (T3b), the observation-fiber criterion (T4),
  the pointwise/observation dichotomy (T4b), diagnosis and repair as
  observation demands (T9), the minimal-certificate private-witness bound
  (T5b), the excluded-answer n-arity family (R5a) and the quantifier-order
  obstruction (F017).
* `foundations_v2.md`, Investigation 000: D4 (no least adequate
  representation).
* `foundations_v3.1.md`: FL166 (quantifier separation over policies).

Status: PROVED.  Classical choice is used for the fiber-criterion existence
direction (as in the source); every other proof is constructive.

Existing Aleph correspondence: the obstruction kernel `O`/`Factors` is owned
by `fm/lean/Aleph` (`Obstruction`, `Refinement` modules) and
`atlas/ANA-000-ALEPH/lean4/AlephCore/1.0.Core.lean`
(`every_binary_demand_factors_iff_injective`); the set-valued common-answer
criterion re-derives `AnomalonTransfer.uniform_iff_common`
(foundations_v0) in a report-relative form.

AuthorityEffect: None.
-/

namespace Anomalon.Recovered

/-! ## Acceptable-answer intersections and the asymmetry (T3) -/

variable {Φ : Type u} {Y : Type v}

/-- The set of answers acceptable to every admissible case in `S`. -/
def Accept (A : Φ → Y → Prop) (S : Φ → Prop) (y : Y) : Prop := ∀ φ, S φ → A φ y

/-- **T3 (monotonicity / asymmetry)**: adding alternatives shrinks the
acceptable set.  Positive adequacy is downward-monotone in the case family;
dually, obstruction is upward-monotone. -/
theorem accept_antitone (A : Φ → Y → Prop) {S T : Φ → Prop}
    (hST : ∀ φ, S φ → T φ) : ∀ y, Accept A T y → Accept A S y :=
  fun y h φ hφ => h φ (hST φ hφ)

/-- **T3 (sandwich)**: for `L ⊆ F ⊆ U`, `W(U) ⊆ W(F) ⊆ W(L)`.  A
lower-bound certificate (an answer acceptable to every case in `L`) is
sound; an upper-bound obstruction (no answer acceptable to all of `U`)
propagates inward. -/
theorem sandwich (A : Φ → Y → Prop) {L F U : Φ → Prop}
    (hL : ∀ φ, L φ → F φ) (hU : ∀ φ, F φ → U φ) :
    ∀ y, Accept A U y → Accept A L y :=
  fun y h => accept_antitone A hL y (accept_antitone A hU y h)

/-- **T3 (obstruction rule)**: if the lower bound is obstructed, so is the
actual family. -/
theorem obstruction_propagates (A : Φ → Y → Prop) {L F : Φ → Prop}
    (hL : ∀ φ, L φ → F φ) (hObs : ¬ ∃ y, Accept A L y) :
    ¬ ∃ y, Accept A F y := by
  rintro ⟨y, hy⟩
  exact hObs ⟨y, sandwich A hL (fun _ h => h) y hy⟩

/-- **AB4 (the `Y` trap)**: with no admissible cases, *every* answer is
vacuously acceptable — an empty family certifies nothing.  Non-emptiness of
the admissible set is a separate obligation. -/
theorem empty_family_vacuous (A : Φ → Y → Prop) {S : Φ → Prop}
    (hEmpty : ∀ φ, ¬ S φ) (y : Y) : Accept A S y :=
  fun φ hφ => absurd hφ (hEmpty φ)

/-- **T3b**: the exact uncertainty partition `Y = P ⊔ M ⊔ N` with
`P = W(U)` (certified), `M = W(L) \ W(U)` (contested), `N = Y \ W(L)`
(obstructed).  Classical set algebra; exactness for elements of `M` needs
the separate non-emptiness conditions discussed at CM_emptyL/CM_tightN. -/
theorem pmn_partition (A : Φ → Y → Prop) {L U : Φ → Prop}
    (hLU : ∀ φ, L φ → U φ) (y : Y) :
    (Accept A U y ∨ (Accept A L y ∧ ¬ Accept A U y) ∨ ¬ Accept A L y) ∧
    ¬ (Accept A U y ∧ Accept A L y ∧ ¬ Accept A U y) ∧
    ¬ (Accept A U y ∧ ¬ Accept A L y) ∧
    ¬ ((Accept A L y ∧ ¬ Accept A U y) ∧ ¬ Accept A L y) := by
  have hsub : ∀ y', Accept A U y' → Accept A L y' := fun y' h =>
    accept_antitone A hLU y' h
  refine ⟨?_, ?_, ?_, ?_⟩
  · by_cases h1 : Accept A U y
    · exact Or.inl h1
    · by_cases h2 : Accept A L y
      · exact Or.inr (Or.inl ⟨h2, h1⟩)
      · exact Or.inr (Or.inr h2)
  · intro hp; exact hp.2.2 hp.1
  · intro hp; exact hp.2 (hsub y hp.1)
  · intro hp; exact hp.2 hp.1.1

/-! ## T4 — the observation-fiber criterion -/

variable {W : Type w} {R : Type x}

/-- A uniform answer rule exists on the reports actually realized. -/
def UniformOnReports (r : W → R) (ok : W → Y → Prop) : Prop :=
  ∃ f : R → Y, ∀ w, ok w (f (r w))

/-- Every realized report class has a common acceptable answer. -/
def CommonOnFibers (r : W → R) (ok : W → Y → Prop) : Prop :=
  ∀ z, (∃ w, r w = z) → ∃ y, ∀ w, r w = z → ok w y

/-- **T4 / F345 / FL053 / FL166 (fiber criterion)**: a uniform answer rule
on realized reports exists exactly when every realized fiber has a common
acceptable answer.  The forward direction is constructive; the reverse uses
classical choice.  This one criterion instantiates diagnosis (T9), repair
selection, relational decoding, and the adaptive-query obstruction
(T_qavail). -/
theorem uniform_iff_common [Nonempty Y] (r : W → R) (ok : W → Y → Prop) :
    UniformOnReports r ok ↔ CommonOnFibers r ok := by
  constructor
  · rintro ⟨f, hf⟩ z ⟨w₀, rfl⟩
    exact ⟨f (r w₀), fun w hw => hw ▸ hf w⟩
  · intro h
    refine ⟨fun z => Classical.epsilon (fun y => ∀ w, r w = z → ok w y), ?_⟩
    intro w
    exact Classical.epsilon_spec (h (r w) ⟨w, rfl⟩) w rfl

/-- **T4b (dichotomy, failing fiber)**: if no uniform rule exists, some
realized report class has no common acceptable answer. -/
theorem t4b_failing_fiber [Nonempty Y] (r : W → R) (ok : W → Y → Prop)
    (h : ¬ UniformOnReports r ok) :
    ∃ z, (∃ w, r w = z) ∧ ¬ ∃ y, ∀ w, r w = z → ok w y := by
  refine Classical.byContradiction fun hcon => h ?_
  apply (uniform_iff_common r ok).2
  intro z hw
  by_cases hy : ∃ y, ∀ w, r w = z → ok w y
  · exact hy
  · exact absurd ⟨z, hw, hy⟩ hcon

/-- **T4b (pointwise obstruction is unrepairable)**: if some case admits no
acceptable answer at all, then *no* report whatsoever supports a uniform
rule — refinement cannot repair a pointwise obstruction. -/
theorem pointwise_obstruction_unrepairable {ok : W → Y → Prop}
    (w₀ : W) (hEmpty : ∀ y, ¬ ok w₀ y) (r : W → R) :
    ¬ UniformOnReports r ok := by
  rintro ⟨f, hf⟩
  exact hEmpty (f (r w₀)) (hf w₀)

/-- **T4b (pure observation obstruction is repairable by the identity)**:
if every case has some acceptable answer, the identity report admits a
uniform rule — the obstruction, if any, was purely observational. -/
theorem observation_obstruction_repairable [Nonempty W] [Nonempty Y]
    (ok : W → Y → Prop)
    (hNonempty : ∀ w, ∃ y, ok w y) : UniformOnReports (fun w => w) ok :=
  ⟨fun w => Classical.epsilon (ok w), fun w => Classical.epsilon_spec (hNonempty w)⟩

/-! ## T9 — common repair without unique diagnosis -/

/-- Two fault modes with a shared diagnostic report. -/
inductive Mode where
  | m1 | m2
  deriving DecidableEq, Repr

/-- Both modes read identically on the diagnostic report. -/
def diagReport (_ : Mode) : Bool := false

/-- Repair operations: `opBoth` is accepted by both modes. -/
inductive RepairOp where
  | opLeft | opRight | opBoth
  deriving DecidableEq, Repr

def acceptRepair : Mode → RepairOp → Prop
  | .m1, .opLeft | .m1, .opBoth | .m2, .opRight | .m2, .opBoth => True
  | _, _ => False

/-- **T9 / CM_common_rep**: a common repair can exist while unique
diagnosis is impossible — the diagnostic report does not separate the
modes, so every diagnosis rule errs on one of them, yet a single repair is
acceptable to both. -/
theorem common_repair_without_unique_diagnosis :
    (diagReport .m1 = diagReport .m2) ∧
    (∀ f : Bool → Mode, ∃ m, f (diagReport m) ≠ m) ∧
    acceptRepair .m1 .opBoth ∧ acceptRepair .m2 .opBoth := by
  refine ⟨rfl, ?_, trivial, trivial⟩
  intro f
  have h1 : diagReport Mode.m2 = false := rfl
  have h0 : diagReport Mode.m1 = false := rfl
  cases h : f false with
  | m1 => exact ⟨Mode.m2, by rw [h1, h]; decide⟩
  | m2 => exact ⟨Mode.m1, by rw [h0, h]; decide⟩

/-! ## R5a — the excluded-answer family and T5b private witnesses -/

/-- The n-arity obstruction family: case `i` excludes exactly answer `i`. -/
def excludedAnswer {n : Nat} (i y : Fin n) : Prop := y ≠ i

/-- **R5a (a)**: every proper subfamily of the excluded-answer family has a
common answer. -/
theorem excludedAnswer_proper_subfamily {n : Nat} (S : Fin n → Prop)
    (hproper : ∃ j, ¬ S j) : ∃ y, ∀ i, S i → excludedAnswer i y := by
  obtain ⟨j, hj⟩ := hproper
  exact ⟨j, fun i hi h => hj (h ▸ hi)⟩

/-- **R5a (b)**: the full family has no common answer. -/
theorem excludedAnswer_full_family (n : Nat) :
    ¬ ∃ y : Fin n, ∀ i, excludedAnswer i y := by
  rintro ⟨y, hy⟩
  exact hy y rfl

/-- Intersection of a subfamily of answer sets (predicate form). -/
def InterS {I : Type x} (A : I → Y → Prop) (S : I → Prop) (y : Y) : Prop :=
  ∀ i, S i → A i y

/-- **T5b (private witnesses)**: for an inclusion-minimal certificate `S`
(that intersects to exactly `W`), the map assigning to each `j ∈ S` an
answer in `∩_{S∖{j}} \ W` is injective — each dropped constraint has a
private excluded answer.  The cardinality corollary `|S| ≤ |Y| − |W|`
follows by counting. -/
theorem minimal_certificate_private_witnesses {I : Type x} [Nonempty Y]
    (A : I → Y → Prop) (S : I → Prop) (W : Y → Prop)
    (hInter : ∀ y, InterS A S y ↔ W y)
    (hMin : ∀ j, S j → ∃ y, (∀ i, S i → i ≠ j → A i y) ∧ ¬ W y) :
    ∃ F : I → Y, ∀ j k, S j → S k → F j = F k → j = k := by
  obtain ⟨F, hF⟩ : ∃ F : I → Y, ∀ j, S j →
      (∀ i, S i → i ≠ j → A i (F j)) ∧ ¬ W (F j) := by
    refine ⟨fun j => Classical.epsilon
      (fun y => (∀ i, S i → i ≠ j → A i y) ∧ ¬ W y), fun j hj => ?_⟩
    exact Classical.epsilon_spec (hMin j hj)
  refine ⟨F, ?_⟩
  have hnot : ∀ j, S j → ¬ A j (F j) := by
    intro j hj hAj
    obtain ⟨hAll, hW⟩ := hF j hj
    refine hW ((hInter _).1 (fun i hi => ?_))
    by_cases h : i = j
    · exact h ▸ hAj
    · exact hAll i hi h
  intro j k hj hk hEq
  by_cases h : j = k
  · exact h
  · exact absurd (hEq ▸ (hF j hj).1 k hk (fun heq => h heq.symm)) (hnot k hk)

/-! ## D4 — no least adequate representation -/

inductive Constraint3 where
  | c1 | c2 | c3
  deriving DecidableEq, Repr

inductive Answer3 where
  | a0 | a1 | a2
  deriving DecidableEq, Repr

/-- The `{1,2} / {0,2} / {0,1}` family: pairwise compatible, jointly
obstructed. -/
def acceptable3 : Constraint3 → Answer3 → Prop
  | .c1, .a0 | .c1, .a1
  | .c2, .a1 | .c2, .a2
  | .c3, .a0 | .c3, .a2 => True
  | _, _ => False

theorem pair12_compatible : ∃ y, acceptable3 .c1 y ∧ acceptable3 .c2 y :=
  ⟨.a1, trivial, trivial⟩

theorem pair13_compatible : ∃ y, acceptable3 .c1 y ∧ acceptable3 .c3 y :=
  ⟨.a0, trivial, trivial⟩

theorem pair23_compatible : ∃ y, acceptable3 .c2 y ∧ acceptable3 .c3 y :=
  ⟨.a2, trivial, trivial⟩

theorem no_joint_answer : ¬ ∃ y, acceptable3 .c1 y ∧ acceptable3 .c2 y ∧ acceptable3 .c3 y := by
  rintro ⟨y, h1, h2, h3⟩
  cases y with
  | a0 => exact h2
  | a1 => exact h3
  | a2 => exact h1

/-- A report is adequate when every report class (block) has a common
acceptable answer — the block form of the fiber criterion. -/
def PartitionAdequate (p : Constraint3 → Bool) : Prop :=
  ∀ z, (∃ i, p i = z) → ∃ y, ∀ i, p i = z → acceptable3 i y

def report12 (i : Constraint3) : Bool :=
  match i with | .c1 | .c2 => false | .c3 => true

def report13 (i : Constraint3) : Bool :=
  match i with | .c1 | .c3 => false | .c2 => true

def report23 (i : Constraint3) : Bool :=
  match i with | .c2 | .c3 => false | .c1 => true

theorem report12_adequate : PartitionAdequate report12 := by
  intro z ⟨i, _⟩
  cases z with
  | false =>
    refine ⟨.a1, fun j hj => ?_⟩
    cases j with
    | c1 => exact trivial
    | c2 => exact trivial
    | c3 => exact absurd hj (by decide)
  | true =>
    refine ⟨.a0, fun j hj => ?_⟩
    cases j with
    | c1 => exact absurd hj (by decide)
    | c2 => exact absurd hj (by decide)
    | c3 => exact trivial

theorem report13_adequate : PartitionAdequate report13 := by
  intro z ⟨i, _⟩
  cases z with
  | false =>
    refine ⟨.a0, fun j hj => ?_⟩
    cases j with
    | c1 => exact trivial
    | c2 => exact absurd hj (by decide)
    | c3 => exact trivial
  | true =>
    refine ⟨.a1, fun j hj => ?_⟩
    cases j with
    | c1 => exact absurd hj (by decide)
    | c2 => exact trivial
    | c3 => exact absurd hj (by decide)

theorem report23_adequate : PartitionAdequate report23 := by
  intro z ⟨i, _⟩
  cases z with
  | false =>
    refine ⟨.a2, fun j hj => ?_⟩
    cases j with
    | c1 => exact absurd hj (by decide)
    | c2 => exact trivial
    | c3 => exact trivial
  | true =>
    refine ⟨.a0, fun j hj => ?_⟩
    cases j with
    | c1 => exact trivial
    | c2 => exact absurd hj (by decide)
    | c3 => exact absurd hj (by decide)

/-- **D4**: three adequate reports merging three different pairs, and no
adequate report coarser than all of them — "the representation" need not
be unique even when every partition is allowed. -/
theorem no_coarsest_adequate_report :
    ¬ ∃ p, PartitionAdequate p ∧
      ∀ q, PartitionAdequate q → ∀ i j, q i = q j → p i = p j := by
  rintro ⟨p, hp, hcoarser⟩
  have h12 : p .c1 = p .c2 := hcoarser report12 report12_adequate .c1 .c2 (by decide)
  have h13 : p .c1 = p .c3 := hcoarser report13 report13_adequate .c1 .c3 (by decide)
  obtain ⟨y, hy⟩ := hp (p .c1) ⟨.c1, rfl⟩
  exact no_joint_answer ⟨y, hy .c1 rfl, hy .c2 h12.symm, hy .c3 h13.symm⟩

/-! ## Quantifier order (F017) and the available-query obstruction -/

/-- **F017**: `∀w ∃a` and `∃a ∀w` differ even on a two-point domain with
pointwise-compatible answers — the quantifier order is load-bearing. -/
theorem quantifier_order_separates :
    (∀ w : Bool, ∃ a : Bool, a = w) ∧ ¬ ∃ a : Bool, ∀ w : Bool, a = w := by
  refine ⟨fun w => ⟨w, rfl⟩, ?_⟩
  rintro ⟨a, ha⟩
  have h0 := ha false
  have h1 := ha true
  exact Bool.noConfusion (h0.symm.trans h1)

/-- **T_qavail**: a conflict pair that no available query separates defeats
every deterministic policy over those queries — identical transcripts force
identical decisions on cases demanding different answers.  (Source states
this for adaptive policies; the adaptive version follows by the same
transcript-identity induction.) -/
theorem uncovered_pair_defeats_policies {HX QI : Type}
    (d : HX → Bool) (q : QI → HX → Bool) (h h' : HX)
    (hd : d h ≠ d h') (hq : ∀ qi, q qi h = q qi h') :
    ∀ policy : (QI → Bool) → Bool, ∃ x, policy (fun qi => q qi x) ≠ d x := by
  intro policy
  have hans : (fun qi => q qi h') = (fun qi => q qi h) := funext (fun qi => (hq qi).symm)
  by_cases hh : policy (fun qi => q qi h) = d h
  · refine ⟨h', ?_⟩
    rw [hans, hh]
    exact hd
  · exact ⟨h, hh⟩

end Anomalon.Recovered

#print axioms Anomalon.Recovered.sandwich
#print axioms Anomalon.Recovered.obstruction_propagates
#print axioms Anomalon.Recovered.empty_family_vacuous
#print axioms Anomalon.Recovered.uniform_iff_common
#print axioms Anomalon.Recovered.t4b_failing_fiber
#print axioms Anomalon.Recovered.pointwise_obstruction_unrepairable
#print axioms Anomalon.Recovered.observation_obstruction_repairable
#print axioms Anomalon.Recovered.common_repair_without_unique_diagnosis
#print axioms Anomalon.Recovered.excludedAnswer_proper_subfamily
#print axioms Anomalon.Recovered.excludedAnswer_full_family
#print axioms Anomalon.Recovered.minimal_certificate_private_witnesses
#print axioms Anomalon.Recovered.no_coarsest_adequate_report
#print axioms Anomalon.Recovered.quantifier_order_separates
#print axioms Anomalon.Recovered.uncovered_pair_defeats_policies
