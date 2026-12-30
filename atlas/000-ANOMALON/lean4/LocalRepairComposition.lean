import Mathlib

/-!
# 014 — Composition of locally valid repairs

A local-to-global calculus for sequential and repeated composition of
individually valid repairs `r_i : X → X` (and partial repairs `X → Option X`)
for obligations `P_i : X → Prop`:
1. Mutual preservation implies every complete repair ordering succeeds.
2. Pairwise commutation plus universal local validity implies every complete
   repair ordering succeeds.
3. Countermodels showing idempotence alone is insufficient (both in infeasible
   and feasible settings) and individual validity does not imply joint validity.
4. Helly-style countermodels separating pairwise-successful compositions from
   global composition (and separating feasibility from operational reachability).
5. Partial repair calculus distinguishing final-state validity, intermediate-state
   validity, preservation of enabledness, protected obligations, and resource
   constraints, with explicit separating countermodels and a joint sufficiency
   theorem.
6. The invalidation dependency relation, topological ordering theorem under
   acyclicity on finite index types, reachable-state preservation, partial-repair
   enabledness-cycle countermodel, and a 2-cycle countermodel showing acyclicity
   is sufficient but not necessary.
7. Repeated repair under a general well-founded progress measure (classical
   existence and no-infinite-descent) and a constructive bounded-step greedy
   algorithm under `μ : X → ℕ`, plus a countermodel where repeated repair succeeds
   although no single-pass duplicate-free ordering succeeds.
-/

namespace LocalRepairComposition

universe u v w

/-! ## Section 1: Core total-repair definitions and schedule algebra -/

/-- Each repair `r i` establishes its own obligation `P i` universally. -/
def LocallyValid {X : Type u} {ι : Type v} (P : ι → X → Prop) (r : ι → X → X) : Prop :=
  ∀ (i : ι) (x : X), P i (r i x)

/-- Global satisfaction of all obligations at state `x`. -/
def SatisfiesAll {X : Type u} {ι : Type v} (P : ι → X → Prop) (x : X) : Prop :=
  ∀ i : ι, P i x

/-- Sequential application of a repair schedule `seq : List ι`, executing from head to tail:
    `applySeq r [i₁, i₂] x = r i₂ (r i₁ x)`. -/
def applySeq {X : Type u} {ι : Type v} (r : ι → X → X) : List ι → X → X
  | [], x => x
  | i :: rest, x => applySeq r rest (r i x)

/-- A repair schedule is complete when every index `i : ι` appears at least once. -/
def CompleteOrder {ι : Type v} (seq : List ι) : Prop :=
  ∀ i : ι, i ∈ seq

/-- Mutual preservation on distinct indices. -/
def PreservesOthers {X : Type u} {ι : Type v} (P : ι → X → Prop) (r : ι → X → X) : Prop :=
  ∀ (i j : ι), i ≠ j → ∀ x : X, P i x → P i (r j x)

/-- Unconditional preservation of every obligation by every repair. -/
def PreservesAll {X : Type u} {ι : Type v} (P : ι → X → Prop) (r : ι → X → X) : Prop :=
  ∀ (i j : ι) (x : X), P i x → P i (r j x)

/-- Pairwise commutation of repairs. -/
def PairwiseCommute {X : Type u} {ι : Type v} (r : ι → X → X) : Prop :=
  ∀ (i j : ι) (x : X), r i (r j x) = r j (r i x)

/-- Idempotence of every repair. -/
def AllIdempotent {X : Type u} {ι : Type v} (r : ι → X → X) : Prop :=
  ∀ (i : ι) (x : X), r i (r i x) = r i x

theorem applySeq_nil {X : Type u} {ι : Type v} (r : ι → X → X) (x : X) :
    applySeq r [] x = x := rfl

theorem applySeq_cons {X : Type u} {ι : Type v} (r : ι → X → X) (i : ι) (rest : List ι) (x : X) :
    applySeq r (i :: rest) x = applySeq r rest (r i x) := rfl

theorem applySeq_append {X : Type u} {ι : Type v} (r : ι → X → X)
    (u v : List ι) (x : X) :
    applySeq r (u ++ v) x = applySeq r v (applySeq r u x) := by
  induction u generalizing x with
  | nil => rfl
  | cons i rest ih => exact ih (r i x)

/-- Degenerate case (empty obligation family): the empty schedule is complete and succeeds. -/
theorem empty_family_succeeds {X : Type u} {ι : Type v} [IsEmpty ι]
    (P : ι → X → Prop) (r : ι → X → X) (x : X) :
    CompleteOrder ([] : List ι) ∧ SatisfiesAll P (applySeq r [] x) :=
  ⟨fun i => isEmptyElim i, fun i => isEmptyElim i⟩

/-! ## Section 2: Mutual preservation and pairwise commutation (Requirements 1 and 2) -/

theorem preservesAll_of_locallyValid_and_preservesOthers {X : Type u} {ι : Type v}
    {P : ι → X → Prop} {r : ι → X → X}
    (hloc : LocallyValid P r) (hpres : PreservesOthers P r) :
    PreservesAll P r := by
  intro i j x hx
  rcases Classical.em (i = j) with rfl | hne
  · exact hloc i x
  · exact hpres i j hne x hx

theorem applySeq_preserves_of_all_preserve {X : Type u} {ι : Type v}
    {P : ι → X → Prop} {r : ι → X → X} {i : ι} :
    ∀ (seq : List ι) (x : X),
      (∀ j ∈ seq, ∀ y : X, P i y → P i (r j y)) →
      P i x → P i (applySeq r seq x)
  | [], _, _, hx => hx
  | j :: rest, x, hall, hx =>
      applySeq_preserves_of_all_preserve rest (r j x)
        (fun k hk => hall k (List.mem_cons_of_mem j hk))
        (hall j List.mem_cons_self x hx)

/-- Requirement 1 (constructive on `PreservesAll`, arbitrary possibly-repeating complete schedules). -/
theorem complete_order_succeeds_of_preservesAll {X : Type u} {ι : Type v}
    {P : ι → X → Prop} {r : ι → X → X}
    (hloc : LocallyValid P r) (hpres : PreservesAll P r)
    {seq : List ι} (hcomp : CompleteOrder seq) (x : X) :
    SatisfiesAll P (applySeq r seq x) := by
  intro i
  have hmem : ∀ (L : List ι) (y : X), i ∈ L → P i (applySeq r L y) := by
    intro L
    induction L with
    | nil => intro _ h; cases h
    | cons j rest ih =>
      intro y hi
      rcases List.mem_cons.mp hi with rfl | htail
      · exact applySeq_preserves_of_all_preserve rest (r i y)
          (fun k _ => hpres i k) (hloc i y)
      · exact ih (r j y) htail
  exact hmem seq x (hcomp i)

/-- Requirement 1 (constructive for duplicate-free complete schedules under `PreservesOthers`,
    requiring no `DecidableEq` or classical logic). -/
theorem complete_nodup_order_succeeds_of_preservesOthers {X : Type u} {ι : Type v}
    {P : ι → X → Prop} {r : ι → X → X}
    (hloc : LocallyValid P r) (hpres : PreservesOthers P r)
    {seq : List ι} (hnd : seq.Nodup) (hcomp : CompleteOrder seq) (x : X) :
    SatisfiesAll P (applySeq r seq x) := by
  intro i
  have hmem : ∀ (L : List ι) (y : X), L.Nodup → i ∈ L → P i (applySeq r L y) := by
    intro L
    induction L with
    | nil => intro _ _ h; cases h
    | cons j rest ih =>
      intro y hL hi
      rcases List.nodup_cons.mp hL with ⟨hjnot, hrest_nd⟩
      rcases List.mem_cons.mp hi with rfl | htail
      · refine applySeq_preserves_of_all_preserve rest (r i y) ?_ (hloc i y)
        intro k hk
        have hne : i ≠ k := fun heq => hjnot (heq ▸ hk)
        exact hpres i k hne
      · exact ih (r j y) hrest_nd htail
  exact hmem seq x hnd (hcomp i)

/-- Requirement 1 (arbitrary complete schedules under `PreservesOthers`, using `Classical.em`). -/
theorem complete_order_succeeds_of_preservesOthers {X : Type u} {ι : Type v}
    {P : ι → X → Prop} {r : ι → X → X}
    (hloc : LocallyValid P r) (hpres : PreservesOthers P r)
    {seq : List ι} (hcomp : CompleteOrder seq) (x : X) :
    SatisfiesAll P (applySeq r seq x) :=
  complete_order_succeeds_of_preservesAll hloc
    (preservesAll_of_locallyValid_and_preservesOthers hloc hpres) hcomp x

theorem applySeq_comm_single {X : Type u} {ι : Type v}
    {r : ι → X → X} (hcomm : PairwiseCommute r) (i : ι) :
    ∀ (seq : List ι) (x : X), applySeq r seq (r i x) = r i (applySeq r seq x)
  | [], _ => rfl
  | j :: rest, x => by
      change applySeq r rest (r j (r i x)) = r i (applySeq r rest (r j x))
      rw [hcomm j i x, applySeq_comm_single hcomm i rest (r j x)]

/-- Requirement 2: Pairwise commuting locally valid repairs succeed under EVERY complete
    schedule (100% constructive, arbitrary repetitions and empty `ι` allowed). -/
theorem complete_order_succeeds_of_commute {X : Type u} {ι : Type v}
    {P : ι → X → Prop} {r : ι → X → X}
    (hloc : LocallyValid P r) (hcomm : PairwiseCommute r)
    {seq : List ι} (hcomp : CompleteOrder seq) (x : X) :
    SatisfiesAll P (applySeq r seq x) := by
  intro i
  have hmem : ∀ (L : List ι) (y : X), i ∈ L → P i (applySeq r L y) := by
    intro L
    induction L with
    | nil => intro _ h; cases h
    | cons j rest ih =>
      intro y hi
      rcases List.mem_cons.mp hi with rfl | htail
      · change P i (applySeq r rest (r i y))
        rw [applySeq_comm_single hcomm i rest y]
        exact hloc i (applySeq r rest y)
      · exact ih (r j y) htail
  exact hmem seq x (hcomp i)

/-! ## Section 3: Countermodels for Requirements 3, 4, and 5 -/

/- Requirements 3 and 4 (infeasible countermodel): idempotent locally valid repairs
    for mutually incompatible obligations fail for every schedule. -/
namespace CountermodelIdempotentInfeasible

def P : Bool → Bool → Prop
  | false, x => x = false
  | true,  x => x = true

def r : Bool → Bool → Bool
  | false, _ => false
  | true,  _ => true

theorem locally_valid : LocallyValid P r := by
  intro i x; cases i <;> rfl

theorem all_idempotent : AllIdempotent r := by
  intro i x; cases i <;> rfl

theorem no_global_solution : ¬ ∃ x : Bool, SatisfiesAll P x := by
  rintro ⟨x, hx⟩
  have h0 : x = false := hx false
  have h1 : x = true := hx true
  rw [h0] at h1
  exact (by first | cases h1 | exact absurd h1 (by simp))

theorem no_schedule_succeeds (seq : List Bool) (x : Bool) :
    ¬ SatisfiesAll P (applySeq r seq x) :=
  fun h => no_global_solution ⟨applySeq r seq x, h⟩

end CountermodelIdempotentInfeasible

/- Requirements 3 and 4 (feasible countermodel): a global solution `(true, true)` EXISTS,
    every repair is locally valid and idempotent, yet NO nonempty repair sequence succeeds. -/
namespace CountermodelIdempotentFeasibleFails

def P : Bool → (Bool × Bool) → Prop
  | false, p => p.1 = true
  | true,  p => p.2 = true

def r : Bool → (Bool × Bool) → (Bool × Bool)
  | false, _ => (true, false)
  | true,  _ => (false, true)

theorem locally_valid : LocallyValid P r := by
  intro i p; cases i <;> rfl

theorem all_idempotent : AllIdempotent r := by
  intro i p; cases i <;> rfl

theorem globally_feasible : ∃ p : Bool × Bool, SatisfiesAll P p :=
  ⟨(true, true), fun i => by cases i <;> rfl⟩

private theorem applySeq_cons_not_satisfies :
    ∀ (seq : List Bool) (i : Bool) (p : Bool × Bool),
      ¬ SatisfiesAll P (applySeq r (i :: seq) p)
  | [], false, _, h => (by first | cases (h true) | exact absurd (h true) (by simp))
  | [], true,  _, h => (by first | cases (h false) | exact absurd (h false) (by simp))
  | j :: rest, i, p, h => applySeq_cons_not_satisfies rest j (r i p) h

theorem no_nonempty_schedule_succeeds {seq : List Bool} (hne : seq ≠ []) (p : Bool × Bool) :
    ¬ SatisfiesAll P (applySeq r seq p) := by
  cases seq with
  | nil => exact False.elim (hne rfl)
  | cons i rest => exact applySeq_cons_not_satisfies rest i p

end CountermodelIdempotentFeasibleFails

private theorem fin3_cases (x : Fin 3) :
    x = ⟨0, by decide⟩ ∨ x = ⟨1, by decide⟩ ∨ x = ⟨2, by decide⟩ := by
  rcases x with ⟨n, hn⟩
  match n, hn with
  | 0, _ => exact Or.inl rfl
  | 1, _ => exact Or.inr (Or.inl rfl)
  | 2, _ => exact Or.inr (Or.inr rfl)
  | n + 3, hn => exact False.elim (Nat.not_lt.mpr (Nat.le_add_left 3 n) hn)

private theorem fin4_cases (x : Fin 4) :
    x = ⟨0, by decide⟩ ∨ x = ⟨1, by decide⟩ ∨ x = ⟨2, by decide⟩ ∨ x = ⟨3, by decide⟩ := by
  rcases x with ⟨n, hn⟩
  match n, hn with
  | 0, _ => exact Or.inl rfl
  | 1, _ => exact Or.inr (Or.inl rfl)
  | 2, _ => exact Or.inr (Or.inr (Or.inl rfl))
  | 3, _ => exact Or.inr (Or.inr (Or.inr rfl))
  | n + 4, hn => exact False.elim (Nat.not_lt.mpr (Nat.le_add_left 4 n) hn)

/- Requirement 5 countermodel (also separating feasibility from operational reachability):
    3 obligations on `Fin 4`: every pair `(i, j)` has a 2-step composition succeeding
    universally on all states, a global solution `3` EXISTS, yet NO repair sequence of
    any length succeeds starting from `{0, 1, 2}`. -/
namespace CountermodelPairwiseNotGlobal

def s0 : Fin 4 := ⟨0, by decide⟩
def s1 : Fin 4 := ⟨1, by decide⟩
def s2 : Fin 4 := ⟨2, by decide⟩
def s3 : Fin 4 := ⟨3, by decide⟩

def i0 : Fin 3 := ⟨0, by decide⟩
def i1 : Fin 3 := ⟨1, by decide⟩
def i2 : Fin 3 := ⟨2, by decide⟩

def P (i : Fin 3) (x : Fin 4) : Prop :=
  match i.val with
  | 0 => x ≠ s2
  | 1 => x ≠ s0
  | _ => x ≠ s1

def r (i : Fin 3) (x : Fin 4) : Fin 4 :=
  match i.val with
  | 0 => if x = s2 then s0 else x
  | 1 => if x = s0 then s1 else x
  | _ => if x = s1 then s2 else x

instance : (i : Fin 3) → (x : Fin 4) → Decidable (P i x)
  | ⟨0, _⟩, x => inferInstanceAs (Decidable (x ≠ s2))
  | ⟨1, _⟩, x => inferInstanceAs (Decidable (x ≠ s0))
  | ⟨2, _⟩, x => inferInstanceAs (Decidable (x ≠ s1))

theorem locally_valid : LocallyValid P r := by
  intro i x
  rcases fin3_cases i with rfl | rfl | rfl <;>
    rcases fin4_cases x with rfl | rfl | rfl | rfl <;> decide

theorem all_idempotent : AllIdempotent r := by
  intro i x
  rcases fin3_cases i with rfl | rfl | rfl <;>
    rcases fin4_cases x with rfl | rfl | rfl | rfl <;> rfl

theorem globally_feasible : SatisfiesAll P s3 := by
  intro i
  rcases fin3_cases i with rfl | rfl | rfl <;> decide

/-- Every pair `(i, j)` admits a universally successful composition of length ≤ 2. -/
theorem every_pair_has_universal_composition (i j : Fin 3) :
    ∃ seq : List (Fin 3), seq.length ≤ 2 ∧
      ∀ x : Fin 4, P i (applySeq r seq x) ∧ P j (applySeq r seq x) := by
  rcases fin3_cases i with rfl | rfl | rfl <;> rcases fin3_cases j with rfl | rfl | rfl
  · refine ⟨[i0], by decide, fun x => ?_⟩
    rcases fin4_cases x with rfl | rfl | rfl | rfl <;> decide
  · refine ⟨[i0, i1], by decide, fun x => ?_⟩
    rcases fin4_cases x with rfl | rfl | rfl | rfl <;> decide
  · refine ⟨[i2, i0], by decide, fun x => ?_⟩
    rcases fin4_cases x with rfl | rfl | rfl | rfl <;> decide
  · refine ⟨[i0, i1], by decide, fun x => ?_⟩
    rcases fin4_cases x with rfl | rfl | rfl | rfl <;> decide
  · refine ⟨[i1], by decide, fun x => ?_⟩
    rcases fin4_cases x with rfl | rfl | rfl | rfl <;> decide
  · refine ⟨[i1, i2], by decide, fun x => ?_⟩
    rcases fin4_cases x with rfl | rfl | rfl | rfl <;> decide
  · refine ⟨[i2, i0], by decide, fun x => ?_⟩
    rcases fin4_cases x with rfl | rfl | rfl | rfl <;> decide
  · refine ⟨[i1, i2], by decide, fun x => ?_⟩
    rcases fin4_cases x with rfl | rfl | rfl | rfl <;> decide
  · refine ⟨[i2], by decide, fun x => ?_⟩
    rcases fin4_cases x with rfl | rfl | rfl | rfl <;> decide

private theorem r_preserves_ne_s3 (i : Fin 3) {x : Fin 4} (hx : x ≠ s3) : r i x ≠ s3 := by
  rcases fin3_cases i with rfl | rfl | rfl <;>
    rcases fin4_cases x with rfl | rfl | rfl | rfl
  all_goals first | decide | exact False.elim (hx rfl)

private theorem applySeq_preserves_ne_s3 :
    ∀ (seq : List (Fin 3)) (x : Fin 4), x ≠ s3 → applySeq r seq x ≠ s3
  | [], _, hx => hx
  | i :: rest, x, hx => applySeq_preserves_ne_s3 rest (r i x) (r_preserves_ne_s3 i hx)

/-- No repair sequence of any length achieves global satisfaction from any `x ≠ s3`. -/
theorem no_sequence_succeeds_from_non_s3 (seq : List (Fin 3)) {x : Fin 4} (hx : x ≠ s3) :
    ¬ SatisfiesAll P (applySeq r seq x) := by
  intro hsat
  have hne3 : applySeq r seq x ≠ s3 := applySeq_preserves_ne_s3 seq x hx
  rcases fin4_cases (applySeq r seq x) with h | h | h | h
  · exact (hsat i1) h
  · exact (hsat i2) h
  · exact (hsat i0) h
  · exact hne3 h

end CountermodelPairwiseNotGlobal

/-! ## Section 4: Partial repair maps — final, intermediate, enabledness, protected, and resource validity -/

/-- Sequential composition of partial repair maps `r : ι → X → Option X`. -/
def applyPartialSeq {X : Type u} {ι : Type v} (r : ι → X → Option X) :
    List ι → X → Option X
  | [], x => some x
  | i :: rest, x =>
      match r i x with
      | none => none
      | some x' => applyPartialSeq r rest x'

/-- Local validity for partial repairs: whenever `r i x = some x'`, `P i x'` holds. -/
def PartialLocallyValid {X : Type u} {ι : Type v}
    (P : ι → X → Prop) (r : ι → X → Option X) : Prop :=
  ∀ (i : ι) (x x' : X), r i x = some x' → P i x'

/-- Preservation of obligations across defined partial repair transitions. -/
def PartialPreservesAll {X : Type u} {ι : Type v}
    (P : ι → X → Prop) (r : ι → X → Option X) : Prop :=
  ∀ (i j : ι) (x x' : X), r j x = some x' → P i x → P i x'

/-- Final-state validity: the partial schedule terminates in a globally valid state. -/
def FinalValid {X : Type u} {ι : Type v} (P : ι → X → Prop)
    (r : ι → X → Option X) (seq : List ι) (x : X) : Prop :=
  ∃ x_f : X, applyPartialSeq r seq x = some x_f ∧ SatisfiesAll P x_f

/-- Intermediate-state validity: every visited state (initial, intermediate, and final)
    satisfies the invariant `Inv` and every step is enabled. -/
def IntermediateValid {X : Type u} {ι : Type v} (Inv : X → Prop)
    (r : ι → X → Option X) : List ι → X → Prop
  | [], x => Inv x
  | i :: rest, x => Inv x ∧ ∃ x' : X, r i x = some x' ∧ IntermediateValid Inv r rest x'

/-- Preservation of enabledness: executing `r j` never disables an enabled `r i`. -/
def PreservesEnabled {X : Type u} {ι : Type v} (r : ι → X → Option X) : Prop :=
  ∀ (i j : ι) (x x' : X), (r i x).isSome → r j x = some x' → (r i x').isSome

/-- Protected obligation preservation: every defined step preserves `Prot`. -/
def PreservesProtected {X : Type u} {ι : Type v}
    (Prot : X → Prop) (r : ι → X → Option X) : Prop :=
  ∀ (i : ι) (x x' : X), Prot x → r i x = some x' → Prot x'

/-- Additive resource cost of a repair schedule (allows zero-cost repairs). -/
def seqCost {ι : Type v} (cost : ι → ℕ) : List ι → ℕ
  | [] => 0
  | i :: rest => cost i + seqCost cost rest

/-- Resource-constrained final validity within budget `B`. -/
def ResourceValid {X : Type u} {ι : Type v} (P : ι → X → Prop)
    (r : ι → X → Option X) (cost : ι → ℕ) (B : ℕ) (seq : List ι) (x : X) : Prop :=
  FinalValid P r seq x ∧ seqCost cost seq ≤ B

theorem applyPartialSeq_isSome_of_preservesEnabled {X : Type u} {ι : Type v}
    {r : ι → X → Option X} (hen : PreservesEnabled r) :
    ∀ (seq : List ι) (x : X),
      (∀ i ∈ seq, (r i x).isSome) →
      ∃ x_f : X, applyPartialSeq r seq x = some x_f
  | [], x, _ => ⟨x, rfl⟩
  | i :: rest, x, hall => by
      have hi : (r i x).isSome := hall i List.mem_cons_self
      cases hri : r i x with
      | none => simp [hri] at hi
      | some x' =>
        have hrest : ∀ k ∈ rest, (r k x').isSome := fun k hk =>
          hen k i x x' (hall k (List.mem_cons_of_mem i hk)) hri
        obtain ⟨x_f, hxf⟩ := applyPartialSeq_isSome_of_preservesEnabled hen rest x' hrest
        exact ⟨x_f, by simp only [applyPartialSeq, hri, hxf]⟩

theorem intermediateValid_of_preservesProtected {X : Type u} {ι : Type v}
    {Prot : X → Prop} {r : ι → X → Option X}
    (hprot : PreservesProtected Prot r) :
    ∀ (seq : List ι) (x x_f : X),
      Prot x → applyPartialSeq r seq x = some x_f →
      IntermediateValid Prot r seq x ∧ Prot x_f
  | [], x, x_f, hx, heq => by
      cases heq
      exact ⟨hx, hx⟩
  | i :: rest, x, x_f, hx, heq => by
      dsimp only [applyPartialSeq] at heq
      cases hri : r i x with
      | none => rw [hri] at heq; exact (by first | cases heq | exact absurd heq (by simp))
      | some x' =>
        rw [hri] at heq
        have hx' : Prot x' := hprot i x x' hx hri
        obtain ⟨hint, hfin⟩ := intermediateValid_of_preservesProtected hprot rest x' x_f hx' heq
        exact ⟨⟨hx, x', hri, hint⟩, hfin⟩

private theorem applyPartialSeq_preserves_obligation {X : Type u} {ι : Type v}
    {P : ι → X → Prop} {r : ι → X → Option X} (hpres : PartialPreservesAll P r) (i : ι) :
    ∀ (seq : List ι) (x x_f : X),
      applyPartialSeq r seq x = some x_f → P i x → P i x_f
  | [], x, x_f, heq, hx => by cases heq; exact hx
  | j :: rest, x, x_f, heq, hx => by
      dsimp only [applyPartialSeq] at heq
      cases hrj : r j x with
      | none => rw [hrj] at heq; exact (by first | cases heq | exact absurd heq (by simp))
      | some x' =>
        rw [hrj] at heq
        exact applyPartialSeq_preserves_obligation hpres i rest x' x_f heq
          (hpres i j x x' hrj hx)

/-- Joint composition theorem for partial repairs: enabledness preservation, protected
    preservation, local validity, mutual preservation, and budget feasibility jointly
    guarantee final validity, intermediate safety, and resource validity. -/
theorem partial_repair_composition {X : Type u} {ι : Type v}
    {P : ι → X → Prop} {Prot : X → Prop} {r : ι → X → Option X}
    (cost : ι → ℕ) (B : ℕ) {seq : List ι} {x : X}
    (hloc : PartialLocallyValid P r)
    (hpres : PartialPreservesAll P r)
    (hen : PreservesEnabled r)
    (hprot : PreservesProtected Prot r)
    (hinit_en : ∀ i ∈ seq, (r i x).isSome)
    (hinit_prot : Prot x)
    (hcomp : CompleteOrder seq)
    (hbud : seqCost cost seq ≤ B) :
    ResourceValid P r cost B seq x ∧ IntermediateValid Prot r seq x := by
  obtain ⟨x_f, hxf⟩ := applyPartialSeq_isSome_of_preservesEnabled hen seq x hinit_en
  have hsat : SatisfiesAll P x_f := by
    intro i
    have hmem : ∀ (L : List ι) (y y_f : X),
        i ∈ L → applyPartialSeq r L y = some y_f → P i y_f := by
      intro L
      induction L with
      | nil => intro _ _ h _; cases h
      | cons j rest ih =>
        intro y y_f hi heq
        dsimp only [applyPartialSeq] at heq
        cases hrj : r j y with
        | none => rw [hrj] at heq; exact (by first | cases heq | exact absurd heq (by simp))
        | some y' =>
          rw [hrj] at heq
          rcases List.mem_cons.mp hi with rfl | htail
          · exact applyPartialSeq_preserves_obligation hpres i rest y' y_f heq (hloc i y y' hrj)
          · exact ih y' y_f htail heq
    exact hmem seq x x_f (hcomp i) hxf
  have hint := (intermediateValid_of_preservesProtected hprot seq x x_f hinit_prot hxf).1
  exact ⟨⟨⟨x_f, hxf, hsat⟩, hbud⟩, hint⟩

/- Explicit countermodels separating the five partial-repair notions:
    (a) Final-state valid yet violates intermediate protected obligation;
    (b) Both repairs individually enabled yet sequential execution fails without `PreservesEnabled`;
    (c) Final + intermediate valid yet violates a tight resource budget `B = 1` (while zero-cost succeeds). -/
namespace CountermodelPartialNotions

def P_exc : Unit → Fin 3 → Prop := fun _ x => x = ⟨2, by decide⟩
def Prot_exc : Fin 3 → Prop := fun x => x ≠ ⟨1, by decide⟩

instance : DecidablePred Prot_exc := fun x => inferInstanceAs (Decidable (x ≠ ⟨1, by decide⟩))

def r_exc : Bool → Fin 3 → Option (Fin 3)
  | false, _ => some ⟨1, by decide⟩
  | true,  _ => some ⟨2, by decide⟩

theorem final_without_intermediate :
    FinalValid (fun (_ : Unit) x => x = ⟨2, by decide⟩) (fun _ x => r_exc true x) [()] ⟨0, by decide⟩ ∧
    (∃ x_f, applyPartialSeq r_exc [false, true] ⟨0, by decide⟩ = some x_f ∧
      Prot_exc ⟨0, by decide⟩ ∧ Prot_exc x_f ∧ P_exc () x_f) ∧
    ¬ IntermediateValid Prot_exc r_exc [false, true] ⟨0, by decide⟩ := by
  refine ⟨⟨⟨2, by decide⟩, rfl, fun _ => rfl⟩,
    ⟨⟨2, by decide⟩, rfl, by decide, by decide, rfl⟩, ?_⟩
  rintro ⟨_, x', hx', hmid, _⟩
  cases hx'
  exact hmid rfl

def r_dis : Bool → Bool → Option Bool
  | false, false => some true
  | false, true  => none
  | true,  false => some true
  | true,  true  => none

theorem individually_enabled_but_composition_disabled :
    (r_dis false false).isSome = true ∧
    (r_dis true false).isSome = true ∧
    applyPartialSeq r_dis [false, true] false = none ∧
    applyPartialSeq r_dis [true, false] false = none := by
  refine ⟨rfl, rfl, rfl, rfl⟩

def cost1 : Bool → ℕ := fun _ => 1
def cost0 : Bool → ℕ := fun _ => 0

theorem final_valid_violates_budget_but_zero_cost_succeeds :
    seqCost cost1 [false, true] = 2 ∧
    ¬ (seqCost cost1 [false, true] ≤ 1) ∧
    seqCost cost0 [false, true] ≤ 0 := by
  decide

end CountermodelPartialNotions

/-! ## Section 5: Invalidation dependency relation, acyclic ordering theorem, and countermodels -/

/-- Dependency relation: repair `j` can invalidate obligation `P i`, requiring `j` before `i`. -/
def Invalidates {X : Type u} {ι : Type v} (P : ι → X → Prop) (r : ι → X → X)
    (j i : ι) : Prop :=
  ∃ x : X, P i x ∧ ¬ P i (r j x)

/-- Acyclicity of a binary relation `R`: no element reaches itself in one or more steps. -/
def Acyclic {ι : Type v} (R : ι → ι → Prop) : Prop :=
  ∀ i : ι, ¬ Relation.TransGen R i i

/-- Topological order predicate for `R`: no later element `b` has an `R`-edge to an earlier `a`. -/
def IsTopoOrder {ι : Type v} (R : ι → ι → Prop) (L : List ι) : Prop :=
  ∀ (u v : List ι) (a b : ι), L = u ++ a :: v → b ∈ v → ¬ R b a

theorem invalidates_irrefl_of_locallyValid {X : Type u} {ι : Type v}
    {P : ι → X → Prop} {r : ι → X → X} (hloc : LocallyValid P r) (i : ι) :
    ¬ Invalidates P r i i := by
  rintro ⟨x, _, hnot⟩
  exact hnot (hloc i x)

theorem preserves_of_not_invalidates {X : Type u} {ι : Type v}
    {P : ι → X → Prop} {r : ι → X → X} {j i : ι}
    (h : ¬ Invalidates P r j i) (x : X) (hx : P i x) :
    P i (r j x) :=
  Classical.byContradiction fun hnot => h ⟨x, hx, hnot⟩

/-- Every nonempty finite subset under an acyclic relation has a source (no incoming edge). -/
theorem exists_source_of_acyclic {ι : Type v} [Fintype ι] {R : ι → ι → Prop}
    (hacyc : Acyclic R) {S : Finset ι} (hne : S.Nonempty) :
    ∃ m ∈ S, ∀ y ∈ S, ¬ R y m := by
  by_contra hno
  have hstep : ∀ x ∈ S, ∃ y ∈ S, R y x := by
    intro x hx
    by_contra hnone
    exact hno ⟨x, hx, fun y hy hR => hnone ⟨y, hy, hR⟩⟩
  rcases hne with ⟨x₀, hx₀⟩
  let next : {x : ι // x ∈ S} → {x : ι // x ∈ S} := fun ⟨x, hx⟩ =>
    let y := Classical.choose (hstep x hx)
    let hy := Classical.choose_spec (hstep x hx)
    ⟨y, hy.1⟩
  have hnext_R : ∀ s : {x : ι // x ∈ S}, R (next s).val s.val := fun ⟨x, hx⟩ =>
    (Classical.choose_spec (hstep x hx)).2
  let chain : ℕ → {x : ι // x ∈ S} := fun k => Nat.iterate next k ⟨x₀, hx₀⟩
  have hchain_step : ∀ k : ℕ, R (chain (k + 1)).val (chain k).val := by
    intro k
    have h : chain (k + 1) = next (chain k) := Function.iterate_succ_apply' next k _
    rw [h]
    exact hnext_R (chain k)
  have hchain_trans : ∀ d k : ℕ, Relation.TransGen R (chain (k + d + 1)).val (chain k).val := by
    intro d
    induction d with
    | zero => intro k; exact Relation.TransGen.single (hchain_step k)
    | succ d ih =>
      intro k
      have h1 : R (chain (k + (d + 1) + 1)).val (chain (k + d + 1)).val := hchain_step (k + d + 1)
      exact Relation.TransGen.head h1 (ih k)
  have hlt : Fintype.card ι < Fintype.card (Fin (Fintype.card ι + 1)) := by
    rw [Fintype.card_fin]
    exact Nat.lt_succ_self _
  obtain ⟨a, b, hab, heq⟩ :=
    Fintype.exists_ne_map_eq_of_card_lt (fun k : Fin (Fintype.card ι + 1) => (chain k.val).val) hlt
  have hord : ∃ p q : ℕ, p < q ∧ (chain p).val = (chain q).val := by
    rcases Nat.lt_or_gt_of_ne (fun h => hab (Fin.ext h)) with h1 | h2
    · exact ⟨a.val, b.val, h1, heq⟩
    · exact ⟨b.val, a.val, h2, heq.symm⟩
  rcases hord with ⟨p, q, hpq, hpq_eq⟩
  have hq : q = p + (q - p - 1) + 1 := by omega
  have hcyc := hchain_trans (q - p - 1) p
  rw [← hq, ← hpq_eq] at hcyc
  exact hacyc (chain p).val hcyc

private theorem exists_topoOrder_finset {ι : Type v} [Fintype ι] [DecidableEq ι]
    {R : ι → ι → Prop} (hacyc : Acyclic R) :
    ∀ (n : ℕ) (S : Finset ι), S.card ≤ n →
      ∃ L : List ι, L.Nodup ∧ (∀ i, i ∈ L ↔ i ∈ S) ∧ IsTopoOrder R L
  | 0, S, h0 => by
      have hS : S = ∅ := Finset.card_eq_zero.mp (Nat.le_zero.mp h0)
      subst hS
      refine ⟨[], List.nodup_nil, fun i => by simp, ?_⟩
      intro u v a _ h
      cases u <;> cases h
  | n + 1, S, hle => by
      by_cases hempty : S = ∅
      · subst hempty
        refine ⟨[], List.nodup_nil, fun i => by simp, ?_⟩
        intro u v a _ h
        cases u <;> cases h
      · have hne : S.Nonempty := Finset.nonempty_iff_ne_empty.mpr hempty
        obtain ⟨m, hmS, hmin⟩ := exists_source_of_acyclic hacyc hne
        have hlt : (S.erase m).card < S.card := Finset.card_erase_lt_of_mem hmS
        have hle' : (S.erase m).card ≤ n := by omega
        obtain ⟨L', hnd', hmem', htopo'⟩ := exists_topoOrder_finset hacyc n (S.erase m) hle'
        refine ⟨m :: L', ?_, ?_, ?_⟩
        · apply List.nodup_cons.mpr
          refine ⟨fun hmL' => ?_, hnd'⟩
          exact (Finset.mem_erase.mp ((hmem' m).mp hmL')).1 rfl
        · intro i
          rw [List.mem_cons, hmem', Finset.mem_erase]
          constructor
          · rintro (rfl | ⟨_, hiS⟩)
            · exact hmS
            · exact hiS
          · intro hiS
            by_cases him : i = m
            · exact Or.inl him
            · exact Or.inr ⟨him, hiS⟩
        · intro u v a b hEq hb
          cases u with
          | nil =>
            simp only [List.nil_append, List.cons.injEq] at hEq
            rcases hEq with ⟨rfl, rfl⟩
            have hbS : b ∈ S := (Finset.mem_erase.mp ((hmem' b).mp hb)).2
            exact hmin b hbS
          | cons c u' =>
            simp only [List.cons_append, List.cons.injEq] at hEq
            rcases hEq with ⟨_, hrest⟩
            exact htopo' u' v a b hrest hb

/-- Any topological order of `Invalidates P r` satisfies all listed obligations. -/
theorem applySeq_satisfies_of_topoOrder {X : Type u} {ι : Type v}
    {P : ι → X → Prop} {r : ι → X → X}
    (hloc : LocallyValid P r) :
    ∀ (L : List ι) (x : X),
      IsTopoOrder (Invalidates P r) L →
      ∀ i ∈ L, P i (applySeq r L x)
  | [], _, _, _, hi => by cases hi
  | a :: rest, x, htopo, i, hi => by
      have htopo_rest : IsTopoOrder (Invalidates P r) rest := fun u v c b hEq hb =>
        htopo (a :: u) v c b (by simp [hEq]) hb
      rcases List.mem_cons.mp hi with rfl | htail
      · refine applySeq_preserves_of_all_preserve rest (r i x) ?_ (hloc i x)
        intro b hb
        exact preserves_of_not_invalidates (htopo [] rest i b rfl hb)
      · exact applySeq_satisfies_of_topoOrder hloc rest (r a x) htopo_rest i htail

/-- Acyclic Ordering Theorem: for finite `ι`, locally valid total repairs with an acyclic
    invalidation relation admit a complete duplicate-free schedule succeeding on every state. -/
theorem exists_successful_order_of_acyclic {X : Type u} {ι : Type v} [Fintype ι]
    {P : ι → X → Prop} {r : ι → X → X}
    (hloc : LocallyValid P r) (hacyc : Acyclic (Invalidates P r)) :
    ∃ seq : List ι, seq.Nodup ∧ CompleteOrder seq ∧
      ∀ x : X, SatisfiesAll P (applySeq r seq x) := by
  letI := Classical.decEq ι
  obtain ⟨seq, hnd, hmem, htopo⟩ :=
    exists_topoOrder_finset hacyc (Fintype.card ι) Finset.univ (by rw [Finset.card_univ])
  have hcomp : CompleteOrder seq := fun i => (hmem i).mpr (Finset.mem_univ i)
  exact ⟨seq, hnd, hcomp, fun x i => applySeq_satisfies_of_topoOrder hloc seq x htopo i (hcomp i)⟩

/-- Sharper reachable-state theorem: global acyclicity is not needed if later steps
    preserve `P i` on the states actually reached along the execution from `x`. -/
theorem applySeq_satisfies_of_reachable_preservation {X : Type u} {ι : Type v}
    {P : ι → X → Prop} {r : ι → X → X}
    (hloc : LocallyValid P r) (seq : List ι) (x : X)
    (hcomp : CompleteOrder seq)
    (hreach : ∀ (u v : List ι) (i : ι), seq = u ++ i :: v →
      P i (applySeq r (u ++ [i]) x) → P i (applySeq r v (applySeq r (u ++ [i]) x))) :
    SatisfiesAll P (applySeq r seq x) := by
  intro i
  obtain ⟨u, v, hsplit⟩ := List.append_of_mem (hcomp i)
  have hpi : P i (applySeq r (u ++ [i]) x) := by
    rw [applySeq_append]
    exact hloc i (applySeq r u x)
  have hfin := hreach u v i hsplit hpi
  rw [← applySeq_append] at hfin
  have hcat : (u ++ [i]) ++ v = seq := by
    rw [List.append_assoc, List.singleton_append, ← hsplit]
  rwa [hcat] at hfin

/- Countermodel showing acyclicity of `Invalidates` is NOT necessary for a universally
    successful ordering: `Invalidates P r` has a 2-cycle `false ↔ true`, yet `[false, true]`
    establishes both obligations from EVERY state `x : Fin 4`. -/
namespace CountermodelCycleYetSucceeds

def s0 : Fin 4 := ⟨0, by decide⟩
def s1 : Fin 4 := ⟨1, by decide⟩
def s2 : Fin 4 := ⟨2, by decide⟩
def s3 : Fin 4 := ⟨3, by decide⟩

def P : Bool → Fin 4 → Prop
  | false, x => x ≠ s2
  | true,  x => x ≠ s1

instance : (b : Bool) → (x : Fin 4) → Decidable (P b x)
  | false, x => inferInstanceAs (Decidable (x ≠ s2))
  | true, x => inferInstanceAs (Decidable (x ≠ s1))

def r : Bool → Fin 4 → Fin 4
  | false, x => if x = s2 then s1 else s0
  | true,  x => if x = s3 then s2 else s0

theorem locally_valid : LocallyValid P r := by
  intro i x
  cases i <;> rcases fin4_cases x with rfl | rfl | rfl | rfl <;> decide

theorem has_two_cycle :
    Invalidates P r false true ∧ Invalidates P r true false ∧ ¬ Acyclic (Invalidates P r) := by
  have h1 : Invalidates P r false true := ⟨s2, by decide, by decide⟩
  have h2 : Invalidates P r true false := ⟨s3, by decide, by decide⟩
  refine ⟨h1, h2, fun hacyc => hacyc false ?_⟩
  exact Relation.TransGen.head h1 (Relation.TransGen.single h2)

theorem schedule_succeeds_universally (x : Fin 4) :
    SatisfiesAll P (applySeq r [false, true] x) := by
  intro i
  cases i <;> rcases fin4_cases x with rfl | rfl | rfl | rfl <;> decide

end CountermodelCycleYetSucceeds

/- Countermodel for partial repairs: obligation-invalidation is empty (hence acyclic!),
    yet an enabledness-disabling 2-cycle prevents ANY complete ordering from succeeding.
    Correcting the premise requires acyclicity of `PartialInvalidates ∪ Disables`. -/
namespace CountermodelAcyclicPartialDisabled

def PartialInvalidates {X : Type u} {ι : Type v}
    (P : ι → X → Prop) (r : ι → X → Option X) (j i : ι) : Prop :=
  ∃ x x' : X, r j x = some x' ∧ P i x ∧ ¬ P i x'

def Disables {X : Type u} {ι : Type v} (r : ι → X → Option X) (j i : ι) : Prop :=
  ∃ x x' : X, r j x = some x' ∧ (r i x).isSome ∧ ¬ (r i x').isSome

def P : Bool → Bool → Prop := fun _ x => x = true

def r : Bool → Bool → Option Bool := CountermodelPartialNotions.r_dis

theorem partial_locally_valid : PartialLocallyValid P r := by
  intro i x x' h
  cases i <;> cases x <;> simp [r, CountermodelPartialNotions.r_dis] at h
  · exact h
  · exact h

theorem obligation_invalidation_acyclic : Acyclic (PartialInvalidates P r) := by
  intro i h
  have hempty : ∀ a b, ¬ PartialInvalidates P r a b := by
    rintro a b ⟨x, x', hrx, hx, hnot⟩
    cases a <;> cases x <;> simp [r, CountermodelPartialNotions.r_dis] at hrx
    · exact hnot hrx
    · exact hnot hrx
  cases h with
  | single h1 => exact hempty _ _ h1
  | tail _ h2 => exact hempty _ _ h2

theorem disables_has_cycle : Disables r false true ∧ Disables r true false := by
  exact ⟨⟨false, true, rfl, rfl, by decide⟩, ⟨false, true, rfl, rfl, by decide⟩⟩

theorem no_complete_order_succeeds_from_false {seq : List Bool} (hcomp : CompleteOrder seq) :
    ¬ FinalValid P r seq false := by
  rintro ⟨x_f, hxf, _⟩
  cases seq with
  | nil => exact False.elim (by cases hcomp false)
  | cons a rest =>
    cases rest with
    | nil =>
      cases a
      · have ht := hcomp true
        simp at ht
      · have hf := hcomp false
        simp at hf
    | cons b tail =>
      cases a <;> cases b <;>
        simp [applyPartialSeq, r, CountermodelPartialNotions.r_dis] at hxf

end CountermodelAcyclicPartialDisabled

/-! ## Section 6: Repeated repair under well-founded and finite `ℕ` progress measures -/

/-- A progress measure `μ : X → α` strictly decreases under `Rel` whenever any violated
    obligation is repaired. -/
def ProgressMeasure {X : Type u} {ι : Type v} {α : Type w}
    (P : ι → X → Prop) (r : ι → X → X) (μ : X → α) (Rel : α → α → Prop) : Prop :=
  ∀ (i : ι) (x : X), ¬ P i x → Rel (μ (r i x)) (μ x)

/-- General well-founded existence theorem: under a well-founded progress measure,
    every initial state admits a finite repair sequence reaching global satisfaction
    (explicitly uses classical choice on `SatisfiesAll P x`). -/
theorem exists_repeated_repair_of_wellFounded {X : Type u} {ι : Type v} {α : Type w}
    {P : ι → X → Prop} {r : ι → X → X} {μ : X → α} {Rel : α → α → Prop}
    (hWF : WellFounded Rel) (hprog : ProgressMeasure P r μ Rel) (x : X) :
    ∃ seq : List ι, SatisfiesAll P (applySeq r seq x) := by
  have hmain : ∀ a : α, ∀ y : X, μ y = a → ∃ seq : List ι, SatisfiesAll P (applySeq r seq y) := by
    refine fun a => hWF.induction (C := fun a => ∀ y : X, μ y = a → ∃ seq : List ι, SatisfiesAll P (applySeq r seq y)) a ?_
    intro a ih y hy
    rcases Classical.em (SatisfiesAll P y) with hsat | hnsat
    · exact ⟨[], hsat⟩
    · obtain ⟨i, hi⟩ := Classical.not_forall.mp hnsat
      have hrel : Rel (μ (r i y)) a := hy ▸ hprog i y hi
      obtain ⟨rest, hrest⟩ := ih (μ (r i y)) hrel (r i y) rfl
      exact ⟨i :: rest, hrest⟩
  exact hmain (μ x) x rfl

/-- Termination theorem (no infinite descent): under a well-founded progress measure,
    NO infinite chain of violated-obligation repairs can exist (constructive). -/
theorem no_infinite_violated_repair_chain {X : Type u} {ι : Type v} {α : Type w}
    {P : ι → X → Prop} {r : ι → X → X} {μ : X → α} {Rel : α → α → Prop}
    (hWF : WellFounded Rel) (hprog : ProgressMeasure P r μ Rel) :
    ¬ ∃ (f : ℕ → ι) (states : ℕ → X),
        (∀ n : ℕ, states (n + 1) = r (f n) (states n)) ∧
        (∀ n : ℕ, ¬ P (f n) (states n)) := by
  rintro ⟨f, states, hstep, hviol⟩
  have hacc : ∀ a : α, ∀ n : ℕ, μ (states n) = a → False := by
    refine fun a => hWF.induction (C := fun a => ∀ n : ℕ, μ (states n) = a → False) a ?_
    intro a ih n hn
    have hrel : Rel (μ (states (n + 1))) a := by
      rw [hstep n, ← hn]
      exact hprog (f n) (states n) (hviol n)
    exact ih (μ (states (n + 1))) hrel (n + 1) rfl
  exact hacc (μ (states 0)) 0 rfl

/-- Constructive greedy repeated-repair algorithm over a complete list `U : List ι`
    of decidable obligations. -/
def repeatedRepairLoop {X : Type u} {ι : Type v}
    (U : List ι) (P : ι → X → Prop) [∀ i x, Decidable (P i x)]
    (r : ι → X → X) : ℕ → X → List ι
  | 0, _ => []
  | fuel + 1, x =>
      match U.find? (fun i => !decide (P i x)) with
      | none => []
      | some i => i :: repeatedRepairLoop U P r fuel (r i x)

/-- Effective termination, global satisfaction, and exact step bound `≤ μ x` for
    `repeatedRepairLoop` under an `ℕ`-valued progress measure (100% constructive!). -/
theorem repeatedRepairLoop_correct {X : Type u} {ι : Type v}
    (U : List ι) (hU : CompleteOrder U)
    (P : ι → X → Prop) [∀ i x, Decidable (P i x)]
    (r : ι → X → X) (μ : X → ℕ)
    (hprog : ProgressMeasure P r μ (· < ·)) :
    ∀ (fuel : ℕ) (x : X), μ x ≤ fuel →
      SatisfiesAll P (applySeq r (repeatedRepairLoop U P r fuel x) x) ∧
      (repeatedRepairLoop U P r fuel x).length ≤ μ x
  | 0, x, hle => by
      have h0 : μ x = 0 := Nat.le_zero.mp hle
      refine ⟨fun i => ?_, Nat.zero_le _⟩
      by_cases hpi : P i x
      · exact hpi
      · have hlt := hprog i x hpi
        omega
  | fuel + 1, x, hle => by
      dsimp only [repeatedRepairLoop]
      cases hfind : U.find? (fun i => !decide (P i x)) with
      | none =>
        refine ⟨fun i => ?_, Nat.zero_le _⟩
        have hnot := List.find?_eq_none.mp hfind i (hU i)
        by_cases hpi : P i x
        · exact hpi
        · exfalso
          apply hnot
          simp [hpi]
      | some i =>
        have hpi_bool := List.find?_some hfind
        have hnotPi : ¬ P i x := by
          intro hpi
          simp [hpi] at hpi_bool
        have hlt : μ (r i x) < μ x := hprog i x hnotPi
        have hle' : μ (r i x) ≤ fuel := by omega
        obtain ⟨hsat, hlen⟩ := repeatedRepairLoop_correct U hU P r μ hprog fuel (r i x) hle'
        exact ⟨hsat, by simp only [List.length_cons]; omega⟩

/- Countermodel showing repeated repair under a strict `ℕ` progress measure succeeds
    where NO single-pass duplicate-free complete ordering succeeds (`[false, true]` and
    `[true, false]` both fail from `s3`, while `[false, true, false]` succeeds in 3 steps). -/
namespace CountermodelRepeatedBeatsSinglePass

def s0 : Fin 4 := ⟨0, by decide⟩
def s1 : Fin 4 := ⟨1, by decide⟩
def s2 : Fin 4 := ⟨2, by decide⟩
def s3 : Fin 4 := ⟨3, by decide⟩

def P : Bool → Fin 4 → Prop
  | false, x => x = s0 ∨ x = s2
  | true,  x => x = s0 ∨ x = s1 ∨ x = s3

instance instDecP (i : Bool) (x : Fin 4) : Decidable (P i x) := by
  cases i <;> dsimp [P] <;> infer_instance

def r : Bool → Fin 4 → Fin 4
  | false, x =>
      match x.val with
      | 3 => s2
      | 1 => s0
      | _ => x
  | true, x =>
      match x.val with
      | 2 => s1
      | _ => x

def μ (x : Fin 4) : ℕ := x.val

theorem locally_valid : LocallyValid P r := by
  intro i x
  cases i <;> rcases fin4_cases x with rfl | rfl | rfl | rfl <;> decide

theorem progress_strict : ProgressMeasure P r μ (· < ·) := by
  intro i x hnot
  cases i <;> rcases fin4_cases x with rfl | rfl | rfl | rfl
  all_goals first | decide | exact False.elim (hnot (by decide))

theorem single_pass_ft_fails : ¬ SatisfiesAll P (applySeq r [false, true] s3) := by
  intro h
  have hf := h false
  exact absurd hf (by decide)

theorem single_pass_tf_fails : ¬ SatisfiesAll P (applySeq r [true, false] s3) := by
  intro h
  have ht := h true
  exact absurd ht (by decide)

theorem repeated_repair_succeeds :
    SatisfiesAll P (applySeq r (repeatedRepairLoop [false, true] P r (μ s3) s3) s3) ∧
    (repeatedRepairLoop [false, true] P r (μ s3) s3).length ≤ 3 :=
  repeatedRepairLoop_correct [false, true] (fun b => by cases b <;> simp)
    P r μ progress_strict (μ s3) s3 le_rfl

end CountermodelRepeatedBeatsSinglePass

end LocalRepairComposition

#print axioms LocalRepairComposition.empty_family_succeeds
#print axioms LocalRepairComposition.complete_order_succeeds_of_preservesAll
#print axioms LocalRepairComposition.complete_nodup_order_succeeds_of_preservesOthers
#print axioms LocalRepairComposition.complete_order_succeeds_of_preservesOthers
#print axioms LocalRepairComposition.complete_order_succeeds_of_commute
#print axioms LocalRepairComposition.CountermodelIdempotentInfeasible.no_schedule_succeeds
#print axioms LocalRepairComposition.CountermodelIdempotentFeasibleFails.no_nonempty_schedule_succeeds
#print axioms LocalRepairComposition.CountermodelPairwiseNotGlobal.every_pair_has_universal_composition
#print axioms LocalRepairComposition.CountermodelPairwiseNotGlobal.no_sequence_succeeds_from_non_s3
#print axioms LocalRepairComposition.partial_repair_composition
#print axioms LocalRepairComposition.CountermodelPartialNotions.final_without_intermediate
#print axioms LocalRepairComposition.CountermodelPartialNotions.individually_enabled_but_composition_disabled
#print axioms LocalRepairComposition.CountermodelPartialNotions.final_valid_violates_budget_but_zero_cost_succeeds
#print axioms LocalRepairComposition.exists_source_of_acyclic
#print axioms LocalRepairComposition.exists_successful_order_of_acyclic
#print axioms LocalRepairComposition.applySeq_satisfies_of_reachable_preservation
#print axioms LocalRepairComposition.CountermodelCycleYetSucceeds.has_two_cycle
#print axioms LocalRepairComposition.CountermodelCycleYetSucceeds.schedule_succeeds_universally
#print axioms LocalRepairComposition.CountermodelAcyclicPartialDisabled.obligation_invalidation_acyclic
#print axioms LocalRepairComposition.CountermodelAcyclicPartialDisabled.no_complete_order_succeeds_from_false
#print axioms LocalRepairComposition.exists_repeated_repair_of_wellFounded
#print axioms LocalRepairComposition.no_infinite_violated_repair_chain
#print axioms LocalRepairComposition.repeatedRepairLoop_correct
#print axioms LocalRepairComposition.CountermodelRepeatedBeatsSinglePass.single_pass_ft_fails
#print axioms LocalRepairComposition.CountermodelRepeatedBeatsSinglePass.single_pass_tf_fails
#print axioms LocalRepairComposition.CountermodelRepeatedBeatsSinglePass.repeated_repair_succeeds