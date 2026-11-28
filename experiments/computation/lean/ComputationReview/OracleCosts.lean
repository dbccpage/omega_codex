import Computation.OracleTapeBGS

namespace ComputationReview.OracleCosts

open OmegaCodex.Computation.TuringRewriting
open OmegaCodex.Computation.BinaryTMClock
open OmegaCodex.Computation.PolyTimeClasses
open OmegaCodex.Computation.OracleTapeBGS

def transcriptCost : List Word → Nat
  | [] => 0
  | w :: ws => w.length + 1 + transcriptCost ws

private def issued : Option Word → Nat
  | none => 0
  | some w => w.length + 1

private theorem step_budget {n : Nat} {O : Word → Bool} {p : OTMProgram n}
    {c d : OTMConfig n} {q : Option Word} (step : otmStep O p c = some (d, q)) :
    issued q + d.oracle.length ≤ c.oracle.length + 1 := by
  unfold otmStep at step
  cases hp : p c.q c.head with
  | none => simp [hp] at step
  | some instr =>
    rw [hp] at step
    cases instr with
    | tape next stmt =>
      cases stmt <;> cases step <;> simp [issued]
    | writeOracle next bit => cases step; simp [issued]
    | clearOracle next => cases step; simp [issued]
    | query yes no => cases step; simp [issued]

theorem transcript_cost_le {n : Nat} (O : Word → Bool) (p : OTMProgram n) :
    ∀ fuel (c : OTMConfig n), transcriptCost (otmTrace O p fuel c).2.2 ≤
      c.oracle.length + (otmTrace O p fuel c).2.1 := by
  intro fuel
  induction fuel with
  | zero =>
    intro c
    unfold otmTrace
    cases otmStep O p c <;> simp [transcriptCost]
  | succ fuel ih =>
    intro c
    unfold otmTrace
    cases step : otmStep O p c with
    | none => simp [transcriptCost]
    | some result =>
      obtain ⟨d, q⟩ := result
      have carried := step_budget step
      have tail := ih d
      cases q with
      | none => simp only [issued, Nat.zero_add] at carried; dsimp; omega
      | some w => simp only [issued] at carried; dsimp [transcriptCost]; omega

theorem length_slice_cost (n : Nat) (qs : List Word) :
    (n + 1) * (qs.filter (fun w => w.length == n)).length ≤ transcriptCost qs := by
  induction qs with
  | nil => simp [transcriptCost]
  | cons w ws ih =>
    cases width : (w.length == n) with
    | false => simp only [List.filter_cons, width, Bool.false_eq_true, if_false, transcriptCost]; omega
    | true =>
      have eqn := of_decide_eq_true (show decide (w.length = n) = true from width)
      simp only [List.filter_cons, width, if_true, List.length_cons, Nat.mul_succ, transcriptCost]
      omega

theorem paid_queries {s : Nat} (O : Word → Bool) (p : OTMProgram s)
    (start : Fin s) (input : Word) (fuel n : Nat) :
    let r := otmTrace O p fuel (otmInit start input)
    (n + 1) * (r.2.2.filter (fun w => w.length == n)).length ≤ r.2.1 := by
  exact Nat.le_trans (length_slice_cost n _) (by
    simpa only [otmInit, List.length_nil, Nat.zero_add] using transcript_cost_le O p fuel (otmInit start input))

/-- One fixed reader must decide existence of a marked n-bit word for every
Boolean oracle. Charge one tick per written bit and one per query. -/
theorem uniform_search_cost {s : Nat} (p : OTMProgram s) (start : Fin s) (x : Word)
    (fuel n : Nat) (verdict : Option (OTMConfig s) → Bool)
    (correct : ∀ O : Word → Bool,
      verdict (otmTrace O p fuel (otmInit start x)).1 = true ↔
        ∃ y : Word, y.length = n ∧ O y = true) :
    (n + 1) * 2^n ≤ (otmTrace (fun _ => false) p fuel (otmInit start x)).2.1 := by
  let zero : Word → Bool := fun _ => false
  let qs := (otmTrace zero p fuel (otmInit start x)).2.2
  let sameWidth := qs.filter (fun w => w.length == n)
  have cover : 2^n ≤ sameWidth.length := by
    apply Nat.le_of_not_gt
    intro small
    obtain ⟨y, _, hy, missing⟩ :=
      OmegaCodex.Computation.CostModelIndependence.firstUnqueried_some small
    let mark : Word → Bool := fun w => decide (w = y)
    have agree : ∀ q ∈ qs, zero q = mark q := by
      intro q hq
      have distinct : q ≠ y := by
        rintro rfl
        have present : q ∈ sameWidth := List.mem_filter.mpr ⟨hq, (show decide (q.length = n) = true from decide_eq_true hy)⟩
        rw [List.contains_iff_mem.mpr present] at missing
        exact Bool.noConfusion missing
      exact (decide_eq_false distinct).symm
    have same := otmTrace_agree zero mark p fuel (otmInit start x) agree
    have marked := (correct mark).2 ⟨y, hy, decide_eq_true rfl⟩
    rw [← same] at marked
    obtain ⟨_, _, impossible⟩ := (correct zero).1 marked
    exact Bool.noConfusion impossible
  exact Nat.le_trans (Nat.mul_le_mul_left (n+1) cover) (paid_queries zero p start x fuel n)

private def threeBitReader : OTMProgram 34 := fun q _ =>
  if active : q.val < 32 then
    let next : Fin 34 := ⟨q.val + 1, by omega⟩
    if q.val % 4 == 3 then some (.query 33 next)
    else some (.writeOracle next ((q.val / 4).testBit (2 - q.val % 4)))
  else none

theorem three_bit_schedule :
    let r := otmTrace (fun _ => false) threeBitReader 32 (otmInit 0 [])
    r.2.1 = 32 ∧ r.2.2 = wordsOfLen 3 ∧ r.1.map (fun z => z.q.val) = some 32 := by
  decide

theorem verifier_clock_arithmetic (m k : Nat) (nonempty : 1 ≤ m)
    (bound : k ≤ 3*m + 7 + 5*((m+1)*(m+1))) : k ≤ 10*(m+1)^2 := by
  have h := Nat.mul_le_mul_left (m+1) (show 2 ≤ m+1 by omega)
  rw [Nat.pow_two]
  omega

theorem empty_verifier_run (O : Word → Bool) :
    OTMRun O searchVerifier (otmInit 0 []) 1 ⟨1, none, [none], [], []⟩ [] :=
  .advance (qopt := none) rfl (.stop rfl)

/-- Strict bounds on materialized integer entries must include their endpoint. -/
theorem strict_entry_bits (b : Nat) :
    ¬ ((2 : Nat)^b < 2^b) ∧ (2 : Nat)^b < 2^(b+1) := by
  refine ⟨Nat.lt_irrefl _, ?_⟩
  rw [Nat.pow_succ]
  have h := Nat.two_pow_pos b
  omega

theorem default_zero_loses_completion :
    ¬ ∃ completed : Int → Bool, ∀ result : Option Int,
      completed (result.getD 0) = result.isSome := by
  rintro ⟨completed, h⟩
  have empty := h none
  have zero := h (some 0)
  change completed 0 = false at empty
  change completed 0 = true at zero
  exact Bool.noConfusion (empty.symm.trans zero)

/-- At each vertex the local table sees the bits on the two incident edges. -/
def triangleQueries : List (Fin 3 × Bool × Bool) :=
  [false, true].flatMap fun edge01 =>
    [false, true].flatMap fun edge02 =>
      [false, true].flatMap fun edge12 =>
        [(0, edge01, edge02), (1, edge01, edge12), (2, edge02, edge12)]

def triangleAddresses : List (Fin 3 × Bool × Bool) :=
  [0, 1, 2].flatMap fun vertex =>
    [false, true].flatMap fun x => [false, true].map fun y => (vertex, x, y)

/-- Each address is used once for each setting of the edge unseen by its vertex. -/
theorem triangle_query_charge (price : Fin 3 × Bool × Bool → Nat) :
    (triangleQueries.map price).sum = 2 * (triangleAddresses.map price).sum := by
  simp only [triangleQueries, triangleAddresses, List.flatMap_cons, List.flatMap_nil,
    List.cons_append, List.nil_append, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  omega

end ComputationReview.OracleCosts
