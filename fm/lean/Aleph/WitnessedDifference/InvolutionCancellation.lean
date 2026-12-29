/-!
# Sign-reversing involution cancellation: whole sum, survivors, countermodels

Source: PFP (github.com/dbccpage/proposal_fidelity_protocol_pfp) at revision
`8050c66900899771766f33e8f5fdd200b7dd9120`, paths
* `papers/pfp/002_pfp_signed_presentations_and_search_frontier/paper.md` (Section 5: the
  involution certificate and the +2, -1, -1 remark);
* `papers/pfp/001_pfp_discrete_cochain_retraction_and_toy_involutions/lean4/InvolutionLaws.lean`
  (`SymbolGame001.pair_cancellation`, one pair only) and
  `papers/pfp/001_pfp_discrete_cochain_retraction_and_toy_involutions/code/certificate_gate.py`
  (`verify_sign_free`, the four laws);
* `papers/pfp/011_recreated_demos_and_proposal_fidelity_evidence/docs/aggregate_recreated_run/original_recovery_v1/final_v4/source_files/research/mssn_sn_tower/demos/demo_2/meron_witness.py`
  (`verify_meron_witness`);
* `papers/pfp/011_recreated_demos_and_proposal_fidelity_evidence/docs/aggregate_recreated_run/execution_machinery_affected_v4/aggregate_recreations.py`
  (the p, n, s fixture in `debate`).
This module is a Lean 4.33 core-only reconstruction written from the statements, not a
copy: the carrier is an arbitrary duplicate-free list, the proofs are new.

Layer: formal distinction (a pairing certificate for a vanishing signed sum, with
countermodels). It is not a statement about any physical system, any search procedure or
any institution, and it is not an operational specification or a performed witnessing.

Content. With `sgn : Bool -> Int` reading `true` as +1 and `false` as -1, the contribution
of an element is `contrib sigma w x = sgn (sigma x) * w x`, and `sumL` is the sum over a
list.
* `sign_reversing_not_fixed` states that a sign-reversing map has no fixed point; this
  is derived, not assumed.
* `signed_sum_zero` states: for a duplicate-free list `L`, a map `I` that is closed on
  `L`, involutive on `L`, sign-reversing and weight-preserving on `L`, the signed sum over
  `L` is zero. The route is double counting; no permutation machinery is used.
* `signed_sum_survivors` states: for `L = P ++ S` with the hypotheses of the
  previous result on `P` and every survivor in `S` contributing `>= 0`, the total equals the
  survivor sum and is `>= 0`.
* `pairing_gate_sound` states that the decided Boolean gate `pairingOk` (duplicate-freeness
  and the four laws, all checked) implies the sum is zero; no further hypothesis.
  `gate_needs_nodup_check` shows the laws-only check `pairingLawsOk` accepts a list with
  a duplicate and sum 1.
* Fixtures: `pns_verified` (p = +1, n = -1, s = +2, swap of p and n: gate accepts the
  paired part, survivor s, total 2), `pns_identity_refused` (the identity pairing fails
  the gate), `two_minus_one_minus_one_sum` and `two_minus_one_minus_one_no_pairing`
  (total 0, yet none of the 27 self-maps of three elements is involutive, sign-reversing
  and weight-preserving), and `two_minus_one_minus_one_no_partial_certificate` (no
  subset with the four laws on it and nonnegative contributions off it, for any self-map:
  the Section 5 point that a nonnegative total is weaker than a certificate).

DAG layer string: `4_LOCAL_GLOBAL_AND_L1_GEOMETRY`, the layer of the parent DER-91; the
module's own layer is the formal distinction stated above.

Admissions, by name:
* `S0_lean_core_host`: Lean 4.33 core as host logic.
* Chosen carrier: an arbitrary `List X` with `DecidableEq X`, assumed duplicate-free;
  the three-element fixture uses `Fin 3`.
* Sign set by construction: a `Bool`, read as +1 or -1 by `sgn`.
* Pairing map supplied: the involution `I` and the survivor list are inputs, not found.
* Weights are `Int` (the legacy gate stores signed rationals, the sign carried by the weight and compared by absolute value; here sign and weight are separate); rational
  data would be carried on `Int` after clearing denominators, and no real-valued version
  is claimed.

Restated.
* The legacy lists four laws: involutive, fixed-point-free, sign-reversing,
  weight-preserving. With a two-valued sign, sign reversal already gives
  fixed-point-freeness (`sign_reversing_not_fixed`), so fixed-point-freeness is not a
  hypothesis of `signed_sum_zero`; an unused hypothesis would be vacuous.
* The legacy `pair_cancellation` is one pair; `signed_sum_zero` is the whole sum.
* Weights are `Int`, a generalisation of the legacy `Nat` weights.
* The legacy partial statement declares survivors outside the paired set; the sum
  identity here does not need disjointness, so it is not a hypothesis. (If a survivor
  also lay in `P` it would be counted twice; the list is `P ++ S`.)
* The legacy gate is a Python check on floats or rationals; `pairingOk` is a decided
  Boolean check on `Int` data with the soundness theorem `pairing_gate_sound`; it also
  decides duplicate-freeness, which the legacy gate has no counterpart for.

Left out: the Python gate code itself; the legacy `negative_coverage` check (every negative weight is paired), which corresponds to the survivor hypothesis `hsurv` of `signed_sum_survivors` and is not a separate Boolean here; the search-frontier text of the paper; rational
(non-scaled) weights; finding an involution (it is supplied); any reading of the numbers.

Negative fixtures (all decided). Each hypothesis of `signed_sum_zero` is needed:
`needs_closed` (not closed: sum 1), `needs_weight` (not weight-preserving: sum -1),
`needs_sign_reversal` (both signs equal: sum 2; each of these states all other
hypotheses), `needs_nodup` (list with a duplicate:
sum 1), `needs_involutive` (a map that is closed, sign-reversing and weight-preserving
but not involutive: sum -1). `survivors_need_nonneg` shows the nonnegativity of
survivors is needed for the conclusion `0 <= total`.

Minima and bounds: none is claimed. (`signed_sum_survivors` gives a lower bound `0` on a
total; its task is the signed sum over the list `P ++ S`, its comparison class is the
lists whose paired part satisfies the four laws and whose survivors contribute
`>= 0`, and its cost measure is none: it is an inequality, not a minimum.)
-/

namespace WitnessedDifference.InvolutionCancellation

/-- Bool sign read as +1 / -1. -/
def sgn : Bool → Int
  | true => 1
  | false => -1

/-- Contribution of an element: sign times weight. -/
def contrib {X : Type} (sigma : X → Bool) (w : X → Int) (x : X) : Int :=
  sgn (sigma x) * w x

/-- Sum of a function over a list. -/
def sumL {X : Type} (f : X → Int) : List X → Int
  | [] => 0
  | x :: xs => f x + sumL f xs

/-- Decided check of closure, involution, sign reversal and weight preservation
on a list (no duplicate check). -/
def pairingLawsOk {X : Type} [DecidableEq X] (sigma : X → Bool) (w : X → Int) (I : X → X)
    (L : List X) : Bool :=
  L.all (fun x => decide (I x ∈ L) && decide (I (I x) = x) &&
    decide (sigma (I x) ≠ sigma x) && decide (w (I x) = w x))

/-- The gate: the list is duplicate-free and the four laws hold on it. -/
def pairingOk {X : Type} [DecidableEq X] (sigma : X → Bool) (w : X → Int) (I : X → X)
    (L : List X) : Bool :=
  decide L.Nodup && pairingLawsOk sigma w I L

theorem sumL_append {X : Type} (f : X → Int) (A B : List X) :
    sumL f (A ++ B) = sumL f A + sumL f B := by
  induction A with
  | nil => simp [sumL]
  | cons a as ih => simp only [List.cons_append, sumL, ih]; omega

theorem sumL_congr {X : Type} (f g : X → Int) (L : List X)
    (h : ∀ x, x ∈ L → f x = g x) : sumL f L = sumL g L := by
  induction L with
  | nil => rfl
  | cons a as ih =>
    simp only [sumL]
    have h1 : f a = g a := h a (List.mem_cons_self ..)
    have h2 : sumL f as = sumL g as :=
      ih (fun x hx => h x (List.mem_cons_of_mem _ hx))
    omega

theorem sumL_neg {X : Type} (f : X → Int) (L : List X) :
    sumL (fun x => - f x) L = - sumL f L := by
  induction L with
  | nil => rfl
  | cons a as ih => simp only [sumL, ih]; omega

theorem sumL_zero {X : Type} (L : List X) : sumL (fun _ : X => (0 : Int)) L = 0 := by
  induction L with
  | nil => rfl
  | cons a as ih => simp only [sumL, ih]; omega

theorem sumL_swap {X : Type} (h : X → X → Int) (L M : List X) :
    sumL (fun x => sumL (fun y => h x y) M) L
      = sumL (fun y => sumL (fun x => h x y) L) M := by
  induction L with
  | nil =>
    simp only [sumL]
    exact (sumL_zero M).symm
  | cons a as ih =>
    have key : ∀ M' : List X, sumL (fun y => h a y + sumL (fun x => h x y) as) M'
        = sumL (fun y => h a y) M' + sumL (fun y => sumL (fun x => h x y) as) M' := by
      intro M'; induction M' with
      | nil => rfl
      | cons b bs ih2 => simp only [sumL, ih2]; omega
    simp only [sumL]
    rw [ih, ← key M]

theorem sumL_nonneg {X : Type} (f : X → Int) (L : List X)
    (h : ∀ x, x ∈ L → 0 ≤ f x) : 0 ≤ sumL f L := by
  induction L with
  | nil => exact Int.le_refl 0
  | cons a as ih =>
    simp only [sumL]
    have h1 : 0 ≤ f a := h a (List.mem_cons_self ..)
    have h2 : 0 ≤ sumL f as := ih (fun x hx => h x (List.mem_cons_of_mem _ hx))
    omega

/-- Picking one member out of a duplicate-free list. -/
theorem sumL_pick {X : Type} [DecidableEq X] (f : X → Int) (a : X) (L : List X)
    (hn : L.Nodup) (ha : a ∈ L) :
    sumL (fun y => if y = a then f y else 0) L = f a := by
  induction L with
  | nil => exact absurd ha (List.not_mem_nil)
  | cons x xs ih =>
    have hn' := List.nodup_cons.mp hn
    simp only [sumL]
    if hxa : x = a then
      have hzero : sumL (fun y => if y = a then f y else 0) xs = 0 := by
        have : ∀ y, y ∈ xs → (if y = a then f y else 0) = 0 := by
          intro y hy
          if hya : y = a then
            exact absurd (hxa ▸ hya ▸ hy) hn'.1
          else simp [hya]
        rw [sumL_congr _ (fun _ => 0) xs this]
        exact sumL_zero xs
      rw [hzero]
      simp [hxa]
    else
      have hmem : a ∈ xs := by
        cases List.mem_cons.mp ha with
        | inl h => exact absurd h.symm hxa
        | inr h => exact h
      have := ih hn'.2 hmem
      simp only [hxa, if_false]
      omega

theorem sgn_not (b : Bool) : sgn (!b) = - sgn b := by
  cases b <;> rfl

/-- With a two-valued sign, a sign-reversing map has no fixed point. -/
theorem sign_reversing_not_fixed {X : Type} (sigma : X → Bool) (I : X → X) (x : X)
    (h : sigma (I x) = !sigma x) : I x ≠ x := by
  intro hx
  rw [hx] at h
  cases hs : sigma x <;> rw [hs] at h <;> exact Bool.noConfusion h

/-- Whole-sum cancellation by a sign-reversing, weight-preserving involution. -/
theorem signed_sum_zero {X : Type} [DecidableEq X] (sigma : X → Bool) (w : X → Int)
    (I : X → X) (L : List X) (hn : L.Nodup)
    (hc : ∀ x, x ∈ L → I x ∈ L)
    (hi : ∀ x, x ∈ L → I (I x) = x)
    (hs : ∀ x, x ∈ L → sigma (I x) = !sigma x)
    (hw : ∀ x, x ∈ L → w (I x) = w x) :
    sumL (contrib sigma w) L = 0 := by
  have hneg : ∀ x, x ∈ L → contrib sigma w (I x) = - contrib sigma w x := by
    intro x hx
    unfold contrib
    rw [hs x hx, hw x hx, sgn_not, Int.neg_mul]
  have hT1 : sumL (fun x => sumL (fun y => if y = I x then contrib sigma w y else 0) L) L
      = - sumL (contrib sigma w) L := by
    have e1 : sumL (fun x => sumL (fun y => if y = I x then contrib sigma w y else 0) L) L
        = sumL (fun x => - contrib sigma w x) L := by
      apply sumL_congr
      intro x hx
      rw [sumL_pick (contrib sigma w) (I x) L hn (hc x hx)]
      exact hneg x hx
    rw [e1, sumL_neg]
  have hT2 : sumL (fun x => sumL (fun y => if y = I x then contrib sigma w y else 0) L) L
      = sumL (contrib sigma w) L := by
    rw [sumL_swap]
    apply sumL_congr
    intro y hy
    have e2 : sumL (fun x => if y = I x then contrib sigma w y else 0) L
        = sumL (fun x => if x = I y then contrib sigma w y else 0) L := by
      apply sumL_congr
      intro x hx
      have iff1 : (y = I x) ↔ (x = I y) := by
        constructor
        · intro h; rw [h]; exact (hi x hx).symm
        · intro h; rw [h]; exact (hi y hy).symm
      by_cases hh : y = I x
      · rw [if_pos hh, if_pos (iff1.mp hh)]
      · rw [if_neg hh, if_neg (fun h => hh (iff1.mpr h))]
    rw [e2]
    exact sumL_pick (fun _ => contrib sigma w y) (I y) L hn (hc y hy)
  omega

/-- Paired part cancels; survivors contribute their own sum, which is nonnegative. -/
theorem signed_sum_survivors {X : Type} [DecidableEq X] (sigma : X → Bool) (w : X → Int)
    (I : X → X) (P S : List X) (hn : P.Nodup)
    (hc : ∀ x, x ∈ P → I x ∈ P)
    (hi : ∀ x, x ∈ P → I (I x) = x)
    (hs : ∀ x, x ∈ P → sigma (I x) = !sigma x)
    (hw : ∀ x, x ∈ P → w (I x) = w x)
    (hsurv : ∀ x, x ∈ S → 0 ≤ contrib sigma w x) :
    sumL (contrib sigma w) (P ++ S) = sumL (contrib sigma w) S
      ∧ 0 ≤ sumL (contrib sigma w) (P ++ S) := by
  have h0 := signed_sum_zero sigma w I P hn hc hi hs hw
  have heq : sumL (contrib sigma w) (P ++ S) = sumL (contrib sigma w) S := by
    rw [sumL_append, h0]; omega
  exact ⟨heq, by rw [heq]; exact sumL_nonneg _ S hsurv⟩

/-- The gate alone (duplicate-freeness and the four laws, all decided) implies the signed
sum over the list is zero. -/
theorem pairing_gate_sound {X : Type} [DecidableEq X] (sigma : X → Bool) (w : X → Int)
    (I : X → X) (L : List X) (hg : pairingOk sigma w I L = true) :
    sumL (contrib sigma w) L = 0 := by
  unfold pairingOk at hg
  rw [Bool.and_eq_true, decide_eq_true_eq] at hg
  have hn : L.Nodup := hg.1
  have hall := List.all_eq_true.mp hg.2
  have h4 : ∀ x, x ∈ L → I x ∈ L ∧ I (I x) = x ∧ sigma (I x) ≠ sigma x ∧ w (I x) = w x := by
    intro x hx
    have := hall x hx
    simp only [Bool.and_eq_true, decide_eq_true_eq] at this
    exact ⟨this.1.1.1, this.1.1.2, this.1.2, this.2⟩
  apply signed_sum_zero sigma w I L hn
  · exact fun x hx => (h4 x hx).1
  · exact fun x hx => (h4 x hx).2.1
  · intro x hx
    have h := (h4 x hx).2.2.1
    cases h1 : sigma (I x) <;> cases h2 : sigma x <;> simp_all
  · exact fun x hx => (h4 x hx).2.2.2

/-! ### Fixtures on `Nat` -/

/-- p = 0, n = 1, s = 2; signs +, -, +; weights 1, 1, 2. -/
def pnsSign : Nat → Bool
  | 1 => false
  | _ => true

def pnsWeight : Nat → Int
  | 2 => 2
  | _ => 1

/-- Swap of p and n. -/
def pnsSwap : Nat → Nat
  | 0 => 1
  | 1 => 0
  | k => k

/-- p, n, s with the swap of p and n verified on the paired part, survivor s, total 2. -/
theorem pns_verified :
    pairingOk pnsSign pnsWeight pnsSwap [0, 1] = true
    ∧ sumL (contrib pnsSign pnsWeight) [0, 1] = 0
    ∧ sumL (contrib pnsSign pnsWeight) [2] = 2
    ∧ sumL (contrib pnsSign pnsWeight) ([0, 1] ++ [2]) = 2 := by
  decide

/-- The identity pairing is refused by the gate: it is not sign-reversing. -/
theorem pns_identity_refused :
    pairingOk pnsSign pnsWeight (fun x => x) [0, 1] = false := by
  decide

/-- The p, n, s fixture as an instance of the survivor theorem. -/
theorem pns_survivors :
    sumL (contrib pnsSign pnsWeight) ([0, 1] ++ [2]) = sumL (contrib pnsSign pnsWeight) [2]
      ∧ 0 ≤ sumL (contrib pnsSign pnsWeight) ([0, 1] ++ [2]) := by
  apply signed_sum_survivors pnsSign pnsWeight pnsSwap [0, 1] [2]
  · decide
  · decide
  · decide
  · decide
  · decide
  · decide

/-- Alternate signs for countermodels: 0 plus, 1 minus. -/
def altSign : Nat → Bool
  | 0 => true
  | _ => false

def swap01 : Nat → Nat
  | 0 => 1
  | 1 => 0
  | k => k

def unitW : Nat → Int := fun _ => 1

/-- Not closed on the list: `I 0 = 1` lies outside `[0]`; sum is 1. -/
theorem needs_closed :
    [0].Nodup ∧ (∀ x, x ∈ [0] → swap01 (swap01 x) = x)
    ∧ (∀ x, x ∈ [0] → altSign (swap01 x) = !altSign x)
    ∧ (∀ x, x ∈ [0] → unitW (swap01 x) = unitW x)
    ∧ ¬ (∀ x, x ∈ [0] → swap01 x ∈ [0])
    ∧ sumL (contrib altSign unitW) [0] = 1 := by
  decide

def skewW : Nat → Int
  | 0 => 1
  | _ => 2

/-- Not weight-preserving, all other hypotheses hold: sum is -1. -/
theorem needs_weight :
    [0, 1].Nodup ∧ (∀ x, x ∈ [0, 1] → swap01 x ∈ [0, 1])
    ∧ (∀ x, x ∈ [0, 1] → swap01 (swap01 x) = x)
    ∧ (∀ x, x ∈ [0, 1] → altSign (swap01 x) = !altSign x)
    ∧ ¬ (∀ x, x ∈ [0, 1] → skewW (swap01 x) = skewW x)
    ∧ sumL (contrib altSign skewW) [0, 1] = -1 := by
  decide

def allPlus : Nat → Bool := fun _ => true

/-- Not sign-reversing, all other hypotheses hold: sum is 2. -/
theorem needs_sign_reversal :
    [0, 1].Nodup ∧ (∀ x, x ∈ [0, 1] → swap01 x ∈ [0, 1])
    ∧ (∀ x, x ∈ [0, 1] → swap01 (swap01 x) = x)
    ∧ (∀ x, x ∈ [0, 1] → unitW (swap01 x) = unitW x)
    ∧ ¬ (∀ x, x ∈ [0, 1] → allPlus (swap01 x) = !allPlus x)
    ∧ sumL (contrib allPlus unitW) [0, 1] = 2 := by
  decide

/-- A list with a duplicate: every other hypothesis holds, the sum is 1. -/
theorem needs_nodup :
    ¬ [0, 1, 0].Nodup
    ∧ (∀ x, x ∈ [0, 1, 0] → swap01 x ∈ [0, 1, 0])
    ∧ (∀ x, x ∈ [0, 1, 0] → swap01 (swap01 x) = x)
    ∧ (∀ x, x ∈ [0, 1, 0] → altSign (swap01 x) = !altSign x)
    ∧ (∀ x, x ∈ [0, 1, 0] → unitW (swap01 x) = unitW x)
    ∧ sumL (contrib altSign unitW) [0, 1, 0] = 1 := by
  decide

def tri : Nat → Nat
  | 0 => 1
  | _ => 0

def triSign : Nat → Bool
  | 0 => true
  | _ => false

/-- A map that is closed, sign-reversing and weight-preserving but not involutive:
`tri 2 = 0` and `tri 0 = 1`. The sum is -1. -/
theorem needs_involutive :
    [0, 1, 2].Nodup ∧
    (∀ x, x ∈ [0, 1, 2] → tri x ∈ [0, 1, 2])
    ∧ (∀ x, x ∈ [0, 1, 2] → triSign (tri x) = !triSign x)
    ∧ (∀ x, x ∈ [0, 1, 2] → unitW (tri x) = unitW x)
    ∧ ¬ (∀ x, x ∈ [0, 1, 2] → tri (tri x) = x)
    ∧ sumL (contrib triSign unitW) [0, 1, 2] = -1 := by
  decide

/-- Nonnegative survivors are needed for `0 <= total`: the paired part satisfies every law,
the survivor 1 contributes -1, and the total is negative. -/
theorem survivors_need_nonneg :
    [0, 1].Nodup ∧ (∀ x, x ∈ [0, 1] → swap01 x ∈ [0, 1])
    ∧ (∀ x, x ∈ [0, 1] → swap01 (swap01 x) = x)
    ∧ (∀ x, x ∈ [0, 1] → altSign (swap01 x) = !altSign x)
    ∧ (∀ x, x ∈ [0, 1] → unitW (swap01 x) = unitW x)
    ∧ ¬ (∀ x, x ∈ [1] → 0 ≤ contrib altSign unitW x)
    ∧ sumL (contrib altSign unitW) ([0, 1] ++ [1]) < 0 := by
  decide

/-- The laws-only check accepts a list with a duplicate whose sum is 1; the full gate
refuses it. This is why the gate decides duplicate-freeness. -/
theorem gate_needs_nodup_check :
    pairingLawsOk altSign unitW swap01 [0, 1, 0] = true
    ∧ pairingOk altSign unitW swap01 [0, 1, 0] = false
    ∧ sumL (contrib altSign unitW) [0, 1, 0] = 1 := by
  decide

/-! ### The (+2, -1, -1) countermodel on `Fin 3` -/

def tmSign : Fin 3 → Bool
  | 0 => true
  | _ => false

def tmWeight : Fin 3 → Int
  | 0 => 2
  | _ => 1

/-- A self-map of `Fin 3` given by its three values. -/
def img (a b c : Fin 3) : Fin 3 → Fin 3
  | 0 => a
  | 1 => b
  | 2 => c

/-- Total is zero for the contributions +2, -1, -1. -/
theorem two_minus_one_minus_one_sum :
    sumL (contrib tmSign tmWeight) [0, 1, 2] = 0 := by
  decide

/-- Zero total does not need a pairing: none of the 27 self-maps is involutive,
sign-reversing and weight-preserving. -/
theorem two_minus_one_minus_one_no_pairing :
    ∀ a b c : Fin 3, ¬ ((∀ x : Fin 3, img a b c (img a b c x) = x)
      ∧ (∀ x : Fin 3, tmSign (img a b c x) = !tmSign x)
      ∧ (∀ x : Fin 3, tmWeight (img a b c x) = tmWeight x)) := by
  decide

/-- Membership bits for a subset of `Fin 3`. -/
def inP (p0 p1 p2 : Bool) : Fin 3 → Bool
  | 0 => p0
  | 1 => p1
  | 2 => p2

/-- No partial certificate for +2, -1, -1: for every self-map and every subset P, the four
laws on P together with nonnegative contributions off P fail. The total is 0, so a
nonnegative total needs no certificate, but a certificate with nonnegative survivors does
not exist. -/
theorem two_minus_one_minus_one_no_partial_certificate :
    ∀ a b c : Fin 3, ∀ p0 p1 p2 : Bool, ¬ (
      (∀ x : Fin 3, inP p0 p1 p2 x = true → inP p0 p1 p2 (img a b c x) = true)
      ∧ (∀ x : Fin 3, inP p0 p1 p2 x = true → img a b c (img a b c x) = x)
      ∧ (∀ x : Fin 3, inP p0 p1 p2 x = true → tmSign (img a b c x) = !tmSign x)
      ∧ (∀ x : Fin 3, inP p0 p1 p2 x = true → tmWeight (img a b c x) = tmWeight x)
      ∧ (∀ x : Fin 3, inP p0 p1 p2 x = false → 0 ≤ contrib tmSign tmWeight x)) := by
  decide

end WitnessedDifference.InvolutionCancellation
