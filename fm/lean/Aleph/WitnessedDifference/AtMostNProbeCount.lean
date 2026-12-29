import WitnessedDifference.ProbeAcquisition
import Aleph.«1.1.0.0.172.TranscriptEvaluatorConverse»

/-!
# AtMostNProbeCount: Constructive Discharge of `OWE-19` (`DER-14850`)

Layer: operational specification (`cappedProbeProto`, `cappedEval`, `promiseCompleteTr`) with a
matching structural obstruction (`at_most_n_lower_bound`, `exactly_n_lower_bound_lt`) on the
`ProbeAcquisition` (`DER-122`) and `FamilyKnowledge` (`DER-101`) carriers.

Context (`R4`, Stage 9 Problem 1, retiring `OWE-19` `at_most_n_probe_count_terms` as
`DISCHARGED_BY DER-14850` with `holds_on: ["S0_lean_core_host"]`):
1. **Promised Class-Count Bound (`atMostNBound`, `AtMostClasses`, `ExactlyClasses`):**
   Formalizes `AtMostClasses N n p` (`∃ rep : List Nat, rep.length ≤ N ∧ ∀ x < n, p x ∈ rep`),
   establishes its equivalence `atMostClasses_iff_information_le` with `FamilyKnowledge.information
   (List.range n) [p] ≤ N`, and defines `atMostNBound N n := N * (N - 1) / 2 + (n - N) * (N - 1)`.
2. **Sufficiency (`cappedProbeProto`, `cappedEval`, `at_most_n_upper_bound`):**
   Constructs the adaptive protocol `cappedProbeProto N n` that discovers up to `N` distinct
   class representatives (`1 + ... + (r - 1)` probes across `r ≤ N` classes) and tests each
   subsequent datum against at most `N - 1` representatives (assigning a datum that mismatches
   the first `N - 1` distinct representatives directly to the `N`-th representative via
   `promiseCompleteTr` and `TranscriptEvaluatorConverse.closureEval`). Every `p` with
   `AtMostClasses N n p` (`1 ≤ N ≤ n`) is sharply acquired in at most `atMostNBound N n` probes.
3. **Matching Adaptive Lower Bound (`at_most_n_lower_bound`, `exactly_n_lower_bound_lt`):**
   For every `1 ≤ N ≤ n`, every adaptive protocol `pol : Proto`, every evaluator rule
   `rl : Tr → Eval`, and every budget `k < atMostNBound N n`, an adaptive `N`-coloring adversary
   produces a transcript consistent with two actors in `AtMostClasses N n` (and in
   `ExactlyClasses N n` whenever `N < n`) that disagree on some pair in `0..n-1`.
   The lower bound uses constructive Chartrand-Geller pairwise-component counting via
   `TranscriptEvaluatorConverse.cls`: any `N`-colorable graph on `n` vertices with strictly
   fewer than `atMostNBound N n` links leaves some pair of color classes disconnected across
   their union, allowing a component color exchange (and class-size-two split when `N < n`).
4. **Sharpness Controls and `N = 1..4, n = N..6` Censuses (`closureEval_insufficient_at_n3_N2`,
   `capped_proto_18_cell_census`):**
   Shows why promise-blind `closureEval` cannot meet `atMostNBound 2 3 = 2` on `0..2`, and
   checks all `18` cells `(N, n)` (`1 ≤ N ≤ 4, N ≤ n ≤ 6`) across all canonical partitions.

Terms used: `S0_lean_core_host`.
-/

set_option autoImplicit false

namespace WitnessedDifference.AtMostNProbeCount

open WitnessedDifference.ProbeAcquisition
open WitnessedDifference.TranscriptEvaluatorConverse
open WitnessedDifference.FamilyKnowledge

/-! ## 1. Promised Class Counts and `AtMostClasses` Equivalence -/

/-- Worst-case probe bound under an at-most-`N`-classes promise on `0..n-1`:
    `N * (N - 1) / 2 + (n - N) * (N - 1)`, matching `ProbeAcquisition.promisedCount n N`. -/
def atMostNBound (N n : Nat) : Nat :=
  N * (N - 1) / 2 + (n - N) * (N - 1)

theorem atMostNBound_eq_promisedCount (N n : Nat) :
    atMostNBound N n = promisedCount n N := rfl

/-- An actor `p` has at most `N` classes on `0..n-1`. -/
def AtMostClasses (N n : Nat) (p : Nat → Nat) : Prop :=
  ∃ rep : List Nat, rep.length ≤ N ∧ ∀ x, x < n → p x ∈ rep

/-- An actor `p` has exactly `N` classes on `0..n-1` (via `FamilyKnowledge.information`). -/
def ExactlyClasses (N n : Nat) (p : Nat → Nat) : Prop :=
  information (List.range n) [p] = N

/-- `AtMostClasses N n p` holds if and only if `FamilyKnowledge.information (List.range n) [p] ≤ N`. -/
theorem atMostClasses_iff_information_le (N n : Nat) (p : Nat → Nat) :
    AtMostClasses N n p ↔ information (List.range n) [p] ≤ N := by
  constructor
  · rintro ⟨rep, hlen, hmem⟩
    have hsub : dd ((List.range n).map (sig [p])) ⊆ rep.map (fun v => [v]) := by
      intro s hs
      have hs' := (mem_dd _ s).mp hs
      obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hs'
      have hpx := hmem x (List.mem_range.mp hx)
      exact List.mem_map.mpr ⟨p x, hpx, rfl⟩
    have hle := nodup_length_le (nodup_dd _) hsub
    rw [List.length_map] at hle
    exact Nat.le_trans hle hlen
  · intro hinf
    let dds := dd ((List.range n).map (sig [p]))
    refine ⟨dds.map (fun s => s.getD 0 0), ?_, ?_⟩
    · rw [List.length_map]
      exact hinf
    · intro x hx
      have hsig : [p x] ∈ (List.range n).map (sig [p]) :=
        List.mem_map.mpr ⟨x, List.mem_range.mpr hx, rfl⟩
      have hdd : [p x] ∈ dds := (mem_dd _ _).mpr hsig
      exact List.mem_map.mpr ⟨[p x], hdd, rfl⟩

theorem atMostClasses_of_exactlyClasses {N n : Nat} {p : Nat → Nat}
    (h : ExactlyClasses N n p) : AtMostClasses N n p :=
  (atMostClasses_iff_information_le N n p).mpr (Nat.le_of_eq h)

/-- Helper lookup: index of `v` in a list of values (returns `ls.length` if absent). -/
def findIdxNat : List Nat → Nat → Nat
  | [], _ => 0
  | a :: as, v => if v = a then 0 else 1 + findIdxNat as v

theorem findIdxNat_lt_of_mem {v : Nat} : ∀ {ls : List Nat}, v ∈ ls → findIdxNat ls v < ls.length
  | [], h => by cases h
  | a :: as, h => by
      unfold findIdxNat
      by_cases hva : v = a
      · rw [if_pos hva]; exact Nat.zero_lt_succ _
      · rw [if_neg hva]
        cases h with
        | head => exact absurd rfl hva
        | tail _ hmem =>
            have hlt := findIdxNat_lt_of_mem hmem
            simp only [List.length_cons]
            omega

theorem findIdxNat_inj {ls : List Nat} {u v : Nat} (hu : u ∈ ls) (hv : v ∈ ls)
    (heq : findIdxNat ls u = findIdxNat ls v) : u = v := by
  induction ls with
  | nil => cases hu
  | cons a as ih =>
      unfold findIdxNat at heq
      by_cases hua : u = a
      · rw [if_pos hua] at heq
        by_cases hva : v = a
        · exact hua.trans hva.symm
        · rw [if_neg hva] at heq
          omega
      · rw [if_neg hua] at heq
        by_cases hva : v = a
        · rw [if_pos hva] at heq
          omega
        · rw [if_neg hva] at heq
          have hu' : u ∈ as := by
            cases hu with
            | head => exact absurd rfl hua
            | tail _ h => exact h
          have hv' : v ∈ as := by
            cases hv with
            | head => exact absurd rfl hva
            | tail _ h => exact h
          exact ih hu' hv' (by omega)

/-- Any `p` with `AtMostClasses N n p` factors on `0..n-1` through a map into `0..N-1`. -/
theorem exists_bounded_coloring_of_atMostClasses {N n : Nat} {p : Nat → Nat}
    (hp : AtMostClasses N n p) :
    ∃ c : Nat → Nat, (∀ x, x < n → c x < N) ∧
      ∀ x, x < n → ∀ y, y < n → (c x = c y ↔ p x = p y) := by
  obtain ⟨rep, hlen, hmem⟩ := hp
  refine ⟨fun x => findIdxNat rep (p x), ?_, ?_⟩
  · intro x hx
    exact Nat.lt_of_lt_of_le (findIdxNat_lt_of_mem (hmem x hx)) hlen
  · intro x hx y hy
    constructor
    · intro hEq
      exact findIdxNat_inj (hmem x hx) (hmem y hy) hEq
    · intro hpEq
      dsimp only
      rw [hpEq]

/-- Any map `c : Nat → Nat` sending `0..n-1` into `0..N-1` satisfies `AtMostClasses N n c`. -/
theorem atMostClasses_of_bounded {N n : Nat} {c : Nat → Nat}
    (hc : ∀ x, x < n → c x < N) : AtMostClasses N n c :=
  ⟨List.range N, Nat.le_of_eq List.length_range, fun x hx => List.mem_range.mpr (hc x hx)⟩

/-! ## 2. Basic List and Arithmetic Helpers -/

theorem getD_mem_of_lt : ∀ (ls : List Nat) (i d : Nat), i < ls.length → ls.getD i d ∈ ls
  | [], _, _, h => absurd h (Nat.not_lt_zero _)
  | _ :: _, 0, _, _ => List.Mem.head _
  | _ :: xs, i + 1, d, h =>
      List.Mem.tail _ (getD_mem_of_lt xs i d (Nat.lt_of_succ_lt_succ h))

theorem getD_append_left : ∀ (ls ex : List Nat) (i d : Nat),
    i < ls.length → (ls ++ ex).getD i d = ls.getD i d
  | [], _, _, _, h => absurd h (Nat.not_lt_zero _)
  | _ :: _, _, 0, _, _ => rfl
  | _ :: xs, ex, i + 1, d, h => getD_append_left xs ex i d (Nat.lt_of_succ_lt_succ h)

theorem getD_append_singleton_eq (ls : List Nat) (x d : Nat) :
    (ls ++ [x]).getD ls.length d = x := by
  induction ls with
  | nil => rfl
  | cons _ xs ih => exact ih

theorem nodup_map_range {α : Type} (k : Nat) (f : Nat → α)
    (hdist : ∀ i j, i < j → j < k → f i ≠ f j) : ((List.range k).map f).Nodup := by
  induction k with
  | zero => exact List.nodup_nil
  | succ m ih =>
      rw [List.range_succ, List.map_append, List.map_singleton, List.nodup_append]
      refine ⟨ih (fun i j hij hjm => hdist i j hij (Nat.lt_succ_of_lt hjm)),
        List.pairwise_singleton _ _, ?_⟩
      intro x hx y hy
      rw [List.mem_singleton.mp hy]
      obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hx
      exact hdist i m (List.mem_range.mp hi) (Nat.lt_succ_self m)

theorem two_mul_choose2 (k : Nat) : 2 * (k * (k - 1) / 2) = k * (k - 1) := by
  induction k with
  | zero => rfl
  | succ m ih =>
      cases m with
      | zero => rfl
      | succ j =>
          have h1 : (j + 1 + 1) * (j + 1) = j * (j + 1) + 2 * (j + 1) := by
            simp only [Nat.add_mul, Nat.mul_add, Nat.mul_one, Nat.one_mul]
            omega
          have h2 : j * (j + 1) = (j + 1) * j := Nat.mul_comm _ _
          simp only [Nat.add_sub_cancel] at ih ⊢
          rw [h1, h2]
          omega

theorem choose2_succ (r : Nat) :
    r * (r - 1) / 2 + r = (r + 1) * r / 2 := by
  have h1 := two_mul_choose2 r
  have h2 := two_mul_choose2 (r + 1)
  simp only [Nat.add_sub_cancel] at h2
  have h3 : (r + 1) * r = r * (r - 1) + 2 * r := by
    cases r with
    | zero => rfl
    | succ k =>
        simp only [Nat.add_sub_cancel, Nat.add_mul, Nat.mul_add, Nat.mul_one, Nat.one_mul]
        omega
  omega

/-- Monotonicity of `r * (r - 1) / 2 + (n - r) * r` for `1 ≤ r ≤ N - 1` when `N ≤ n`. -/
theorem subBound_mono_le {r N n : Nat} (hr : 1 ≤ r) (hrN : r + 1 ≤ N) (hNn : N ≤ n) :
    r * (r - 1) / 2 + (n - r) * r ≤ atMostNBound N n := by
  have hstep : ∀ d r, 1 ≤ r → r + 1 ≤ N → (N - 1) - r = d →
      r * (r - 1) / 2 + (n - r) * r ≤
        (N - 1) * (N - 2) / 2 + (n - (N - 1)) * (N - 1) := by
    intro d
    induction d with
    | zero =>
        intro r hr hrN hd
        have heq : r = N - 1 := by omega
        subst heq
        have hsub : N - 1 - 1 = N - 2 := by omega
        rw [hsub]
        exact Nat.le_refl _
    | succ d ih =>
        intro r hr hrN hd
        have hr1 : r + 1 + 1 ≤ N := by omega
        have hrec := ih (r + 1) (by omega) hr1 (by omega)
        simp only [Nat.add_sub_cancel] at hrec
        apply Nat.le_trans _ hrec
        have hrk : r + 1 ≤ n := by omega
        have h1 := choose2_succ r
        have h2 : (n - r) * r ≤ r + (n - (r + 1)) * (r + 1) := by
          have hsub : n - r = (n - (r + 1)) + 1 := by omega
          rw [hsub, Nat.add_mul, Nat.one_mul, Nat.mul_add, Nat.mul_one]
          omega
        omega
  have hmain := hstep ((N - 1) - r) r hr hrN rfl
  have h2a := two_mul_choose2 N
  have h2b := two_mul_choose2 (N - 1)
  have hsub2 : N - 1 - 1 = N - 2 := by omega
  rw [hsub2] at h2b
  have hN1 : 1 ≤ N := by omega
  have hprod : N * (N - 1) = (N - 1) * (N - 2) + 2 * (N - 1) := by
    cases N with
    | zero => cases hN1
    | succ m =>
        cases m with
        | zero => rfl
        | succ j =>
            simp only [Nat.add_sub_cancel]
            have : j + 1 + 1 - 2 = j := by omega
            rw [this]
            simp only [Nat.add_mul, Nat.mul_add, Nat.mul_one, Nat.one_mul]
            omega
  have hlast : (N - 1) * (N - 2) / 2 + (n - (N - 1)) * (N - 1) = atMostNBound N n := by
    unfold atMostNBound
    have hsub3 : n - (N - 1) = (n - N) + 1 := by omega
    rw [hsub3, Nat.add_mul, Nat.one_mul]
    omega
  exact Nat.le_trans hmain (Nat.le_of_eq hlast)

/-! ## 3. Constructive Adaptive Protocol `cappedProbeProto` and Sufficiency -/

/-- Internal deterministic state reconstructed by folding the probe transcript `T`. -/
structure ProbeState where
  curX : Nat
  repIdx : Nat
  reps : List Nat
  repMap : Nat → Nat

/-- Initial state before any probes: if `N ≤ 1` or `n ≤ 1`, immediately stops with `[0]`. -/
def initProbeState (N n : Nat) : ProbeState :=
  { curX := if N ≤ 1 ∨ n ≤ 1 then n else 1
    repIdx := 0
    reps := [0]
    repMap := fun _ => 0 }

/-- Maximum number of probes against known representatives for the current datum. -/
def probeLimit (N : Nat) (reps : List Nat) : Nat :=
  if reps.length < N then reps.length else N - 1

/-- State transition after receiving one probe entry `(u, v, b)`. -/
def stepProbeState (N : Nat) (st : ProbeState) (e : Nat × Nat × Bool) : ProbeState :=
  if e.2.2 then
    { curX := st.curX + 1
      repIdx := 0
      reps := st.reps
      repMap := fun z => if z = st.curX then e.1 else st.repMap z }
  else
    let lim := probeLimit N st.reps
    if st.repIdx + 1 < lim then
      { st with repIdx := st.repIdx + 1 }
    else if st.reps.length < N then
      { curX := st.curX + 1
        repIdx := 0
        reps := st.reps ++ [st.curX]
        repMap := fun z => if z = st.curX then st.curX else st.repMap z }
    else
      let lastRep := st.reps.getD (N - 1) 0
      { curX := st.curX + 1
        repIdx := 0
        reps := st.reps
        repMap := fun z => if z = st.curX then lastRep else st.repMap z }

/-- Reconstruct the current `ProbeState` from a transcript `T`. -/
def runState (N n : Nat) (T : Tr) : ProbeState :=
  T.foldl (stepProbeState N) (initProbeState N n)

/-- Augment transcript `T` with all forced `N`-th-class merges deduced under the promise. -/
def promiseCompleteTrAux (N n : Nat) (T : Tr) : ProbeState × Tr :=
  T.foldl (fun (acc : ProbeState × Tr) e =>
    let st := acc.1
    let tr := acc.2
    let tr' :=
      if e.2.2 then
        (e.1, st.curX, true) :: tr
      else
        let lim := probeLimit N st.reps
        if st.repIdx + 1 < lim then tr
        else if st.reps.length < N then tr
        else
          let lastRep := st.reps.getD (N - 1) 0
          (lastRep, st.curX, true) :: tr
    (stepProbeState N st e, tr')) (initProbeState N n, [])

/-- Promise-completed transcript whose `TranscriptEvaluatorConverse.cls` matches `repMap`. -/
def promiseCompleteTr (N n : Nat) (T : Tr) : Tr :=
  if N ≤ 1 then (List.range n).map (fun x => (0, x, true))
  else (promiseCompleteTrAux N n T).2

/-- Constructive adaptive equality-probe protocol under an at-most-`N`-classes promise. -/
def cappedProbeProto (N n : Nat) : Proto := fun T =>
  let st := runState N n T
  if st.curX < n ∧ st.repIdx < probeLimit N st.reps then
    some (st.reps.getD st.repIdx 0, st.curX)
  else
    none

/-- Promise-aware closure evaluator routing through `TranscriptEvaluatorConverse.closureEval`. -/
def cappedEval (N n : Nat) (T : Tr) : Eval :=
  closureEval (promiseCompleteTr N n T)

theorem runState_append (N n : Nat) (T : Tr) (e : Nat × Nat × Bool) :
    runState N n (T ++ [e]) = stepProbeState N (runState N n T) e := by
  unfold runState
  rw [List.foldl_append]
  rfl

theorem promiseCompleteTrAux_append (N n : Nat) (T : Tr) (e : Nat × Nat × Bool) :
    promiseCompleteTrAux N n (T ++ [e]) =
      let acc := promiseCompleteTrAux N n T
      let st := acc.1
      let tr := acc.2
      let tr' :=
        if e.2.2 then (e.1, st.curX, true) :: tr
        else
          let lim := probeLimit N st.reps
          if st.repIdx + 1 < lim then tr
          else if st.reps.length < N then tr
          else (st.reps.getD (N - 1) 0, st.curX, true) :: tr
      (stepProbeState N st e, tr') := by
  unfold promiseCompleteTrAux
  rw [List.foldl_append]
  rfl

theorem promiseCompleteTrAux_fst_gen (N : Nat) (T : Tr) (st : ProbeState) (tr : Tr) :
    (T.foldl (fun (acc : ProbeState × Tr) e =>
      let st := acc.1
      let tr := acc.2
      let tr' :=
        if e.2.2 then (e.1, st.curX, true) :: tr
        else
          let lim := probeLimit N st.reps
          if st.repIdx + 1 < lim then tr
          else if st.reps.length < N then tr
          else (st.reps.getD (N - 1) 0, st.curX, true) :: tr
      (stepProbeState N st e, tr')) (st, tr)).1 = T.foldl (stepProbeState N) st := by
  induction T generalizing st tr with
  | nil => rfl
  | cons _ _ ih => exact ih _ _

theorem promiseCompleteTrAux_fst (N n : Nat) (T : Tr) :
    (promiseCompleteTrAux N n T).1 = runState N n T :=
  promiseCompleteTrAux_fst_gen N T (initProbeState N n) []

/-- Potential function bounding the transcript length at every step of `cappedProbeProto`. -/
def probePotential (N : Nat) (st : ProbeState) : Nat :=
  let r := st.reps.length
  if r < N then r * (r - 1) / 2 + (st.curX - r) * r + st.repIdx
  else N * (N - 1) / 2 + (st.curX - N) * (N - 1) + st.repIdx

theorem probePotential_le_bound {N n : Nat} (_hN : 2 ≤ N) (hNn : N ≤ n) {st : ProbeState}
    (hle1 : 1 ≤ st.reps.length) (_hleN : st.reps.length ≤ N)
    (hx : st.curX = n) (hidx : st.repIdx = 0) :
    probePotential N st ≤ atMostNBound N n := by
  unfold probePotential
  rw [hx, hidx]
  by_cases hltN : st.reps.length < N
  · rw [if_pos hltN, Nat.add_zero]
    exact subBound_mono_le hle1 hltN hNn
  · rw [if_neg hltN, Nat.add_zero]
    exact Nat.le_refl _

/-- Invariant maintained across every prefix of `runP (cappedProbeProto N n) p k` when `2 ≤ N ≤ n`. -/
structure ValidProbeRun (N n : Nat) (p : Nat → Nat) (T : Tr) : Prop where
  len_ge : 1 ≤ (runState N n T).reps.length
  len_le : (runState N n T).reps.length ≤ N
  reps_le_x : (runState N n T).reps.length ≤ (runState N n T).curX
  x_le_n : (runState N n T).curX ≤ n
  reps_lt_x : ∀ r ∈ (runState N n T).reps, r < (runState N n T).curX
  reps_distinct : ∀ i j, i < j → j < (runState N n T).reps.length →
    p ((runState N n T).reps.getD i 0) ≠ p ((runState N n T).reps.getD j 0)
  repMap_spec : ∀ y, y < (runState N n T).curX →
    (runState N n T).repMap y ∈ (runState N n T).reps ∧
      p y = p ((runState N n T).repMap y)
  repMap_reps : ∀ r ∈ (runState N n T).reps, (runState N n T).repMap r = r
  cls_eq_repMap : ∀ z,
    cls (promiseCompleteTr N n T) z =
      if z < (runState N n T).curX then (runState N n T).repMap z else z
  repIdx_ok : (runState N n T).curX < n →
    (runState N n T).repIdx < probeLimit N (runState N n T).reps
  repIdx_zero_end : (runState N n T).curX = n → (runState N n T).repIdx = 0
  tested_false : ∀ l, l < (runState N n T).repIdx →
    p (runState N n T).curX ≠ p ((runState N n T).reps.getD l 0)
  tr_le_pot : T.length ≤ probePotential N (runState N n T)

theorem validProbeRun_zero {N n : Nat} (hN : 2 ≤ N) (hNn : N ≤ n) (p : Nat → Nat) :
    ValidProbeRun N n p [] := by
  have hn2 : 2 ≤ n := Nat.le_trans hN hNn
  have hcond : ¬ (N ≤ 1 ∨ n ≤ 1) := by omega
  have hinit : initProbeState N n = ⟨1, 0, [0], fun _ => 0⟩ := by
    unfold initProbeState
    rw [if_neg hcond]
  have hx0 : runState N n [] = initProbeState N n := rfl
  have htr0 : promiseCompleteTr N n [] = [] := by
    unfold promiseCompleteTr
    rw [if_neg (by omega)]
    rfl
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hx0, hinit]; exact Nat.le_refl 1
  · rw [hx0, hinit]; exact Nat.le_trans (by decide) hN
  · rw [hx0, hinit]; exact Nat.le_refl 1
  · rw [hx0, hinit]; dsimp only; omega
  · rw [hx0, hinit]; dsimp only; intro r hr; rw [List.mem_singleton.mp hr]; omega
  · rw [hx0, hinit]; dsimp only; intro i j hij hj; simp at hj; omega
  · rw [hx0, hinit]; dsimp only
    intro y hy
    have hy0 : y = 0 := by omega
    subst hy0
    exact ⟨List.mem_singleton_self 0, rfl⟩
  · rw [hx0, hinit]; intro r hr; exact (List.mem_singleton.mp hr).symm
  · rw [hx0, hinit, htr0]
    intro z
    cases Nat.decLt z 1 with
    | isTrue hz =>
        have hz0 : z = 0 := by omega
        subst hz0
        rfl
    | isFalse hz =>
        rw [if_neg hz]
        rfl
  · rw [hx0, hinit]; dsimp only
    intro _
    unfold probeLimit
    rw [if_pos (by simp; omega)]
    exact Nat.zero_lt_one
  · rw [hx0, hinit]; dsimp only; intro h1; omega
  · rw [hx0, hinit]; dsimp only; intro l hl; exact absurd hl (Nat.not_lt_zero _)
  · rw [hx0, hinit]; exact Nat.zero_le _

theorem validProbeRun_step {N n : Nat} (hN : 2 ≤ N) (_hNn : N ≤ n) {p : Nat → Nat}
    (hp : AtMostClasses N n p) (k : Nat)
    (ih : ValidProbeRun N n p (runP (cappedProbeProto N n) p k)) :
    ValidProbeRun N n p (runP (cappedProbeProto N n) p (k + 1)) := by
  let T := runP (cappedProbeProto N n) p k
  change ValidProbeRun N n p T at ih
  let st := runState N n T
  cases Nat.lt_or_ge st.curX n with
  | inr hge =>
      have hnone : cappedProbeProto N n T = none := by
        unfold cappedProbeProto
        rw [if_neg (fun h => Nat.not_lt_of_ge hge h.1)]
      have hrun : runP (cappedProbeProto N n) p (k + 1) = T := run_succ_none hnone
      rw [hrun]
      exact ih
  | inl hxlt =>
      have hlim : st.repIdx < probeLimit N st.reps := ih.repIdx_ok hxlt
      let u := st.reps.getD st.repIdx 0
      have hsome : cappedProbeProto N n T = some (u, st.curX) := by
        unfold cappedProbeProto
        rw [if_pos ⟨hxlt, hlim⟩]
      have hrun : runP (cappedProbeProto N n) p (k + 1) = T ++ [answer p (u, st.curX)] :=
        run_succ_some hsome
      have hur : u ∈ st.reps := by
        apply getD_mem_of_lt
        unfold probeLimit at hlim
        by_cases hltN : st.reps.length < N
        · rw [if_pos hltN] at hlim; exact hlim
        · rw [if_neg hltN] at hlim
          have hlen := ih.len_le
          omega
      have hu_lt : u < st.curX := ih.reps_lt_x u hur
      have hcu : st.repMap u = u := ih.repMap_reps u hur
      have hcls_u : cls (promiseCompleteTr N n T) u = u := by
        rw [ih.cls_eq_repMap u, if_pos hu_lt, hcu]
      have hcls_x : cls (promiseCompleteTr N n T) st.curX = st.curX := by
        rw [ih.cls_eq_repMap st.curX, if_neg (Nat.lt_irrefl _)]
      have hst_eq : runState N n (T ++ [answer p (u, st.curX)]) =
          stepProbeState N st (answer p (u, st.curX)) := runState_append N n T _
      rw [hrun]
      by_cases hans : p u = p st.curX
      · have hdec : decide (p u = p st.curX) = true := decide_eq_true hans
        have hstep : stepProbeState N st (answer p (u, st.curX)) =
            { curX := st.curX + 1
              repIdx := 0
              reps := st.reps
              repMap := fun z => if z = st.curX then u else st.repMap z } := by
          unfold stepProbeState answer
          dsimp only
          rw [if_pos hdec]
        have htr' : promiseCompleteTr N n (T ++ [answer p (u, st.curX)]) =
            (u, st.curX, true) :: promiseCompleteTr N n T := by
          unfold promiseCompleteTr
          rw [if_neg (by omega), if_neg (by omega), promiseCompleteTrAux_append]
          have hfst : (promiseCompleteTrAux N n T).1 = st := promiseCompleteTrAux_fst N n T
          have hans_b : (answer p (u, st.curX)).2.2 = true := hdec
          dsimp only
          rw [hfst, if_pos hans_b]
          rfl
        refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
        · rw [hst_eq, hstep]; exact ih.len_ge
        · rw [hst_eq, hstep]; exact ih.len_le
        · rw [hst_eq, hstep]; dsimp only; exact Nat.le_trans ih.reps_le_x (Nat.le_succ _)
        · rw [hst_eq, hstep]; exact hxlt
        · rw [hst_eq, hstep]; dsimp only
          intro r hr; exact Nat.lt_succ_of_lt (ih.reps_lt_x r hr)
        · rw [hst_eq, hstep]; exact ih.reps_distinct
        · rw [hst_eq, hstep]; dsimp only
          intro y hy
          by_cases hyx : y = st.curX
          · rw [if_pos hyx, hyx]; exact ⟨hur, hans.symm⟩
          · rw [if_neg hyx]
            exact ih.repMap_spec y (Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp hy) hyx)
        · rw [hst_eq, hstep]; dsimp only
          intro r hr
          have hne : r ≠ st.curX := Nat.ne_of_lt (ih.reps_lt_x r hr)
          rw [if_neg hne]
          exact ih.repMap_reps r hr
        · rw [hst_eq, hstep, htr']
          intro z
          dsimp only [cls]
          rw [if_pos rfl, hcls_x, hcls_u]
          by_cases hzx : z < st.curX + 1
          · rw [if_pos hzx]
            by_cases hzeq : z = st.curX
            · subst hzeq
              rw [hcls_x, if_pos rfl, if_pos rfl]
            · have hzlt : z < st.curX := Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp hzx) hzeq
              have hclz : cls (promiseCompleteTr N n T) z = st.repMap z := by
                rw [ih.cls_eq_repMap z, if_pos hzlt]
              have hlt_x : st.repMap z < st.curX :=
                ih.reps_lt_x (st.repMap z) (ih.repMap_spec z hzlt).1
              rw [hclz, if_neg (Nat.ne_of_lt hlt_x), if_neg hzeq]
          · rw [if_neg hzx]
            have hzgt : st.curX < z := Nat.lt_of_not_ge (fun hle => hzx (Nat.lt_succ_of_le hle))
            have hclz : cls (promiseCompleteTr N n T) z = z := by
              rw [ih.cls_eq_repMap z, if_neg (Nat.not_lt_of_gt hzgt)]
            rw [hclz, if_neg (Nat.ne_of_gt hzgt)]
        · rw [hst_eq, hstep]; dsimp only
          intro _
          unfold probeLimit
          by_cases hltN : st.reps.length < N
          · rw [if_pos hltN]; exact ih.len_ge
          · rw [if_neg hltN]; omega
        · rw [hst_eq, hstep]; intro _; rfl
        · rw [hst_eq, hstep]; intro l hl; exact absurd hl (Nat.not_lt_zero _)
        · rw [hst_eq, hstep, List.length_append, List.length_singleton]
          have hpot := ih.tr_le_pot
          dsimp only [st] at hlim hpot ⊢
          unfold probePotential at hpot ⊢
          dsimp only
          by_cases hltN : (runState N n T).reps.length < N
          · rw [if_pos hltN] at hpot ⊢
            unfold probeLimit at hlim
            rw [if_pos hltN] at hlim
            have hsub : (runState N n T).curX + 1 - (runState N n T).reps.length =
                ((runState N n T).curX - (runState N n T).reps.length) + 1 := by
              have := ih.reps_le_x; omega
            rw [hsub, Nat.add_mul, Nat.one_mul]
            omega
          · rw [if_neg hltN] at hpot ⊢
            unfold probeLimit at hlim
            rw [if_neg hltN] at hlim
            have hlenN : (runState N n T).reps.length = N :=
              Nat.le_antisymm ih.len_le (Nat.le_of_not_lt hltN)
            have hxge : N ≤ (runState N n T).curX := by have := ih.reps_le_x; omega
            have hsub : (runState N n T).curX + 1 - N = ((runState N n T).curX - N) + 1 := by omega
            rw [hsub, Nat.add_mul, Nat.one_mul]
            omega
      · have hdec : decide (p u = p st.curX) = false := decide_eq_false hans
        by_cases hnext : st.repIdx + 1 < probeLimit N st.reps
        · have hstep : stepProbeState N st (answer p (u, st.curX)) =
              { st with repIdx := st.repIdx + 1 } := by
            unfold stepProbeState answer
            dsimp only
            rw [if_neg (by rw [hdec]; decide), if_pos hnext]
          have htr' : promiseCompleteTr N n (T ++ [answer p (u, st.curX)]) =
              promiseCompleteTr N n T := by
            unfold promiseCompleteTr
            rw [if_neg (by omega), if_neg (by omega), promiseCompleteTrAux_append]
            have hfst : (promiseCompleteTrAux N n T).1 = st := promiseCompleteTrAux_fst N n T
            have hans_b : ¬ (answer p (u, st.curX)).2.2 = true := by
              change ¬ decide (p u = p st.curX) = true; rw [hdec]; decide
            dsimp only
            rw [hfst, if_neg hans_b, if_pos hnext]
          refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
          · rw [hst_eq, hstep]; exact ih.len_ge
          · rw [hst_eq, hstep]; exact ih.len_le
          · rw [hst_eq, hstep]; exact ih.reps_le_x
          · rw [hst_eq, hstep]; exact ih.x_le_n
          · rw [hst_eq, hstep]; exact ih.reps_lt_x
          · rw [hst_eq, hstep]; exact ih.reps_distinct
          · rw [hst_eq, hstep]; exact ih.repMap_spec
          · rw [hst_eq, hstep]; exact ih.repMap_reps
          · rw [hst_eq, hstep, htr']; exact ih.cls_eq_repMap
          · rw [hst_eq, hstep]; intro _; exact hnext
          · rw [hst_eq, hstep]; intro hxn; exact absurd hxn (Nat.ne_of_lt hxlt)
          · rw [hst_eq, hstep]; dsimp only
            intro l hl
            cases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hl) with
            | inl hlt' => exact ih.tested_false l hlt'
            | inr heq' => rw [heq']; exact Ne.symm hans
          · rw [hst_eq, hstep, List.length_append, List.length_singleton]
            have hpot := ih.tr_le_pot
            dsimp only [st] at hlim hpot ⊢
            unfold probePotential at hpot ⊢
            dsimp only
            by_cases hltN : (runState N n T).reps.length < N
            · rw [if_pos hltN] at hpot ⊢; omega
            · rw [if_neg hltN] at hpot ⊢; omega
        · by_cases hltN : st.reps.length < N
          · have hlim_eq : probeLimit N st.reps = st.reps.length := if_pos hltN
            have hidx_eq : st.repIdx + 1 = st.reps.length := by omega
            have hstep : stepProbeState N st (answer p (u, st.curX)) =
                { curX := st.curX + 1
                  repIdx := 0
                  reps := st.reps ++ [st.curX]
                  repMap := fun z => if z = st.curX then st.curX else st.repMap z } := by
              unfold stepProbeState answer
              dsimp only
              rw [if_neg (by rw [hdec]; decide), if_neg hnext, if_pos hltN]
            have htr' : promiseCompleteTr N n (T ++ [answer p (u, st.curX)]) =
                promiseCompleteTr N n T := by
              unfold promiseCompleteTr
              rw [if_neg (by omega), if_neg (by omega), promiseCompleteTrAux_append]
              have hfst : (promiseCompleteTrAux N n T).1 = st := promiseCompleteTrAux_fst N n T
              have hans_b : ¬ (answer p (u, st.curX)).2.2 = true := by
                change ¬ decide (p u = p st.curX) = true; rw [hdec]; decide
              dsimp only
              rw [hfst, if_neg hans_b, if_neg hnext, if_pos hltN]
            refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
            · rw [hst_eq, hstep]; simp only [List.length_append, List.length_singleton]; omega
            · rw [hst_eq, hstep]; simp only [List.length_append, List.length_singleton]; omega
            · rw [hst_eq, hstep]; simp only [List.length_append, List.length_singleton]
              exact Nat.succ_le_succ ih.reps_le_x
            · rw [hst_eq, hstep]; exact hxlt
            · rw [hst_eq, hstep]; dsimp only
              intro r hr
              rcases List.mem_append.mp hr with h1 | h1
              · exact Nat.lt_succ_of_lt (ih.reps_lt_x r h1)
              · rw [List.mem_singleton.mp h1]; exact Nat.lt_succ_self _
            · rw [hst_eq, hstep]; dsimp only
              intro i j hij hj
              rw [List.length_append, List.length_singleton] at hj
              rw [getD_append_left _ _ i 0 (by omega)]
              cases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hj) with
              | inl hj' =>
                  rw [getD_append_left _ _ j 0 hj']
                  exact ih.reps_distinct i j hij hj'
              | inr hj' =>
                  subst hj'
                  rw [getD_append_singleton_eq]
                  cases Nat.lt_or_eq_of_le (show i ≤ st.repIdx by omega) with
                  | inl hilt => exact Ne.symm (ih.tested_false i hilt)
                  | inr hieq =>
                      subst hieq
                      exact hans
            · rw [hst_eq, hstep]; dsimp only
              intro y hy
              by_cases hyx : y = st.curX
              · rw [if_pos hyx, hyx]
                exact ⟨List.mem_append_right _ (List.mem_singleton_self _), rfl⟩
              · rw [if_neg hyx]
                have hy_lt : y < st.curX := Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp hy) hyx
                have hs := ih.repMap_spec y hy_lt
                exact ⟨List.mem_append_left _ hs.1, hs.2⟩
            · rw [hst_eq, hstep]; dsimp only
              intro r hr
              rcases List.mem_append.mp hr with h1 | h1
              · have hne : r ≠ st.curX := Nat.ne_of_lt (ih.reps_lt_x r h1)
                rw [if_neg hne]
                exact ih.repMap_reps r h1
              · rw [List.mem_singleton.mp h1, if_pos rfl]
            · rw [hst_eq, hstep, htr']
              dsimp only
              intro z
              by_cases hzx : z < st.curX + 1
              · rw [if_pos hzx]
                by_cases hzeq : z = st.curX
                · subst hzeq
                  rw [if_pos rfl, ih.cls_eq_repMap st.curX, if_neg (Nat.lt_irrefl _)]
                · have hzlt : z < st.curX := Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp hzx) hzeq
                  rw [if_neg hzeq, ih.cls_eq_repMap z, if_pos hzlt]
              · have hzge : ¬ z < st.curX := fun h => hzx (Nat.lt_succ_of_lt h)
                rw [if_neg hzx, ih.cls_eq_repMap z, if_neg hzge]
            · rw [hst_eq, hstep]; dsimp only
              intro _
              unfold probeLimit
              by_cases hltN' : (st.reps ++ [st.curX]).length < N
              · rw [if_pos hltN']; simp only [List.length_append, List.length_singleton]; omega
              · rw [if_neg hltN']; omega
            · rw [hst_eq, hstep]; intro _; rfl
            · rw [hst_eq, hstep]; intro l hl; exact absurd hl (Nat.not_lt_zero _)
            · rw [hst_eq, hstep, List.length_append, List.length_singleton]
              have hpot := ih.tr_le_pot
              dsimp only [st] at hltN hidx_eq hpot ⊢
              unfold probePotential at hpot ⊢
              dsimp only
              rw [if_pos hltN] at hpot
              rw [List.length_append, List.length_singleton]
              by_cases hltN' : (runState N n T).reps.length + 1 < N
              · rw [if_pos hltN']
                have hc2 := choose2_succ (runState N n T).reps.length
                have hrx := ih.reps_le_x
                have hsub1 : (runState N n T).curX + 1 - ((runState N n T).reps.length + 1) =
                    (runState N n T).curX - (runState N n T).reps.length := by omega
                rw [hsub1]
                simp only [Nat.add_sub_cancel]
                have hmul : ((runState N n T).curX - (runState N n T).reps.length) * ((runState N n T).reps.length + 1) =
                    ((runState N n T).curX - (runState N n T).reps.length) * (runState N n T).reps.length +
                      ((runState N n T).curX - (runState N n T).reps.length) := by
                  rw [Nat.mul_add, Nat.mul_one]
                omega
              · rw [if_neg hltN']
                have hr_eq : (runState N n T).reps.length = N - 1 := by omega
                have h2c' := choose2_succ (N - 1)
                have hN_succ : (N - 1) + 1 = N := by omega
                rw [hN_succ] at h2c'
                rw [hr_eq] at hpot
                have hrx := ih.reps_le_x
                have hsub1 : (runState N n T).curX + 1 - N = (runState N n T).curX - (N - 1) := by omega
                rw [hsub1]
                omega
          · have hlenN : st.reps.length = N := Nat.le_antisymm ih.len_le (Nat.le_of_not_lt hltN)
            have hlim_eq : probeLimit N st.reps = N - 1 := if_neg hltN
            have hidx_eq : st.repIdx + 1 = N - 1 := by omega
            let lastRep := st.reps.getD (N - 1) 0
            have hlast_mem : lastRep ∈ st.reps := getD_mem_of_lt st.reps (N - 1) 0 (by omega)
            have hlast_lt : lastRep < st.curX := ih.reps_lt_x lastRep hlast_mem
            have hcls_last : cls (promiseCompleteTr N n T) lastRep = lastRep := by
              rw [ih.cls_eq_repMap lastRep, if_pos hlast_lt, ih.repMap_reps lastRep hlast_mem]
            have hforced : p lastRep = p st.curX := by
              obtain ⟨rep, hrep_len, hrep_mem⟩ := hp
              by_cases heq : p lastRep = p st.curX
              · exact heq
              · exfalso
                let f : Nat → List Nat := fun i => [p (st.reps.getD i 0)]
                have hreps_nd : ((List.range st.reps.length).map f).Nodup :=
                  nodup_map_range st.reps.length f (fun i j hij hj e =>
                    ih.reps_distinct i j hij hj (List.cons.inj e).1)
                have hnot_in : [p st.curX] ∉ (List.range st.reps.length).map f := by
                  intro hm
                  obtain ⟨i, hi, hieq⟩ := List.mem_map.mp hm
                  have hi_lt := List.mem_range.mp hi
                  have hpeq : p (st.reps.getD i 0) = p st.curX := (List.cons.inj hieq).1
                  have htri : i < st.repIdx ∨ i = st.repIdx ∨ i = N - 1 := by omega
                  rcases htri with h1 | h2 | h3
                  · exact ih.tested_false i h1 hpeq.symm
                  · subst h2; exact hans hpeq
                  · subst h3; exact heq hpeq
                let bigList := [p st.curX] :: (List.range st.reps.length).map f
                have hbig_nd : bigList.Nodup := List.nodup_cons.mpr ⟨hnot_in, hreps_nd⟩
                have hbig_sub : bigList ⊆ rep.map (fun v => [v]) := by
                  intro s hs
                  cases List.mem_cons.mp hs with
                  | inl hhead =>
                      rw [hhead]
                      exact List.mem_map.mpr ⟨p st.curX, hrep_mem st.curX hxlt, rfl⟩
                  | inr htail =>
                      obtain ⟨i, hi, rfl⟩ := List.mem_map.mp htail
                      have hrm : st.reps.getD i 0 ∈ st.reps :=
                        getD_mem_of_lt st.reps i 0 (List.mem_range.mp hi)
                      have hrlt : st.reps.getD i 0 < n := Nat.lt_trans (ih.reps_lt_x _ hrm) hxlt
                      exact List.mem_map.mpr ⟨p (st.reps.getD i 0), hrep_mem _ hrlt, rfl⟩
                have hle := nodup_length_le hbig_nd hbig_sub
                simp only [bigList, List.length_cons, List.length_map, List.length_range] at hle
                omega
            have hstep : stepProbeState N st (answer p (u, st.curX)) =
                { curX := st.curX + 1
                  repIdx := 0
                  reps := st.reps
                  repMap := fun z => if z = st.curX then lastRep else st.repMap z } := by
              unfold stepProbeState answer
              dsimp only
              rw [if_neg (by rw [hdec]; decide), if_neg hnext, if_neg hltN]
            have htr' : promiseCompleteTr N n (T ++ [answer p (u, st.curX)]) =
                (lastRep, st.curX, true) :: promiseCompleteTr N n T := by
              unfold promiseCompleteTr
              rw [if_neg (by omega), if_neg (by omega), promiseCompleteTrAux_append]
              have hfst : (promiseCompleteTrAux N n T).1 = st := promiseCompleteTrAux_fst N n T
              have hans_b : ¬ (answer p (u, st.curX)).2.2 = true := by
                change ¬ decide (p u = p st.curX) = true; rw [hdec]; decide
              dsimp only
              rw [hfst, if_neg hans_b, if_neg hnext, if_neg hltN]
            refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
            · rw [hst_eq, hstep]; exact ih.len_ge
            · rw [hst_eq, hstep]; exact ih.len_le
            · rw [hst_eq, hstep]; dsimp only; exact Nat.le_trans ih.reps_le_x (Nat.le_succ _)
            · rw [hst_eq, hstep]; exact hxlt
            · rw [hst_eq, hstep]; dsimp only
              intro r hr; exact Nat.lt_succ_of_lt (ih.reps_lt_x r hr)
            · rw [hst_eq, hstep]; exact ih.reps_distinct
            · rw [hst_eq, hstep]; dsimp only
              intro y hy
              by_cases hyx : y = st.curX
              · rw [if_pos hyx, hyx]; exact ⟨hlast_mem, hforced.symm⟩
              · rw [if_neg hyx]
                exact ih.repMap_spec y (Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp hy) hyx)
            · rw [hst_eq, hstep]; dsimp only
              intro r hr
              have hne : r ≠ st.curX := Nat.ne_of_lt (ih.reps_lt_x r hr)
              rw [if_neg hne]
              exact ih.repMap_reps r hr
            · rw [hst_eq, hstep, htr']
              intro z
              dsimp only [cls]
              rw [if_pos rfl, hcls_x, hcls_last]
              by_cases hzx : z < st.curX + 1
              · rw [if_pos hzx]
                by_cases hzeq : z = st.curX
                · subst hzeq
                  rw [hcls_x, if_pos rfl, if_pos rfl]
                · have hzlt : z < st.curX := Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp hzx) hzeq
                  have hclz : cls (promiseCompleteTr N n T) z = st.repMap z := by
                    rw [ih.cls_eq_repMap z, if_pos hzlt]
                  have hlt_x : st.repMap z < st.curX :=
                    ih.reps_lt_x (st.repMap z) (ih.repMap_spec z hzlt).1
                  rw [hclz, if_neg (Nat.ne_of_lt hlt_x), if_neg hzeq]
              · rw [if_neg hzx]
                have hzgt : st.curX < z := Nat.lt_of_not_ge (fun hle => hzx (Nat.lt_succ_of_le hle))
                have hclz : cls (promiseCompleteTr N n T) z = z := by
                  rw [ih.cls_eq_repMap z, if_neg (Nat.not_lt_of_gt hzgt)]
                rw [hclz, if_neg (Nat.ne_of_gt hzgt)]
            · rw [hst_eq, hstep]; dsimp only
              intro _
              unfold probeLimit
              rw [if_neg hltN]
              omega
            · rw [hst_eq, hstep]; intro _; rfl
            · rw [hst_eq, hstep]; intro l hl; exact absurd hl (Nat.not_lt_zero _)
            · rw [hst_eq, hstep, List.length_append, List.length_singleton]
              have hpot := ih.tr_le_pot
              dsimp only [st] at hltN hidx_eq hpot ⊢
              unfold probePotential at hpot ⊢
              dsimp only
              rw [if_neg hltN] at hpot ⊢
              have hxge : N ≤ (runState N n T).curX := by have := ih.reps_le_x; omega
              have hsub : (runState N n T).curX + 1 - N = ((runState N n T).curX - N) + 1 := by omega
              rw [hsub, Nat.add_mul, Nat.one_mul]
              omega

theorem validProbeRun_all {N n : Nat} (hN : 2 ≤ N) (hNn : N ≤ n) {p : Nat → Nat}
    (hp : AtMostClasses N n p) (k : Nat) :
    ValidProbeRun N n p (runP (cappedProbeProto N n) p k) := by
  induction k with
  | zero => exact validProbeRun_zero hN hNn p
  | succ m ih => exact validProbeRun_step hN hNn hp m ih

theorem getD_findIdxNat : ∀ (reps : List Nat) {x : Nat}, x ∈ reps → reps.getD (findIdxNat reps x) 0 = x
  | [], _, hx => by cases hx
  | a :: as, x, hx => by
      unfold findIdxNat
      by_cases hxa : x = a
      · rw [if_pos hxa]; exact hxa.symm
      · rw [if_neg hxa]
        cases hx with
        | head => exact absurd rfl hxa
        | tail _ hxs =>
            rw [Nat.add_comm 1]
            exact getD_findIdxNat as hxs

theorem rep_inj_of_distinct {reps : List Nat} {p : Nat → Nat}
    (hdist : ∀ i j, i < j → j < reps.length → p (reps.getD i 0) ≠ p (reps.getD j 0))
    {r1 r2 : Nat} (hr1 : r1 ∈ reps) (hr2 : r2 ∈ reps) (hpeq : p r1 = p r2) : r1 = r2 := by
  have hi1 := findIdxNat_lt_of_mem hr1
  have hi2 := findIdxNat_lt_of_mem hr2
  have h1 := getD_findIdxNat reps hr1
  have h2 := getD_findIdxNat reps hr2
  let i1 := findIdxNat reps r1
  let i2 := findIdxNat reps r2
  by_cases hieq : i1 = i2
  · rw [← h1, ← h2]
    exact congrArg (fun idx => reps.getD idx 0) hieq
  · cases Nat.lt_or_gt_of_ne hieq with
    | inl hlt =>
        exfalso
        apply hdist i1 i2 hlt hi2
        rw [h1, h2]
        exact hpeq
    | inr hgt =>
        exfalso
        apply hdist i2 i1 hgt hi1
        rw [h1, h2]
        exact hpeq.symm

/-- **Sufficiency (`OWE-19` upper half):** For all `1 ≤ N ≤ n` and every `p` satisfying
    `AtMostClasses N n p`, `cappedProbeProto N n` with `cappedEval N n` acquires `p` sharply
    on `0..n-1` within `atMostNBound N n` probes. -/
theorem at_most_n_upper_bound (N n : Nat) (hN : 1 ≤ N) (hNn : N ≤ n) (p : Nat → Nat)
    (hp : AtMostClasses N n p) :
    (runP (cappedProbeProto N n) p (atMostNBound N n)).length ≤ atMostNBound N n ∧
    Sharp n (cappedEval N n (runP (cappedProbeProto N n) p (atMostNBound N n))) p := by
  refine ⟨run_length_le _ _ _, ?_⟩
  cases Nat.lt_or_ge N 2 with
  | inl hNlt2 =>
      have hN1 : N = 1 := by omega
      subst hN1
      have hb0 : atMostNBound 1 n = 0 := by simp [atMostNBound]
      rw [hb0]
      change Sharp n (cappedEval 1 n []) p
      have htr : promiseCompleteTr 1 n [] = (List.range n).map (fun x => (0, x, true)) := by
        unfold promiseCompleteTr
        rw [if_pos (Nat.le_refl 1)]
      unfold cappedEval closureEval
      rw [htr]
      obtain ⟨rep, hrep_len, hrep_mem⟩ := hp
      intro x hx y hy
      simp only [decide_eq_true_eq]
      have hmx : (0, x, true) ∈ (List.range n).map (fun z => (0, z, true)) :=
        List.mem_map.mpr ⟨x, List.mem_range.mpr hx, rfl⟩
      have hmy : (0, y, true) ∈ (List.range n).map (fun z => (0, z, true)) :=
        List.mem_map.mpr ⟨y, List.mem_range.mpr hy, rfl⟩
      have hcx : cls ((List.range n).map (fun z => (0, z, true))) x =
          cls ((List.range n).map (fun z => (0, z, true))) 0 := (cls_merges_mem_true hmx).symm
      have hcy : cls ((List.range n).map (fun z => (0, z, true))) y =
          cls ((List.range n).map (fun z => (0, z, true))) 0 := (cls_merges_mem_true hmy).symm
      have hpx := hrep_mem x hx
      have hpy := hrep_mem y hy
      cases rep with
      | nil => cases hpx
      | cons v vs =>
          have hvs : vs = [] := by
            cases vs with
            | nil => rfl
            | cons _ _ => simp at hrep_len
          subst hvs
          have ex : p x = v := List.mem_singleton.mp hpx
          have ey : p y = v := List.mem_singleton.mp hpy
          exact ⟨fun _ => ex.trans ey.symm, fun _ => hcx.trans hcy.symm⟩
  | inr hN2 =>
      have hlen_full : ∀ j, j ≤ atMostNBound N n + 1 →
          (runState N n (runP (cappedProbeProto N n) p j)).curX < n →
          (runP (cappedProbeProto N n) p j).length = j := by
        intro j _ hxcur
        induction j with
        | zero => rfl
        | succ m ihm =>
            have hinv := validProbeRun_all hN2 hNn hp m
            have hm_lt : (runState N n (runP (cappedProbeProto N n) p m)).curX < n := by
              cases Nat.lt_or_ge (runState N n (runP (cappedProbeProto N n) p m)).curX n with
              | inl hlt => exact hlt
              | inr hge' =>
                  exfalso
                  have hnone : cappedProbeProto N n (runP (cappedProbeProto N n) p m) = none := by
                    unfold cappedProbeProto
                    rw [if_neg (fun h => Nat.not_lt_of_ge hge' h.1)]
                  rw [run_succ_none hnone] at hxcur
                  exact Nat.not_lt_of_ge hge' hxcur
            have hlen_m := ihm (by omega) hm_lt
            have hlim := hinv.repIdx_ok hm_lt
            have hsome : cappedProbeProto N n (runP (cappedProbeProto N n) p m) =
                some ((runState N n (runP (cappedProbeProto N n) p m)).reps.getD
                  (runState N n (runP (cappedProbeProto N n) p m)).repIdx 0,
                  (runState N n (runP (cappedProbeProto N n) p m)).curX) := by
              unfold cappedProbeProto
              rw [if_pos ⟨hm_lt, hlim⟩]
            rw [run_succ_some hsome, List.length_append, List.length_singleton, hlen_m]
      have hx_done : (runState N n (runP (cappedProbeProto N n) p (atMostNBound N n))).curX = n := by
        have hinv := validProbeRun_all hN2 hNn hp (atMostNBound N n)
        cases Nat.lt_or_eq_of_le hinv.x_le_n with
        | inr heq => exact heq
        | inl hlt =>
            exfalso
            have hlen_m := hlen_full (atMostNBound N n) (Nat.le_succ _) hlt
            have hlim := hinv.repIdx_ok hlt
            have hsome : cappedProbeProto N n (runP (cappedProbeProto N n) p (atMostNBound N n)) =
                some ((runState N n (runP (cappedProbeProto N n) p (atMostNBound N n))).reps.getD
                  (runState N n (runP (cappedProbeProto N n) p (atMostNBound N n))).repIdx 0,
                  (runState N n (runP (cappedProbeProto N n) p (atMostNBound N n))).curX) := by
              unfold cappedProbeProto
              rw [if_pos ⟨hlt, hlim⟩]
            have hrun1 := run_succ_some hsome
            have hinv1 := validProbeRun_all hN2 hNn hp (atMostNBound N n + 1)
            have hlen1 : (runP (cappedProbeProto N n) p (atMostNBound N n + 1)).length =
                atMostNBound N n + 1 := by
              rw [hrun1, List.length_append, List.length_singleton, hlen_m]
            have hpot1 := hinv1.tr_le_pot
            rw [hlen1] at hpot1
            have hbound1 : probePotential N (runState N n (runP (cappedProbeProto N n) p (atMostNBound N n + 1))) ≤
                atMostNBound N n := by
              let st1 := runState N n (runP (cappedProbeProto N n) p (atMostNBound N n + 1))
              have hinv1' : ValidProbeRun N n p (runP (cappedProbeProto N n) p (atMostNBound N n + 1)) := hinv1
              unfold probePotential
              by_cases hltN1 : (runState N n (runP (cappedProbeProto N n) p (atMostNBound N n + 1))).reps.length < N
              · rw [if_pos hltN1]
                cases Nat.lt_or_eq_of_le hinv1'.x_le_n with
                | inl hx1 =>
                    have hrx := hinv1'.reps_le_x
                    have hlim1 := hinv1'.repIdx_ok hx1
                    unfold probeLimit at hlim1
                    rw [if_pos hltN1] at hlim1
                    have hmon := subBound_mono_le hinv1'.len_ge hltN1 hNn
                    have hstep : (runState N n (runP (cappedProbeProto N n) p (atMostNBound N n + 1))).curX -
                        (runState N n (runP (cappedProbeProto N n) p (atMostNBound N n + 1))).reps.length + 1 ≤
                        n - (runState N n (runP (cappedProbeProto N n) p (atMostNBound N n + 1))).reps.length := by omega
                    have hmul : ((runState N n (runP (cappedProbeProto N n) p (atMostNBound N n + 1))).curX -
                          (runState N n (runP (cappedProbeProto N n) p (atMostNBound N n + 1))).reps.length) *
                          (runState N n (runP (cappedProbeProto N n) p (atMostNBound N n + 1))).reps.length +
                          (runState N n (runP (cappedProbeProto N n) p (atMostNBound N n + 1))).repIdx <
                        (n - (runState N n (runP (cappedProbeProto N n) p (atMostNBound N n + 1))).reps.length) *
                          (runState N n (runP (cappedProbeProto N n) p (atMostNBound N n + 1))).reps.length := by
                      have h1 : ((runState N n (runP (cappedProbeProto N n) p (atMostNBound N n + 1))).curX -
                            (runState N n (runP (cappedProbeProto N n) p (atMostNBound N n + 1))).reps.length) *
                            (runState N n (runP (cappedProbeProto N n) p (atMostNBound N n + 1))).reps.length +
                            (runState N n (runP (cappedProbeProto N n) p (atMostNBound N n + 1))).reps.length ≤
                          (n - (runState N n (runP (cappedProbeProto N n) p (atMostNBound N n + 1))).reps.length) *
                            (runState N n (runP (cappedProbeProto N n) p (atMostNBound N n + 1))).reps.length := by
                        have hle_mul := Nat.mul_le_mul_right
                          (runState N n (runP (cappedProbeProto N n) p (atMostNBound N n + 1))).reps.length hstep
                        rw [Nat.add_mul, Nat.one_mul] at hle_mul
                        exact hle_mul
                      omega
                    omega
                | inr hx1 =>
                    rw [hx1, hinv1'.repIdx_zero_end hx1, Nat.add_zero]
                    exact subBound_mono_le hinv1'.len_ge hltN1 hNn
              · rw [if_neg hltN1]
                have hlenN1 : (runState N n (runP (cappedProbeProto N n) p (atMostNBound N n + 1))).reps.length = N :=
                  Nat.le_antisymm hinv1'.len_le (Nat.le_of_not_lt hltN1)
                cases Nat.lt_or_eq_of_le hinv1'.x_le_n with
                | inl hx1 =>
                    have hrx : N ≤ (runState N n (runP (cappedProbeProto N n) p (atMostNBound N n + 1))).curX := by
                      have := hinv1'.reps_le_x; omega
                    have hlim1 := hinv1'.repIdx_ok hx1
                    unfold probeLimit at hlim1
                    rw [if_neg hltN1] at hlim1
                    have hstep : (runState N n (runP (cappedProbeProto N n) p (atMostNBound N n + 1))).curX - N + 1 ≤
                        n - N := by omega
                    have hle_mul := Nat.mul_le_mul_right (N - 1) hstep
                    rw [Nat.add_mul, Nat.one_mul] at hle_mul
                    have hsub_tot :
                        ((runState N n (runP (cappedProbeProto N n) p (atMostNBound N n + 1))).curX - N) * (N - 1) +
                          (runState N n (runP (cappedProbeProto N n) p (atMostNBound N n + 1))).repIdx ≤
                        (n - N) * (N - 1) := by omega
                    have hle_b :
                        N * (N - 1) / 2 +
                          ((runState N n (runP (cappedProbeProto N n) p (atMostNBound N n + 1))).curX - N) * (N - 1) +
                          (runState N n (runP (cappedProbeProto N n) p (atMostNBound N n + 1))).repIdx ≤
                        N * (N - 1) / 2 + (n - N) * (N - 1) := by
                      have := hsub_tot
                      omega
                    exact hle_b
                | inr hx1 =>
                    rw [hx1, hinv1'.repIdx_zero_end hx1, Nat.add_zero]
                    exact Nat.le_refl _
            omega
      have hinv := validProbeRun_all hN2 hNn hp (atMostNBound N n)
      intro x hx y hy
      unfold cappedEval closureEval
      simp only [decide_eq_true_eq]
      rw [hinv.cls_eq_repMap x, hinv.cls_eq_repMap y, hx_done, if_pos hx, if_pos hy]
      have hsx := hinv.repMap_spec x (by omega)
      have hsy := hinv.repMap_spec y (by omega)
      constructor
      · intro hrm
        rw [hsx.2, hsy.2, hrm]
      · intro hpeq
        have hpeq' : p ((runState N n (runP (cappedProbeProto N n) p (atMostNBound N n))).repMap x) =
            p ((runState N n (runP (cappedProbeProto N n) p (atMostNBound N n))).repMap y) := by
          rw [← hsx.2, ← hsy.2, hpeq]
        exact rep_inj_of_distinct hinv.reps_distinct hsx.1 hsy.1 hpeq'

theorem exactly_n_upper_bound (N n : Nat) (hN : 1 ≤ N) (hNn : N ≤ n) (p : Nat → Nat)
    (hp : ExactlyClasses N n p) :
    (runP (cappedProbeProto N n) p (atMostNBound N n)).length ≤ atMostNBound N n ∧
    Sharp n (cappedEval N n (runP (cappedProbeProto N n) p (atMostNBound N n))) p :=
  at_most_n_upper_bound N n hN hNn p (atMostClasses_of_exactlyClasses hp)

/-! ## 4. Adaptive `N`-Coloring Adversary and Chartrand-Geller Lower Bound -/

/-- `foldl` over an additive step distributes over an arbitrary initial accumulator. -/
theorem foldl_add_init {α : Type} (xs : List α) (f : α → Nat) (init : Nat) :
    xs.foldl (fun acc x => acc + f x) init = init + xs.foldl (fun acc x => acc + f x) 0 := by
  induction xs generalizing init with
  | nil => simp
  | cons a as ih =>
      simp only [List.foldl_cons, Nat.zero_add]
      rw [ih (init + f a), ih (f a)]
      omega

theorem foldl_add_split {α : Type} (xs : List α) (f g : α → Nat) :
    xs.foldl (fun acc x => acc + (f x + g x)) 0 =
      xs.foldl (fun acc x => acc + f x) 0 + xs.foldl (fun acc x => acc + g x) 0 := by
  induction xs with
  | nil => rfl
  | cons a as ih =>
      simp only [List.foldl_cons, Nat.zero_add]
      rw [foldl_add_init as (fun x => f x + g x) (f a + g a),
        foldl_add_init as f (f a), foldl_add_init as g (g a), ih]
      omega

theorem foldl_add_one {α : Type} (xs : List α) :
    xs.foldl (fun acc _ => acc + 1) 0 = xs.length := by
  induction xs with
  | nil => rfl
  | cons _ as ih =>
      simp only [List.foldl_cons, Nat.zero_add, List.length_cons]
      rw [foldl_add_init as (fun _ => 1) 1, ih]
      omega

theorem foldl_add_lt_implies_exists {α : Type} (xs : List α) (f g : α → Nat)
    (hlt : xs.foldl (fun acc x => acc + f x) 0 < xs.foldl (fun acc x => acc + g x) 0) :
    ∃ x ∈ xs, f x < g x := by
  induction xs with
  | nil => simp at hlt
  | cons a as ih =>
      simp only [List.foldl_cons, Nat.zero_add] at hlt
      rw [foldl_add_init as f (f a), foldl_add_init as g (g a)] at hlt
      by_cases ha : f a < g a
      · exact ⟨a, List.Mem.head _, ha⟩
      · have hle : g a ≤ f a := Nat.le_of_not_lt ha
        have hlt' : as.foldl (fun acc x => acc + f x) 0 < as.foldl (fun acc x => acc + g x) 0 := by
          omega
        obtain ⟨x, hx, hfx⟩ := ih hlt'
        exact ⟨x, List.Mem.tail _ hx, hfx⟩

theorem foldl_add_le_of_le {α : Type} (xs : List α) (f g : α → Nat)
    (hle : ∀ x ∈ xs, f x ≤ g x) :
    xs.foldl (fun acc x => acc + f x) 0 ≤ xs.foldl (fun acc x => acc + g x) 0 := by
  induction xs with
  | nil => exact Nat.le_refl 0
  | cons a as ih =>
      simp only [List.foldl_cons, Nat.zero_add]
      rw [foldl_add_init as f (f a), foldl_add_init as g (g a)]
      have h1 := hle a (List.Mem.head _)
      have h2 := ih (fun x hx => hle x (List.Mem.tail _ hx))
      omega

theorem foldl_add_sub_one {α : Type} (xs : List α) (f : α → Nat) (hpos : ∀ x ∈ xs, 1 ≤ f x) :
    xs.foldl (fun acc x => acc + (f x - 1)) 0 + xs.length =
      xs.foldl (fun acc x => acc + f x) 0 := by
  induction xs with
  | nil => rfl
  | cons a as ih =>
      simp only [List.foldl_cons, Nat.zero_add, List.length_cons]
      rw [foldl_add_init as (fun x => f x - 1) (f a - 1), foldl_add_init as f (f a)]
      have ha := hpos a (List.Mem.head _)
      have hrec := ih (fun x hx => hpos x (List.Mem.tail _ hx))
      omega

theorem foldl_range_indicator (N col : Nat) (hcol : col < N) :
    (List.range N).foldl (fun acc i => acc + if col = i then 1 else 0) 0 = 1 := by
  induction N with
  | zero => exact absurd hcol (Nat.not_lt_zero _)
  | succ m ih =>
      rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
      cases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hcol) with
      | inl hlt =>
          have hne : col ≠ m := Nat.ne_of_lt hlt
          rw [if_neg hne, Nat.add_zero, ih hlt]
      | inr heq =>
          subst heq
          have hzero : (List.range col).foldl (fun acc i => acc + if col = i then 1 else 0) 0 = 0 := by
            have hle : (List.range col).foldl (fun acc i => acc + if col = i then 1 else 0) 0 ≤
                (List.range col).foldl (fun acc _ => acc + 0) 0 := by
              apply foldl_add_le_of_le
              intro i hi
              rw [if_neg (Nat.ne_of_gt (List.mem_range.mp hi))]
              exact Nat.le_refl 0
            have hz : ∀ m, (List.range m).foldl (fun acc _ => acc + 0) 0 = 0 := by
              intro m
              induction m with
              | zero => rfl
              | succ k ihk => rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil, ihk]
            have hz' := hz col
            omega
          rw [hzero, if_pos rfl]

/-- Constructive finite enumeration of `m`-tuples over `0..N-1`. -/
def allBoundedLists (N : Nat) : Nat → List (List Nat)
  | 0 => [[]]
  | m + 1 =>
      (List.range N).foldr
        (fun v acc => (allBoundedLists N m).map (fun rest => v :: rest) ++ acc) []

theorem mem_foldr_append_nat {α β : Type} (xs : List α) (g : α → List β) (y : β) :
    y ∈ xs.foldr (fun x acc => g x ++ acc) [] ↔ ∃ x ∈ xs, y ∈ g x := by
  induction xs with
  | nil =>
      simp only [List.foldr_nil, List.not_mem_nil, false_iff]
      intro ⟨_, hx, _⟩
      cases hx
  | cons a as ih =>
      simp only [List.foldr_cons, List.mem_append, List.mem_cons]
      constructor
      · intro h
        cases h with
        | inl hy => exact ⟨a, Or.inl rfl, hy⟩
        | inr hy =>
            obtain ⟨x, hx, hgx⟩ := ih.mp hy
            exact ⟨x, Or.inr hx, hgx⟩
      · rintro ⟨x, rfl | hx, hgx⟩
        · exact Or.inl hgx
        · exact Or.inr (ih.mpr ⟨x, hx, hgx⟩)

theorem mem_allBoundedLists_iff (N m : Nat) (cs : List Nat) :
    cs ∈ allBoundedLists N m ↔ cs.length = m ∧ ∀ v ∈ cs, v < N := by
  induction m generalizing cs with
  | zero =>
      cases cs with
      | nil => simp [allBoundedLists]
      | cons _ _ => simp [allBoundedLists]
  | succ k ih =>
      unfold allBoundedLists
      rw [mem_foldr_append_nat]
      constructor
      · rintro ⟨v, hv, hmem⟩
        obtain ⟨rest, hrest, rfl⟩ := List.mem_map.mp hmem
        obtain ⟨hlen, hall⟩ := (ih rest).mp hrest
        refine ⟨by simp [hlen], fun w hw => ?_⟩
        cases List.mem_cons.mp hw with
        | inl h => rw [h]; exact List.mem_range.mp hv
        | inr h => exact hall w h
      · rintro ⟨hlen, hall⟩
        cases cs with
        | nil => cases hlen
        | cons v rest =>
            have hv : v ∈ List.range N := List.mem_range.mpr (hall v (List.Mem.head _))
            have hrest : rest ∈ allBoundedLists N k :=
              (ih rest).mpr ⟨by simp at hlen; exact hlen, fun w hw => hall w (List.Mem.tail _ hw)⟩
            exact ⟨v, hv, List.mem_map.mpr ⟨rest, hrest, rfl⟩⟩

theorem getD_map_range (n : Nat) (f : Nat → Nat) {x : Nat} (hx : x < n) :
    ((List.range n).map f).getD x 0 = f x := by
  induction n generalizing x with
  | zero => exact absurd hx (Nat.not_lt_zero _)
  | succ m ih =>
      rw [List.range_succ, List.map_append, List.map_singleton]
      cases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hx) with
      | inl hlt =>
          rw [getD_append_left _ _ x 0 (by simp [hlt])]
          exact ih hlt
      | inr heq =>
          subst heq
          have hlen : ((List.range x).map f).length = x := by simp
          have e := getD_append_singleton_eq ((List.range x).map f) (f x) 0
          rw [hlen] at e
          exact e

/-- Check whether `cs` is a valid `N`-coloring of `0..n-1` separating all pairs in `es`. -/
def validColoringBool (N n : Nat) (es : List (Nat × Nat)) (cs : List Nat) : Bool :=
  (cs.length == n) && cs.all (fun v => decide (v < N)) &&
    es.all (fun e => cs.getD e.1 0 != cs.getD e.2 0)

/-- Executable test whether `(u, v)` can be separated by some valid `N`-coloring of `es` on `0..n-1`. -/
def canSeparateBool (N n : Nat) (es : List (Nat × Nat)) (u v : Nat) : Bool :=
  (allBoundedLists N n).any (fun cs => validColoringBool N n es cs && (cs.getD u 0 != cs.getD v 0))

theorem canSeparateBool_iff (N n : Nat) (es : List (Nat × Nat))
    (hes_lt : ∀ e ∈ es, e.1 < n ∧ e.2 < n) {u v : Nat} (hu : u < n) (hv : v < n) :
    canSeparateBool N n es u v = true ↔
      ∃ c : Nat → Nat, (∀ x, x < n → c x < N) ∧ (∀ e ∈ es, c e.1 ≠ c e.2) ∧ c u ≠ c v := by
  unfold canSeparateBool validColoringBool
  rw [List.any_eq_true]
  constructor
  · rintro ⟨cs, hmem, hcond⟩
    obtain ⟨hlen, hall⟩ := (mem_allBoundedLists_iff N n cs).mp hmem
    simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true, decide_eq_true_eq, bne_iff_ne] at hcond
    obtain ⟨⟨⟨_, _⟩, hes⟩, huv⟩ := hcond
    refine ⟨fun x => cs.getD x 0, ?_, ?_, huv⟩
    · intro x hx
      exact hall (cs.getD x 0) (getD_mem_of_lt cs x 0 (by omega))
    · intro e he
      exact hes e he
  · rintro ⟨c, hc, hes, huv⟩
    let cs := (List.range n).map c
    refine ⟨cs, (mem_allBoundedLists_iff N n cs).mpr ⟨by simp [cs], fun w hw => ?_⟩, ?_⟩
    · obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hw
      exact hc x (List.mem_range.mp hx)
    · simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true, decide_eq_true_eq, bne_iff_ne]
      refine ⟨⟨⟨by simp [cs], fun w hw => ?_⟩, fun e he => ?_⟩, ?_⟩
      · obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hw
        exact hc x (List.mem_range.mp hx)
      · have hlt := hes_lt e he
        rw [getD_map_range n c hlt.1, getD_map_range n c hlt.2]
        exact hes e he
      · rw [getD_map_range n c hu, getD_map_range n c hv]
        exact huv

/-- Adaptive `N`-coloring adversary producing `(T, F_in)` after `k` steps of `pol`. -/
def advRun (N n : Nat) (pol : Proto) : Nat → Tr × List (Nat × Nat)
  | 0 => ([], [])
  | k + 1 =>
      let prev := advRun N n pol k
      let T := prev.1
      let es := prev.2
      match pol T with
      | none => (T, es)
      | some (u, v) =>
          if u = v then
            (T ++ [(u, v, true)], es)
          else if u < n ∧ v < n then
            if canSeparateBool N n es u v then
              (T ++ [(u, v, false)], (u, v) :: es)
            else
              (T ++ [(u, v, true)], es)
          else
            (T ++ [(u, v, false)], es)

/-- Extend a `< N` coloring on `0..n-1` to all `Nat` by mapping `z ≥ n` to `N + z`. -/
def extActor (N n : Nat) (c : Nat → Nat) (z : Nat) : Nat :=
  if z < n then c z else N + z

theorem consistent_runP_of_advRun (N n : Nat) (pol : Proto) (k : Nat) (p : Nat → Nat)
    (hcons : Consistent (advRun N n pol k).1 p) :
    runP pol p k = (advRun N n pol k).1 := by
  induction k with
  | zero => rfl
  | succ m ih =>
      unfold advRun at hcons ⊢
      dsimp only at hcons ⊢
      have hm_cons : Consistent (advRun N n pol m).1 p := by
        cases hpol : pol (advRun N n pol m).1 with
        | none => rw [hpol] at hcons; exact hcons
        | some pr =>
            rcases pr with ⟨u, v⟩
            rw [hpol] at hcons
            dsimp only at hcons
            split at hcons
            · exact fun e he => hcons e (List.mem_append_left _ he)
            · split at hcons
              · split at hcons <;> exact fun e he => hcons e (List.mem_append_left _ he)
              · exact fun e he => hcons e (List.mem_append_left _ he)
      have hrm := ih hm_cons
      cases hpol : pol (advRun N n pol m).1 with
      | none =>
          have hpol' : pol (runP pol p m) = none := by rw [hrm]; exact hpol
          rw [run_succ_none hpol', hrm]
      | some pr =>
          rcases pr with ⟨u, v⟩
          have hpol' : pol (runP pol p m) = some (u, v) := by rw [hrm]; exact hpol
          rw [run_succ_some hpol', hrm]
          rw [hpol] at hcons
          dsimp only at hcons ⊢
          split at hcons
          · next heq =>
              rw [if_pos heq]
              have hdec := hcons (u, v, true) (List.mem_append_right _ (List.mem_singleton_self _))
              dsimp only [answer]
              rw [hdec]
          · next hne =>
              rw [if_neg hne]
              split at hcons
              · next hlt =>
                  rw [if_pos hlt]
                  split at hcons
                  · next hsep =>
                      rw [if_pos hsep]
                      have hdec := hcons (u, v, false) (List.mem_append_right _ (List.mem_singleton_self _))
                      dsimp only [answer]
                      rw [hdec]
                  · next hsep =>
                      rw [if_neg hsep]
                      have hdec := hcons (u, v, true) (List.mem_append_right _ (List.mem_singleton_self _))
                      dsimp only [answer]
                      rw [hdec]
              · next hlt =>
                  rw [if_neg hlt]
                  have hdec := hcons (u, v, false) (List.mem_append_right _ (List.mem_singleton_self _))
                  dsimp only [answer]
                  rw [hdec]

theorem advRun_spec {N n : Nat} (hN : 1 ≤ N) (pol : Proto) (k : Nat) :
    let res := advRun N n pol k
    res.1.length ≤ k ∧
    res.2.length ≤ res.1.length ∧
    (∀ e ∈ res.2, e.1 < n ∧ e.2 < n ∧ e.1 ≠ e.2) ∧
    (∃ c : Nat → Nat, (∀ x, x < n → c x < N) ∧ ∀ e ∈ res.2, c e.1 ≠ c e.2) ∧
    (∀ c : Nat → Nat, (∀ x, x < n → c x < N) → (∀ e ∈ res.2, c e.1 ≠ c e.2) →
      Consistent res.1 (extActor N n c)) := by
  induction k with
  | zero =>
      refine ⟨Nat.le_refl 0, Nat.le_refl 0, (fun _ h => by cases h), ?_, ?_⟩
      · exact ⟨fun _ => 0, fun _ _ => hN, fun _ h => by cases h⟩
      · intro _ _ _ _ hm; cases hm
  | succ m ih =>
      obtain ⟨ih_len, ih_flen, ih_lt, ih_ex, ih_cons⟩ := ih
      unfold advRun
      dsimp only
      cases hpol : pol (advRun N n pol m).1 with
      | none =>
          exact ⟨Nat.le_trans ih_len (Nat.le_succ _), ih_flen, ih_lt, ih_ex, ih_cons⟩
      | some pr =>
          rcases pr with ⟨u, v⟩
          dsimp only
          by_cases huv : u = v
          · rw [if_pos huv]
            refine ⟨?_, ?_, ih_lt, ih_ex, ?_⟩
            · rw [List.length_append, List.length_singleton]; exact Nat.succ_le_succ ih_len
            · rw [List.length_append, List.length_singleton]; exact Nat.le_trans ih_flen (Nat.le_succ _)
            · intro c hc hes e hm
              rcases List.mem_append.mp hm with h1 | h1
              · exact ih_cons c hc hes e h1
              · rw [List.mem_singleton.mp h1, huv]
                exact decide_eq_true rfl
          · rw [if_neg huv]
            by_cases hbd : u < n ∧ v < n
            · rw [if_pos hbd]
              by_cases hsep : canSeparateBool N n (advRun N n pol m).2 u v = true
              · rw [if_pos hsep]
                have hes_lt : ∀ e ∈ (advRun N n pol m).2, e.1 < n ∧ e.2 < n :=
                  fun e he => ⟨(ih_lt e he).1, (ih_lt e he).2.1⟩
                obtain ⟨c0, hc0, hes0, huv0⟩ :=
                  (canSeparateBool_iff N n (advRun N n pol m).2 hes_lt hbd.1 hbd.2).mp hsep
                refine ⟨?_, ?_, ?_, ?_, ?_⟩
                · rw [List.length_append, List.length_singleton]; exact Nat.succ_le_succ ih_len
                · rw [List.length_cons, List.length_append, List.length_singleton]
                  exact Nat.succ_le_succ ih_flen
                · intro e he
                  cases List.mem_cons.mp he with
                  | inl hhead => rw [hhead]; exact ⟨hbd.1, hbd.2, huv⟩
                  | inr htail => exact ih_lt e htail
                · refine ⟨c0, hc0, fun e he => ?_⟩
                  cases List.mem_cons.mp he with
                  | inl hhead => rw [hhead]; exact huv0
                  | inr htail => exact hes0 e htail
                · intro c hc hes e hm
                  rcases List.mem_append.mp hm with h1 | h1
                  · exact ih_cons c hc (fun e' he' => hes e' (List.mem_cons_of_mem _ he')) e h1
                  · rw [List.mem_singleton.mp h1]
                    have hne : extActor N n c u ≠ extActor N n c v := by
                      unfold extActor
                      rw [if_pos hbd.1, if_pos hbd.2]
                      exact hes (u, v) (List.mem_cons_self)
                    exact decide_eq_false hne
              · rw [if_neg hsep]
                have hes_lt : ∀ e ∈ (advRun N n pol m).2, e.1 < n ∧ e.2 < n :=
                  fun e he => ⟨(ih_lt e he).1, (ih_lt e he).2.1⟩
                refine ⟨?_, ?_, ih_lt, ih_ex, ?_⟩
                · rw [List.length_append, List.length_singleton]; exact Nat.succ_le_succ ih_len
                · rw [List.length_append, List.length_singleton]; exact Nat.le_trans ih_flen (Nat.le_succ _)
                · intro c hc hes e hm
                  rcases List.mem_append.mp hm with h1 | h1
                  · exact ih_cons c hc hes e h1
                  · rw [List.mem_singleton.mp h1]
                    have heq_c : c u = c v := by
                      cases Nat.decEq (c u) (c v) with
                      | isTrue h => exact h
                      | isFalse hne_c =>
                          exfalso
                          have htrue : canSeparateBool N n (advRun N n pol m).2 u v = true :=
                            (canSeparateBool_iff N n (advRun N n pol m).2 hes_lt hbd.1 hbd.2).mpr
                              ⟨c, hc, hes, hne_c⟩
                          exact hsep htrue
                    have heq_ext : extActor N n c u = extActor N n c v := by
                      unfold extActor
                      rw [if_pos hbd.1, if_pos hbd.2]
                      exact heq_c
                    exact decide_eq_true heq_ext
            · rw [if_neg hbd]
              refine ⟨?_, ?_, ih_lt, ih_ex, ?_⟩
              · rw [List.length_append, List.length_singleton]; exact Nat.succ_le_succ ih_len
              · rw [List.length_append, List.length_singleton]; exact Nat.le_trans ih_flen (Nat.le_succ _)
              · intro c hc hes e hm
                rcases List.mem_append.mp hm with h1 | h1
                · exact ih_cons c hc hes e h1
                · rw [List.mem_singleton.mp h1]
                  have hne_ext : extActor N n c u ≠ extActor N n c v := by
                    unfold extActor
                    by_cases hu : u < n
                    · have hv : ¬ v < n := fun hv => hbd ⟨hu, hv⟩
                      rw [if_pos hu, if_neg hv]
                      have hcu := hc u hu
                      omega
                    · by_cases hv : v < n
                      · rw [if_neg hu, if_pos hv]
                        have hcv := hc v hv
                        omega
                      · rw [if_neg hu, if_neg hv]
                        exact fun e => huv (Nat.add_left_cancel e)
                  exact decide_eq_false hne_ext

/-- A coloring `c` is surjective onto `0..N-1` on `0..n-1`. -/
def SurjOn (N n : Nat) (c : Nat → Nat) : Prop :=
  ∀ col, col < N → ∃ x, x < n ∧ c x = col

theorem surjOn_to_exactlyClasses {N n : Nat} {c : Nat → Nat}
    (hc : ∀ x, x < n → c x < N) (hsurj : SurjOn N n c) :
    ExactlyClasses N n (extActor N n c) := by
  unfold ExactlyClasses information valueCount
  have hext : ∀ x ∈ List.range n, sig [extActor N n c] x = [c x] := by
    intro x hx
    simp only [sig, extActor, List.map_cons, List.map_nil]
    rw [if_pos (List.mem_range.mp hx)]
  have hsub1 : dd ((List.range n).map (sig [extActor N n c])) ⊆ (List.range N).map (fun v => [v]) := by
    intro s hs
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp ((mem_dd _ s).mp hs)
    rw [hext x hx]
    exact List.mem_map.mpr ⟨c x, List.mem_range.mpr (hc x (List.mem_range.mp hx)), rfl⟩
  have hsub2 : (List.range N).map (fun v => [v]) ⊆ dd ((List.range n).map (sig [extActor N n c])) := by
    intro s hs
    obtain ⟨col, hcol, rfl⟩ := List.mem_map.mp hs
    obtain ⟨x, hx, hcx⟩ := hsurj col (List.mem_range.mp hcol)
    have hmem : sig [extActor N n c] x ∈ (List.range n).map (sig [extActor N n c]) :=
      List.mem_map.mpr ⟨x, List.mem_range.mpr hx, rfl⟩
    have hdd := (mem_dd _ _).mpr hmem
    rw [hext x (List.mem_range.mpr hx), hcx] at hdd
    exact hdd
  have hnd2 : ((List.range N).map (fun v => [v])).Nodup :=
    nodup_map_range N (fun v => [v]) (fun i j hij _ e => Nat.ne_of_lt hij (List.cons.inj e).1)
  have h1 := nodup_length_le (nodup_dd _) hsub1
  have h2 := nodup_length_le hnd2 hsub2
  rw [List.length_map, List.length_range] at h1 h2
  exact Nat.le_antisymm h1 h2

def missingColors (N n : Nat) (c : Nat → Nat) : List Nat :=
  (List.range N).filter (fun col => !(List.range n).any (fun x => decide (c x = col)))

theorem missingColors_nil_iff (N n : Nat) (c : Nat → Nat) :
    missingColors N n c = [] ↔ SurjOn N n c := by
  unfold missingColors SurjOn
  constructor
  · intro h col hcol
    cases hany : (List.range n).any (fun x => decide (c x = col)) with
    | true =>
        obtain ⟨x, hx, heq⟩ := List.any_eq_true.mp hany
        exact ⟨x, List.mem_range.mp hx, of_decide_eq_true heq⟩
    | false =>
        exfalso
        have hmem : col ∈ (List.range N).filter (fun col => !(List.range n).any (fun x => decide (c x = col))) :=
          List.mem_filter.mpr ⟨List.mem_range.mpr hcol, by simp [hany]⟩
        rw [h] at hmem
        cases hmem
  · intro h
    cases hf : (List.range N).filter (fun col => !(List.range n).any (fun x => decide (c x = col))) with
    | nil => rfl
    | cons col _ =>
        exfalso
        have hmem : col ∈ (List.range N).filter (fun col => !(List.range n).any (fun x => decide (c x = col))) := by
          rw [hf]; exact List.Mem.head _
        obtain ⟨hcol, hnone⟩ := List.mem_filter.mp hmem
        obtain ⟨x, hx, hcx⟩ := h col (List.mem_range.mp hcol)
        have hany : (List.range n).any (fun z => decide (c z = col)) = true :=
          List.any_eq_true.mpr ⟨x, List.mem_range.mpr hx, decide_eq_true hcx⟩
        rw [hany] at hnone
        cases hnone

theorem exists_surj_coloring {N n : Nat} (hNn : N ≤ n) (es : List (Nat × Nat))
    (hes_lt : ∀ e ∈ es, e.1 < n ∧ e.2 < n)
    (c0 : Nat → Nat) (hc0 : ∀ x, x < n → c0 x < N) (hes0 : ∀ e ∈ es, c0 e.1 ≠ c0 e.2) :
    ∃ c : Nat → Nat, (∀ x, x < n → c x < N) ∧ (∀ e ∈ es, c e.1 ≠ c e.2) ∧ SurjOn N n c := by
  suffices hfuel : ∀ fuel c, (missingColors N n c).length ≤ fuel →
      (∀ x, x < n → c x < N) → (∀ e ∈ es, c e.1 ≠ c e.2) →
      ∃ c' : Nat → Nat, (∀ x, x < n → c' x < N) ∧ (∀ e ∈ es, c' e.1 ≠ c' e.2) ∧ SurjOn N n c' by
    exact hfuel (missingColors N n c0).length c0 (Nat.le_refl _) hc0 hes0
  intro fuel
  induction fuel with
  | zero =>
      intro c hlen hc hes
      have hnil : missingColors N n c = [] := by
        cases hm : missingColors N n c with
        | nil => rfl
        | cons _ _ => rw [hm] at hlen; simp at hlen
      exact ⟨c, hc, hes, (missingColors_nil_iff N n c).mp hnil⟩
  | succ m ih =>
      intro c hlen hc hes
      cases hm : missingColors N n c with
      | nil => exact ⟨c, hc, hes, (missingColors_nil_iff N n c).mp hm⟩
      | cons col rest =>
          have hcol_mem : col ∈ missingColors N n c := by rw [hm]; exact List.Mem.head _
          obtain ⟨hcol_r, hcol_none⟩ := List.mem_filter.mp hcol_mem
          have hcol : col < N := List.mem_range.mp hcol_r
          have hnot : ∀ x, x < n → c x ≠ col := by
            intro x hx heq
            have hany : (List.range n).any (fun z => decide (c z = col)) = true :=
              List.any_eq_true.mpr ⟨x, List.mem_range.mpr hx, decide_eq_true heq⟩
            rw [hany] at hcol_none
            cases hcol_none
          have hrepeat : ∃ pr ∈ allPairs n, c pr.1 = c pr.2 := by
            cases hany : (allPairs n).any (fun pr => decide (c pr.1 = c pr.2)) with
            | true =>
                obtain ⟨pr, hpm, hpe⟩ := List.any_eq_true.mp hany
                exact ⟨pr, hpm, of_decide_eq_true hpe⟩
            | false =>
                exfalso
                have hdist : ∀ i j, i < j → j < n → c i ≠ c j := by
                  intro i j hij hj heq
                  have hm : (allPairs n).any (fun pr => decide (c pr.1 = c pr.2)) = true :=
                    List.any_eq_true.mpr ⟨(i, j), (mem_allPairs i j n).mpr ⟨hij, hj⟩, decide_eq_true heq⟩
                  rw [hm] at hany
                  cases hany
                have hnd : ((List.range n).map (fun x => [c x])).Nodup :=
                  nodup_map_range n (fun x => [c x]) (fun i j hij hj e => hdist i j hij hj (List.cons.inj e).1)
                have hsub : (List.range n).map (fun x => [c x]) ⊆
                    del [col] ((List.range N).map (fun v => [v])) := by
                  intro s hs
                  obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hs
                  apply mem_del_of_ne (fun e => hnot x (List.mem_range.mp hx) (List.cons.inj e).1)
                  exact List.mem_map.mpr ⟨c x, List.mem_range.mpr (hc x (List.mem_range.mp hx)), rfl⟩
                have hmem_col : [col] ∈ (List.range N).map (fun v => [v]) :=
                  List.mem_map.mpr ⟨col, List.mem_range.mpr hcol, rfl⟩
                have hle1 := nodup_length_le hnd hsub
                have hle2 := length_del_of_mem hmem_col
                rw [List.length_map, List.length_range] at hle1
                rw [List.length_map, List.length_range] at hle2
                omega
          obtain ⟨⟨x, y⟩, hpr_mem, hcexy⟩ := hrepeat
          obtain ⟨hxy, hyn⟩ := (mem_allPairs x y n).mp hpr_mem
          have hxn : x < n := Nat.lt_trans hxy hyn
          let c' : Nat → Nat := fun z => if z = x then col else c z
          have hc' : ∀ z, z < n → c' z < N := by
            intro z hz
            dsimp only [c']
            by_cases hzx : z = x
            · rw [if_pos hzx]; exact hcol
            · rw [if_neg hzx]; exact hc z hz
          have hes' : ∀ e ∈ es, c' e.1 ≠ c' e.2 := by
            intro e he heq
            have hel := hes_lt e he
            dsimp only [c'] at heq
            by_cases h1 : e.1 = x
            · rw [if_pos h1] at heq
              by_cases h2 : e.2 = x
              · exact hes e he (by rw [h1, h2])
              · rw [if_neg h2] at heq
                exact hnot e.2 hel.2 heq.symm
            · by_cases h2 : e.2 = x
              · rw [if_neg h1, if_pos h2] at heq
                exact hnot e.1 hel.1 heq
              · rw [if_neg h1, if_neg h2] at heq
                exact hes e he heq
          have hmiss_sub : (missingColors N n c').map (fun v => [v]) ⊆
              del [col] ((missingColors N n c).map (fun v => [v])) := by
            intro s hs
            obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hs
            have hw_f := List.mem_filter.mp hw
            have hne_col : w ≠ col := by
              intro hweq
              subst hweq
              have hany : (List.range n).any (fun z => decide (c' z = w)) = true :=
                List.any_eq_true.mpr ⟨x, List.mem_range.mpr hxn, decide_eq_true (if_pos rfl)⟩
              rw [hany] at hw_f
              cases hw_f.2
            apply mem_del_of_ne (fun e => hne_col (List.cons.inj e).1)
            refine List.mem_map.mpr ⟨w, List.mem_filter.mpr ⟨hw_f.1, ?_⟩, rfl⟩
            cases hb : (List.range n).any (fun z => decide (c z = w)) with
            | false => decide
            | true =>
                exfalso
                obtain ⟨z, hz, hcz⟩ := List.any_eq_true.mp hb
                have hcz' : c z = w := of_decide_eq_true hcz
                have hmem_c' : ∃ z' < n, c' z' = w := by
                  by_cases hzx : z = x
                  · refine ⟨y, hyn, ?_⟩
                    dsimp only [c']
                    rw [if_neg (Nat.ne_of_gt hxy), ← hcexy, ← hzx, hcz']
                  · refine ⟨z, List.mem_range.mp hz, ?_⟩
                    dsimp only [c']
                    rw [if_neg hzx, hcz']
                obtain ⟨z', hz', hcz''⟩ := hmem_c'
                have hany' : (List.range n).any (fun u => decide (c' u = w)) = true :=
                  List.any_eq_true.mpr ⟨z', List.mem_range.mpr hz', decide_eq_true hcz''⟩
                rw [hany'] at hw_f
                cases hw_f.2
          have hnd_miss : ((missingColors N n c').map (fun v => [v])).Nodup := by
            have hnd_r : (missingColors N n c').Nodup := by
              unfold missingColors
              exact List.Pairwise.filter _ (nodup_range_n N)
            exact List.Pairwise.map _ (fun a b hab e => hab (List.cons.inj e).1) hnd_r
          have hle1 := nodup_length_le hnd_miss hmiss_sub
          have hmem_miss : [col] ∈ (missingColors N n c).map (fun v => [v]) :=
            List.mem_map.mpr ⟨col, hcol_mem, rfl⟩
          have hle2 := length_del_of_mem hmem_miss
          rw [List.length_map] at hle1 hle2
          have hlen' : (missingColors N n c').length ≤ m := by omega
          exact ih c' hlen' hc' hes'

def classMembersFrom (xs : List Nat) (c : Nat → Nat) (i : Nat) : List Nat :=
  xs.filter (fun x => decide (c x = i))

theorem sum_classMembers_aux (N : Nat) (c : Nat → Nat) (xs : List Nat)
    (hxs : ∀ x ∈ xs, c x < N) :
    (List.range N).foldl (fun acc i => acc + (classMembersFrom xs c i).length) 0 = xs.length := by
  induction xs with
  | nil =>
      simp only [classMembersFrom, List.filter_nil, List.length_nil]
      clear hxs
      induction N with
      | zero => rfl
      | succ m ih => rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil, Nat.add_zero, ih]
  | cons a as ih =>
      have ha : c a < N := hxs a (List.Mem.head _)
      have has : ∀ x ∈ as, c x < N := fun x hx => hxs x (List.Mem.tail _ hx)
      have hsplit : ∀ i : Nat,
          (classMembersFrom (a :: as) c i).length =
            (if c a = i then 1 else 0) + (classMembersFrom as c i).length := by
        intro i
        unfold classMembersFrom
        rw [List.filter_cons]
        by_cases hai : c a = i
        · rw [if_pos (decide_eq_true hai), if_pos hai, List.length_cons]
          omega
        · rw [if_neg (by rw [decide_eq_false hai]; decide), if_neg hai]
          omega
      have hrew : (List.range N).foldl (fun acc i => acc + (classMembersFrom (a :: as) c i).length) 0 =
          (List.range N).foldl
            (fun acc i => acc + ((if c a = i then 1 else 0) + (classMembersFrom as c i).length)) 0 := by
        clear ih ha has
        suffices hgen : ∀ init,
            (List.range N).foldl (fun acc i => acc + (classMembersFrom (a :: as) c i).length) init =
              (List.range N).foldl
                (fun acc i => acc + ((if c a = i then 1 else 0) + (classMembersFrom as c i).length)) init from
          hgen 0
        intro init
        induction (List.range N) generalizing init with
        | nil => rfl
        | cons u us ihu =>
            simp only [List.foldl_cons, hsplit u]
            exact ihu _
      rw [hrew, foldl_add_split, foldl_range_indicator N (c a) ha, ih has]
      simp [Nat.add_comm]

def linksBetweenFrom (es : List (Nat × Nat)) (c : Nat → Nat) (i j : Nat) : List (Nat × Nat) :=
  es.filter (fun e => decide ((c e.1 = i ∧ c e.2 = j) ∨ (c e.1 = j ∧ c e.2 = i)))

theorem foldl_allPairs_indicator (N u v : Nat) (hu : u < N) (hv : v < N) (hne : u ≠ v) :
    (allPairs N).foldl
      (fun acc pr => acc + if (u = pr.1 ∧ v = pr.2) ∨ (u = pr.2 ∧ v = pr.1) then 1 else 0) 0 = 1 := by
  let ind : Nat × Nat → Nat := fun pr =>
    if (u = pr.1 ∧ v = pr.2) ∨ (u = pr.2 ∧ v = pr.1) then 1 else 0
  have hind_all : ∀ prs : List (Nat × Nat), prs.Nodup →
      (∀ pr ∈ prs, pr.1 < pr.2) →
      ((min u v, max u v) ∈ prs → prs.foldl (fun acc pr => acc + ind pr) 0 = 1) ∧
      ((min u v, max u v) ∉ prs → prs.foldl (fun acc pr => acc + ind pr) 0 = 0) := by
    intro prs hnd hord
    induction prs with
    | nil => exact ⟨(fun hm => by cases hm), (fun _ => rfl)⟩
    | cons a as ih =>
        have hnd' := List.nodup_cons.mp hnd
        have ih' := ih hnd'.2 (fun pr hpr => hord pr (List.Mem.tail _ hpr))
        have ha_lt := hord a (List.Mem.head _)
        have hmatch_iff : ind a = 1 ↔ a = (min u v, max u v) := by
          dsimp only [ind]
          constructor
          · intro h
            by_cases hcond : (u = a.1 ∧ v = a.2) ∨ (u = a.2 ∧ v = a.1)
            · rcases hcond with ⟨h1, h2⟩ | ⟨h1, h2⟩
              · have hlt : u < v := h1 ▸ h2 ▸ ha_lt
                ext
                · rw [← h1, Nat.min_eq_left (Nat.le_of_lt hlt)]
                · rw [← h2, Nat.max_eq_right (Nat.le_of_lt hlt)]
              · have hlt : v < u := h1 ▸ h2 ▸ ha_lt
                ext
                · rw [← h2, Nat.min_eq_right (Nat.le_of_lt hlt)]
                · rw [← h1, Nat.max_eq_left (Nat.le_of_lt hlt)]
            · rw [if_neg hcond] at h; cases h
          · intro ha_eq
            rw [ha_eq]
            cases Nat.lt_or_gt_of_ne hne with
            | inl hlt =>
                rw [Nat.min_eq_left (Nat.le_of_lt hlt), Nat.max_eq_right (Nat.le_of_lt hlt)]
                rw [if_pos (Or.inl ⟨rfl, rfl⟩)]
            | inr hgt =>
                rw [Nat.min_eq_right (Nat.le_of_lt hgt), Nat.max_eq_left (Nat.le_of_lt hgt)]
                rw [if_pos (Or.inr ⟨rfl, rfl⟩)]
        have hind_zero : ind a = 0 ↔ a ≠ (min u v, max u v) := by
          dsimp only [ind]
          by_cases hcond : (u = a.1 ∧ v = a.2) ∨ (u = a.2 ∧ v = a.1)
          · have heq := hmatch_iff.mp (if_pos hcond)
            rw [if_pos hcond]
            constructor
            · intro h0; cases h0
            · intro hne'; exact absurd heq hne'
          · rw [if_neg hcond]
            constructor
            · intro _ e
              have h1 := hmatch_iff.mpr e
              dsimp only [ind] at h1
              rw [if_neg hcond] at h1
              cases h1
            · intro _; rfl
        constructor
        · intro hmem
          simp only [List.foldl_cons, Nat.zero_add]
          rw [foldl_add_init as ind (ind a)]
          cases List.mem_cons.mp hmem with
          | inl ha_eq =>
              have hnot : (min u v, max u v) ∉ as := fun hm => hnd'.1 (ha_eq ▸ hm)
              rw [hmatch_iff.mpr ha_eq.symm, ih'.2 hnot]
          | inr htail =>
              have hne_a : a ≠ (min u v, max u v) := fun e => hnd'.1 (e ▸ htail)
              rw [hind_zero.mpr hne_a, ih'.1 htail]
        · intro hnot
          simp only [List.foldl_cons, Nat.zero_add]
          rw [foldl_add_init as ind (ind a)]
          have hne_a : a ≠ (min u v, max u v) := fun e => hnot (e ▸ List.Mem.head _)
          have hnot_as : (min u v, max u v) ∉ as := fun hm => hnot (List.Mem.tail _ hm)
          rw [hind_zero.mpr hne_a, ih'.2 hnot_as]
  have hmem_pair : (min u v, max u v) ∈ allPairs N := by
    apply (mem_allPairs _ _ N).mpr
    cases Nat.lt_or_gt_of_ne hne with
    | inl hlt =>
        rw [Nat.min_eq_left (Nat.le_of_lt hlt), Nat.max_eq_right (Nat.le_of_lt hlt)]
        exact ⟨hlt, hv⟩
    | inr hgt =>
        rw [Nat.min_eq_right (Nat.le_of_lt hgt), Nat.max_eq_left (Nat.le_of_lt hgt)]
        exact ⟨hgt, hu⟩
  exact (hind_all (allPairs N) (allPairs_nodup N)
    (fun pr hpr => ((mem_allPairs pr.1 pr.2 N).mp hpr).1)).1 hmem_pair

theorem sum_linksBetween (N n : Nat) (c : Nat → Nat) (es : List (Nat × Nat))
    (hc : ∀ x, x < n → c x < N) (hes_lt : ∀ e ∈ es, e.1 < n ∧ e.2 < n)
    (hes : ∀ e ∈ es, c e.1 ≠ c e.2) :
    (allPairs N).foldl (fun acc pr => acc + (linksBetweenFrom es c pr.1 pr.2).length) 0 = es.length := by
  induction es with
  | nil =>
      simp only [linksBetweenFrom, List.filter_nil, List.length_nil]
      clear hc hes_lt hes
      induction (allPairs N) with
      | nil => rfl
      | cons pr rest ih =>
          simp only [List.foldl_cons, Nat.zero_add]
          rw [foldl_add_init rest (fun _ => 0) 0, ih]
  | cons e rest ih =>
      have hel := hes_lt e (List.Mem.head _)
      have hec := hes e (List.Mem.head _)
      have hrest := ih (fun e' hm => hes_lt e' (List.Mem.tail _ hm))
        (fun e' hm => hes e' (List.Mem.tail _ hm))
      have hsplit : ∀ pr : Nat × Nat,
          (linksBetweenFrom (e :: rest) c pr.1 pr.2).length =
            (if (c e.1 = pr.1 ∧ c e.2 = pr.2) ∨ (c e.1 = pr.2 ∧ c e.2 = pr.1) then 1 else 0) +
              (linksBetweenFrom rest c pr.1 pr.2).length := by
        intro pr
        unfold linksBetweenFrom
        rw [List.filter_cons]
        by_cases hcond : (c e.1 = pr.1 ∧ c e.2 = pr.2) ∨ (c e.1 = pr.2 ∧ c e.2 = pr.1)
        · rw [if_pos (decide_eq_true hcond), if_pos hcond, List.length_cons]
          omega
        · rw [if_neg (by rw [decide_eq_false hcond]; decide), if_neg hcond]
          omega
      have hrew : (allPairs N).foldl (fun acc pr => acc + (linksBetweenFrom (e :: rest) c pr.1 pr.2).length) 0 =
          (allPairs N).foldl (fun acc pr => acc +
            ((if (c e.1 = pr.1 ∧ c e.2 = pr.2) ∨ (c e.1 = pr.2 ∧ c e.2 = pr.1) then 1 else 0) +
              (linksBetweenFrom rest c pr.1 pr.2).length)) 0 := by
        suffices hgen : ∀ init,
            (allPairs N).foldl (fun acc pr => acc + (linksBetweenFrom (e :: rest) c pr.1 pr.2).length) init =
              (allPairs N).foldl (fun acc pr => acc +
                ((if (c e.1 = pr.1 ∧ c e.2 = pr.2) ∨ (c e.1 = pr.2 ∧ c e.2 = pr.1) then 1 else 0) +
                  (linksBetweenFrom rest c pr.1 pr.2).length)) init from
          hgen 0
        intro init
        induction (allPairs N) generalizing init with
        | nil => rfl
        | cons u us ihu =>
            simp only [List.foldl_cons, hsplit u]
            exact ihu _
      rw [hrew, foldl_add_split,
        foldl_allPairs_indicator N (c e.1) (c e.2) (hc e.1 hel.1) (hc e.2 hel.2) hec, hrest]
      simp [Nat.add_comm]

theorem foldl_range_const (k v : Nat) :
    (List.range k).foldl (fun acc _ => acc + v) 0 = k * v := by
  induction k with
  | zero => simp
  | succ m ih =>
      rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil, ih]
      simp only [Nat.add_mul, Nat.one_mul]

theorem sum_pair_sizes (N : Nat) (f : Nat → Nat) :
    (allPairs N).foldl (fun acc pr => acc + (f pr.1 + f pr.2)) 0 =
      (N - 1) * (List.range N).foldl (fun acc i => acc + f i) 0 := by
  induction N with
  | zero => rfl
  | succ m ih =>
      show (allPairs m ++ (List.range m).map (fun a => (a, m))).foldl
          (fun acc pr => acc + (f pr.1 + f pr.2)) 0 =
        m * (List.range (m + 1)).foldl (fun acc i => acc + f i) 0
      rw [List.foldl_append,
        foldl_add_init ((List.range m).map (fun a => (a, m))) (fun (pr : Nat × Nat) => f pr.1 + f pr.2) _,
        ih]
      have hmap : ((List.range m).map (fun a => (a, m))).foldl (fun acc pr => acc + (f pr.1 + f pr.2)) 0 =
          (List.range m).foldl (fun acc a => acc + f a) 0 + m * f m := by
        have hrew : ((List.range m).map (fun a => (a, m))).foldl (fun acc pr => acc + (f pr.1 + f pr.2)) 0 =
            (List.range m).foldl (fun acc a => acc + (f a + f m)) 0 := by
          clear ih
          suffices hgen : ∀ (ls : List Nat) (init : Nat),
              (ls.map (fun a => (a, m))).foldl (fun acc pr => acc + (f pr.1 + f pr.2)) init =
                ls.foldl (fun acc a => acc + (f a + f m)) init from hgen (List.range m) 0
          intro ls
          induction ls with
          | nil => intro _; rfl
          | cons a as iha => intro init; exact iha _
        rw [hrew, foldl_add_split, foldl_range_const]
      rw [hmap, List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
      cases m with
      | zero => simp
      | succ k =>
          simp only [Nat.add_sub_cancel, Nat.add_mul, Nat.mul_add, Nat.one_mul]
          omega

theorem mem_of_mem_del {a s : List Nat} : ∀ {l : List (List Nat)}, s ∈ del a l → s ∈ l
  | [], h => by cases h
  | b :: t, h => by
      unfold del at h
      by_cases hb : b = a
      · rw [if_pos hb] at h; exact List.Mem.tail _ h
      · rw [if_neg hb] at h
        cases List.mem_cons.mp h with
        | inl hsb => rw [hsb]; exact List.Mem.head _
        | inr hst => exact List.Mem.tail _ (mem_of_mem_del hst)

theorem ne_of_mem_del_nodup {a s : List Nat} :
    ∀ {l : List (List Nat)}, l.Nodup → s ∈ del a l → s ≠ a
  | [], _, h => by cases h
  | b :: t, hnd, h => by
      have hnd' := List.nodup_cons.mp hnd
      unfold del at h
      by_cases hb : b = a
      · rw [if_pos hb] at h
        intro hsa
        exact hnd'.1 (hb ▸ hsa ▸ h)
      · rw [if_neg hb] at h
        cases List.mem_cons.mp h with
        | inl hsb => rw [hsb]; exact hb
        | inr hst => exact ne_of_mem_del_nodup hnd'.2 hst

theorem nodup_del_of_nodup {a : List Nat} : ∀ {l : List (List Nat)}, l.Nodup → (del a l).Nodup
  | [], h => h
  | b :: t, hnd => by
      have hnd' := List.nodup_cons.mp hnd
      unfold del
      by_cases hb : b = a
      · rw [if_pos hb]; exact hnd'.2
      · rw [if_neg hb]
        exact List.nodup_cons.mpr ⟨fun hm => hnd'.1 (mem_of_mem_del hm), nodup_del_of_nodup hnd'.2⟩

theorem numClasses_cls_ge (V : List Nat) (T : Tr) (hnd : V.Nodup) :
    V.length ≤ (dd (V.map (fun z => [cls T z]))).length + T.length := by
  induction T with
  | nil =>
      simp only [List.length_nil, Nat.add_zero]
      have hsub : V.map (fun z => [z]) ⊆ dd (V.map (fun z => [cls [] z])) := by
        intro s hs
        exact (mem_dd _ s).mpr hs
      have hnd_v : (V.map (fun z => [z])).Nodup :=
        List.Pairwise.map _ (fun a b hab e => hab (List.cons.inj e).1) hnd
      have hle := nodup_length_le hnd_v hsub
      rw [List.length_map] at hle
      exact hle
  | cons e rest ih =>
      rcases e with ⟨u, v, b⟩
      cases b with
      | false =>
          have hlen_eq : (dd (V.map (fun z => [cls ((u, v, false) :: rest) z]))).length =
              (dd (V.map (fun z => [cls rest z]))).length := by
            congr 1
          rw [hlen_eq, List.length_cons]
          omega
      | true =>
          have hstep_le : (dd (V.map (fun z => [cls rest z]))).length ≤
              (dd (V.map (fun z => [cls ((u, v, true) :: rest) z]))).length + 1 := by
            let dRest := dd (V.map (fun z => [cls rest z]))
            let dNew := dd (V.map (fun z => [cls ((u, v, true) :: rest) z]))
            have htrans : ∀ s, s ∈ dRest → s ≠ [cls rest v] → s ∈ dNew := by
              intro s hs hsne
              obtain ⟨z, hz, rfl⟩ := List.mem_map.mp ((mem_dd _ s).mp hs)
              have hzne : cls rest z ≠ cls rest v := fun e => hsne (by rw [e])
              have hcl : cls ((u, v, true) :: rest) z = cls rest z := by
                dsimp only [cls]
                rw [if_pos rfl, if_neg hzne]
              apply (mem_dd _ _).mpr
              rw [← hcl]
              exact List.mem_map.mpr ⟨z, hz, rfl⟩
            by_cases hmem : [cls rest v] ∈ dRest
            · have hsub : del [cls rest v] dRest ⊆ dNew := by
                intro s hs
                exact htrans s (mem_of_mem_del hs) (ne_of_mem_del_nodup (nodup_dd _) hs)
              have hle := nodup_length_le (nodup_del_of_nodup (nodup_dd _)) hsub
              have hdel := length_del_of_mem hmem
              dsimp only [dRest, dNew] at hle hdel
              omega
            · have hsub : dRest ⊆ dNew := by
                intro s hs
                exact htrans s hs (fun e => hmem (e ▸ hs))
              have hle := nodup_length_le (nodup_dd _) hsub
              dsimp only [dRest, dNew] at hle
              omega
          rw [List.length_cons]
          omega

theorem two_le_dd_implies_distinct {V : List Nat} {f : Nat → Nat}
    (hlen : 2 ≤ (dd (V.map (fun z => [f z]))).length) :
    ∃ v0 ∈ V, ∃ v1 ∈ V, f v0 ≠ f v1 := by
  cases hd : dd (V.map (fun z => [f z])) with
  | nil => rw [hd] at hlen; cases hlen
  | cons s0 rest =>
      cases rest with
      | nil => rw [hd] at hlen; simp at hlen
      | cons s1 tail =>
          have hnd := nodup_dd (V.map (fun z => [f z]))
          rw [hd] at hnd
          have hne_s : s0 ≠ s1 := fun e => (List.nodup_cons.mp hnd).1 (e ▸ List.Mem.head _)
          have hs0 : s0 ∈ V.map (fun z => [f z]) := (mem_dd _ s0).mp (hd ▸ List.Mem.head _)
          have hs1 : s1 ∈ V.map (fun z => [f z]) :=
            (mem_dd _ s1).mp (hd ▸ List.Mem.tail _ (List.Mem.head _))
          obtain ⟨v0, hv0, rfl⟩ := List.mem_map.mp hs0
          obtain ⟨v1, hv1, rfl⟩ := List.mem_map.mp hs1
          exact ⟨v0, hv0, v1, hv1, fun h => hne_s (by rw [h])⟩

/-- Chartrand-Geller structural lemma: any valid `N`-coloring (`2 ≤ N ≤ n`) on a link list with
    strictly fewer than `atMostNBound N n` links yields two distinct valid `N`-colorings that
    disagree on some pair in `0..n-1` (and both are surjective onto `0..N-1` whenever `N < n`). -/
theorem two_colorings_of_few_links {N n : Nat} (_hN2 : 2 ≤ N) (hNn : N ≤ n)
    (es : List (Nat × Nat)) (hes_lt : ∀ e ∈ es, e.1 < n ∧ e.2 < n ∧ e.1 ≠ e.2)
    (hfew : es.length < atMostNBound N n)
    (c0 : Nat → Nat) (hc0 : ∀ x, x < n → c0 x < N) (hes0 : ∀ e ∈ es, c0 e.1 ≠ c0 e.2) :
    ∃ c1 c2 : Nat → Nat,
      (∀ x, x < n → c1 x < N) ∧ (∀ x, x < n → c2 x < N) ∧
      (∀ e ∈ es, c1 e.1 ≠ c1 e.2) ∧ (∀ e ∈ es, c2 e.1 ≠ c2 e.2) ∧
      (∃ x y, x < n ∧ y < n ∧ c1 x = c1 y ∧ c2 x ≠ c2 y) ∧
      (N < n → SurjOn N n c1 ∧ SurjOn N n c2) := by
  have hes_lt2 : ∀ e ∈ es, e.1 < n ∧ e.2 < n := fun e he => ⟨(hes_lt e he).1, (hes_lt e he).2.1⟩
  obtain ⟨c, hc, hes, hsurj⟩ := exists_surj_coloring hNn es hes_lt2 c0 hc0 hes0
  let C := fun i => classMembersFrom (List.range n) c i
  have hC_pos : ∀ pr ∈ allPairs N, 1 ≤ (C pr.1).length + (C pr.2).length := by
    intro pr hpr
    obtain ⟨hij, hj⟩ := (mem_allPairs pr.1 pr.2 N).mp hpr
    obtain ⟨x, hx, hcx⟩ := hsurj pr.1 (Nat.lt_trans hij hj)
    have hxC : x ∈ C pr.1 := List.mem_filter.mpr ⟨List.mem_range.mpr hx, decide_eq_true hcx⟩
    have hlen : 0 < (C pr.1).length := List.length_pos_of_mem hxC
    omega
  have hsum_C : (List.range N).foldl (fun acc i => acc + (C i).length) 0 = n := by
    have h := sum_classMembers_aux N c (List.range n) (fun x hx => hc x (List.mem_range.mp hx))
    rw [List.length_range] at h
    exact h
  have hsum_thresh :
      (allPairs N).foldl (fun acc pr => acc + ((C pr.1).length + (C pr.2).length - 1)) 0 =
        atMostNBound N n := by
    have h1 := foldl_add_sub_one (allPairs N) (fun pr => (C pr.1).length + (C pr.2).length) hC_pos
    have h2 := sum_pair_sizes N (fun i => (C i).length)
    rw [hsum_C] at h2
    have h3 := allPairs_length N
    have h4 := two_mul_choose2 N
    have h2' : (allPairs N).length = N * (N - 1) / 2 := by omega
    have hN_mul : (N - 1) * n = N * (N - 1) + (n - N) * (N - 1) := by
      have hsub : n = N + (n - N) := by omega
      calc (N - 1) * n = (N - 1) * (N + (n - N)) := by rw [← hsub]
        _ = (N - 1) * N + (N - 1) * (n - N) := Nat.mul_add _ _ _
        _ = N * (N - 1) + (n - N) * (N - 1) := by rw [Nat.mul_comm (N - 1) N, Nat.mul_comm (N - 1) (n - N)]
    unfold atMostNBound
    omega
  have hsum_E :
      (allPairs N).foldl (fun acc pr => acc + (linksBetweenFrom es c pr.1 pr.2).length) 0 =
        es.length :=
    sum_linksBetween N n c es hc hes_lt2 hes
  have hlt_sums :
      (allPairs N).foldl (fun acc pr => acc + (linksBetweenFrom es c pr.1 pr.2).length) 0 <
        (allPairs N).foldl (fun acc pr => acc + ((C pr.1).length + (C pr.2).length - 1)) 0 := by
    rw [hsum_E, hsum_thresh]
    exact hfew
  obtain ⟨⟨i, j⟩, hpr_mem, hij_lt⟩ := foldl_add_lt_implies_exists (allPairs N) _ _ hlt_sums
  obtain ⟨hij, hjN⟩ := (mem_allPairs i j N).mp hpr_mem
  have hiN : i < N := Nat.lt_trans hij hjN
  let Ci := C i
  let Cj := C j
  let esij := linksBetweenFrom es c i j
  let V := Ci ++ Cj
  let Tij := esij.map (fun e => (e.1, e.2, true))
  have hCi_nd : Ci.Nodup := List.Pairwise.filter _ (nodup_range_n n)
  have hCj_nd : Cj.Nodup := List.Pairwise.filter _ (nodup_range_n n)
  have hV_nd : V.Nodup := by
    rw [List.nodup_append]
    refine ⟨hCi_nd, hCj_nd, ?_⟩
    intro a ha b hb heq
    subst heq
    have ha_c := of_decide_eq_true (List.mem_filter.mp ha).2
    have hb_c := of_decide_eq_true (List.mem_filter.mp hb).2
    omega
  have hge_cls := numClasses_cls_ge V Tij hV_nd
  have hV_len : V.length = Ci.length + Cj.length := List.length_append
  have hT_len : Tij.length = esij.length := List.length_map _
  have h2dd : 2 ≤ (dd (V.map (fun z => [cls Tij z]))).length := by
    change esij.length < Ci.length + Cj.length - 1 at hij_lt
    omega
  obtain ⟨v0, hv0, v1, hv1, hvne⟩ := two_le_dd_implies_distinct h2dd
  let H : Nat → Bool := fun z => decide (cls Tij z = cls Tij v0)
  have hHv0 : H v0 = true := decide_eq_true rfl
  have hHv1 : H v1 = false := decide_eq_false hvne.symm
  have hH_link : ∀ e ∈ esij, H e.1 = H e.2 := by
    intro e he
    have hmem_t : (e.1, e.2, true) ∈ Tij := List.mem_map.mpr ⟨e, he, rfl⟩
    have hcl := cls_merges_mem_true hmem_t
    dsimp only [H]
    rw [hcl]
  have hCi_ne : ∃ a0 ∈ Ci, True := by
    obtain ⟨a0, ha0n, hca0⟩ := hsurj i hiN
    exact ⟨a0, List.mem_filter.mpr ⟨List.mem_range.mpr ha0n, decide_eq_true hca0⟩, trivial⟩
  have hCj_ne : ∃ b0 ∈ Cj, True := by
    obtain ⟨b0, hb0n, hcb0⟩ := hsurj j hjN
    exact ⟨b0, List.mem_filter.mpr ⟨List.mem_range.mpr hb0n, decide_eq_true hcb0⟩, trivial⟩
  by_cases hnot_ij :
      (∃ a ∈ Ci, H a = false) ∨ (∃ b ∈ Cj, H b = true)
  · by_cases hnot_ji :
        (∃ a ∈ Ci, H a = true) ∨ (∃ b ∈ Cj, H b = false)
    · -- General component swap `i ↔ j` on `H` leaves both `i` and `j` inhabited
      let c2 : Nat → Nat := fun z =>
        if z < n ∧ H z = true then
          (if c z = i then j else if c z = j then i else c z)
        else c z
      have hc2 : ∀ x, x < n → c2 x < N := by
        intro x hx
        dsimp only [c2]
        by_cases hH : x < n ∧ H x = true
        · rw [if_pos hH]
          by_cases hxi : c x = i
          · rw [if_pos hxi]; exact hjN
          · rw [if_neg hxi]
            by_cases hxj : c x = j
            · rw [if_pos hxj]; exact hiN
            · rw [if_neg hxj]; exact hc x hx
        · rw [if_neg hH]; exact hc x hx
      have hes2 : ∀ e ∈ es, c2 e.1 ≠ c2 e.2 := by
        intro e he heq
        have hel := hes_lt e he
        have hec := hes e he
        by_cases heij : (c e.1 = i ∧ c e.2 = j) ∨ (c e.1 = j ∧ c e.2 = i)
        · have he_mem : e ∈ esij := List.mem_filter.mpr ⟨he, decide_eq_true heij⟩
          have hHe := hH_link e he_mem
          cases hHval : H e.1 with
          | true =>
              have hHval2 : H e.2 = true := hHe ▸ hHval
              have hc2_1 : c2 e.1 = if c e.1 = i then j else if c e.1 = j then i else c e.1 := by
                dsimp only [c2]; rw [if_pos ⟨hel.1, hHval⟩]
              have hc2_2 : c2 e.2 = if c e.2 = i then j else if c e.2 = j then i else c e.2 := by
                dsimp only [c2]; rw [if_pos ⟨hel.2.1, hHval2⟩]
              rw [hc2_1, hc2_2] at heq
              rcases heij with ⟨h1, h2⟩ | ⟨h1, h2⟩
              · rw [h1, h2, if_pos rfl, if_neg (Nat.ne_of_gt hij), if_pos rfl] at heq
                exact Nat.ne_of_lt hij heq.symm
              · rw [h1, h2, if_neg (Nat.ne_of_gt hij), if_pos rfl, if_pos rfl] at heq
                exact Nat.ne_of_lt hij heq
          | false =>
              have hHval2 : H e.2 = false := hHe ▸ hHval
              have hc2_1 : c2 e.1 = c e.1 := by
                dsimp only [c2]; rw [if_neg (fun h => by rw [h.2] at hHval; cases hHval)]
              have hc2_2 : c2 e.2 = c e.2 := by
                dsimp only [c2]; rw [if_neg (fun h => by rw [h.2] at hHval2; cases hHval2)]
              rw [hc2_1, hc2_2] at heq
              exact hec heq
        · have hnot_both : ¬ ((c e.1 = i ∨ c e.1 = j) ∧ (c e.2 = i ∨ c e.2 = j)) := by
            intro ⟨h1, h2⟩
            rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2
            · exact hec (h1.trans h2.symm)
            · exact heij (Or.inl ⟨h1, h2⟩)
            · exact heij (Or.inr ⟨h1, h2⟩)
            · exact hec (h1.trans h2.symm)
          have hin : ∀ z, z < n → (c2 z = i ∨ c2 z = j ↔ c z = i ∨ c z = j) := by
            intro z hz
            dsimp only [c2]
            by_cases hH : z < n ∧ H z = true
            · rw [if_pos hH]
              by_cases hzi : c z = i
              · rw [if_pos hzi]; simp [hzi]
              · rw [if_neg hzi]
                by_cases hzj : c z = j
                · rw [if_pos hzj]; simp [hzj]
                · rw [if_neg hzj]
            · rw [if_neg hH]
          have hout : ∀ z, z < n → c z ≠ i → c z ≠ j → c2 z = c z := by
            intro z _ hzi hzj
            dsimp only [c2]
            by_cases hH : z < n ∧ H z = true
            · rw [if_pos hH, if_neg hzi, if_neg hzj]
            · rw [if_neg hH]
          by_cases h1in : c e.1 = i ∨ c e.1 = j
          · have h2out : c e.2 ≠ i ∧ c e.2 ≠ j :=
              ⟨fun h2 => hnot_both ⟨h1in, Or.inl h2⟩, fun h2 => hnot_both ⟨h1in, Or.inr h2⟩⟩
            have h1' := (hin e.1 hel.1).mpr h1in
            have h2' := hout e.2 hel.2.1 h2out.1 h2out.2
            rw [heq, h2'] at h1'
            rcases h1' with h1' | h1'
            · exact h2out.1 h1'
            · exact h2out.2 h1'
          · have h1out : c e.1 ≠ i ∧ c e.1 ≠ j :=
              ⟨fun h1 => h1in (Or.inl h1), fun h1 => h1in (Or.inr h1)⟩
            have h1' := hout e.1 hel.1 h1out.1 h1out.2
            by_cases h2in : c e.2 = i ∨ c e.2 = j
            · have h2' := (hin e.2 hel.2.1).mpr h2in
              rw [← heq, h1'] at h2'
              rcases h2' with h2' | h2'
              · exact h1out.1 h2'
              · exact h1out.2 h2'
            · have h2out : c e.2 ≠ i ∧ c e.2 ≠ j :=
                ⟨fun h2 => h2in (Or.inl h2), fun h2 => h2in (Or.inr h2)⟩
              have h2' := hout e.2 hel.2.1 h2out.1 h2out.2
              rw [h1', h2'] at heq
              exact hec heq
      have hsurj2 : SurjOn N n c2 := by
        intro col hcol
        by_cases hcoli : col = i
        · subst hcoli
          rcases hnot_ij with ⟨a, ha, hHa⟩ | ⟨b, hb, hHb⟩
          · have ha_f := List.mem_filter.mp ha
            have han := List.mem_range.mp ha_f.1
            have hca : c a = col := of_decide_eq_true ha_f.2
            refine ⟨a, han, ?_⟩
            dsimp only [c2]
            rw [if_neg (fun h => by rw [h.2] at hHa; cases hHa), hca]
          · have hb_f := List.mem_filter.mp hb
            have hbn := List.mem_range.mp hb_f.1
            have hcb : c b = j := of_decide_eq_true hb_f.2
            refine ⟨b, hbn, ?_⟩
            dsimp only [c2]
            rw [if_pos ⟨hbn, hHb⟩, hcb, if_neg (Nat.ne_of_gt hij), if_pos rfl]
        · by_cases hcolj : col = j
          · subst hcolj
            rcases hnot_ji with ⟨a, ha, hHa⟩ | ⟨b, hb, hHb⟩
            · have ha_f := List.mem_filter.mp ha
              have han := List.mem_range.mp ha_f.1
              have hca : c a = i := of_decide_eq_true ha_f.2
              refine ⟨a, han, ?_⟩
              dsimp only [c2]
              rw [if_pos ⟨han, hHa⟩, hca, if_pos rfl]
            · have hb_f := List.mem_filter.mp hb
              have hbn := List.mem_range.mp hb_f.1
              have hcb : c b = col := of_decide_eq_true hb_f.2
              refine ⟨b, hbn, ?_⟩
              dsimp only [c2]
              rw [if_neg (fun h => by rw [h.2] at hHb; cases hHb), hcb]
          · obtain ⟨x, hx, hcx⟩ := hsurj col hcol
            refine ⟨x, hx, ?_⟩
            dsimp only [c2]
            by_cases hH : x < n ∧ H x = true
            · rw [if_pos hH, hcx, if_neg hcoli, if_neg hcolj]
            · rw [if_neg hH, hcx]
      have hdiff : ∃ x y, x < n ∧ y < n ∧ c x = c y ∧ c2 x ≠ c2 y := by
        have hmem_v : ∀ w ∈ V, w < n ∧ (c w = i ∨ c w = j) := by
          intro w hw
          rcases List.mem_append.mp hw with hwi | hwj
          · have hf := List.mem_filter.mp hwi
            exact ⟨List.mem_range.mp hf.1, Or.inl (of_decide_eq_true hf.2)⟩
          · have hf := List.mem_filter.mp hwj
            exact ⟨List.mem_range.mp hf.1, Or.inr (of_decide_eq_true hf.2)⟩
        obtain ⟨hv0n, hv0c⟩ := hmem_v v0 hv0
        obtain ⟨hv1n, hv1c⟩ := hmem_v v1 hv1
        by_cases hceq : c v0 = c v1
        · refine ⟨v0, v1, hv0n, hv1n, hceq, ?_⟩
          have hc2_0 : c2 v0 = if c v0 = i then j else if c v0 = j then i else c v0 := by
            dsimp only [c2]; rw [if_pos ⟨hv0n, hHv0⟩]
          have hc2_1 : c2 v1 = c v1 := by
            dsimp only [c2]; rw [if_neg (fun h => by rw [h.2] at hHv1; cases hHv1)]
          rw [hc2_0, hc2_1]
          rcases hv0c with hv0i | hv0j
          · rw [hv0i, if_pos rfl, ← hceq, hv0i]; exact Nat.ne_of_gt hij
          · rw [hv0j, if_neg (Nat.ne_of_gt hij), if_pos rfl, ← hceq, hv0j]; exact Nat.ne_of_lt hij
        · rcases hv0c with hv0i | hv0j <;> rcases hv1c with hv1i | hv1j
          · exact absurd (hv0i.trans hv1i.symm) hceq
          · rcases hnot_ij with ⟨a, ha, hHa⟩ | ⟨b, hb, hHb⟩
            · have ha_f := List.mem_filter.mp ha
              have han := List.mem_range.mp ha_f.1
              have hca : c a = i := of_decide_eq_true ha_f.2
              refine ⟨v0, a, hv0n, han, hv0i.trans hca.symm, ?_⟩
              have hc2_0 : c2 v0 = j := by
                dsimp only [c2]; rw [if_pos ⟨hv0n, hHv0⟩, hv0i, if_pos rfl]
              have hc2_a : c2 a = i := by
                dsimp only [c2]; rw [if_neg (fun h => by rw [h.2] at hHa; cases hHa), hca]
              rw [hc2_0, hc2_a]; exact Nat.ne_of_gt hij
            · have hb_f := List.mem_filter.mp hb
              have hbn := List.mem_range.mp hb_f.1
              have hcb : c b = j := of_decide_eq_true hb_f.2
              refine ⟨b, v1, hbn, hv1n, hcb.trans hv1j.symm, ?_⟩
              have hc2_b : c2 b = i := by
                dsimp only [c2]; rw [if_pos ⟨hbn, hHb⟩, hcb, if_neg (Nat.ne_of_gt hij), if_pos rfl]
              have hc2_1 : c2 v1 = j := by
                dsimp only [c2]; rw [if_neg (fun h => by rw [h.2] at hHv1; cases hHv1), hv1j]
              rw [hc2_b, hc2_1]; exact Nat.ne_of_lt hij
          · rcases hnot_ji with ⟨a, ha, hHa⟩ | ⟨b, hb, hHb⟩
            · have ha_f := List.mem_filter.mp ha
              have han := List.mem_range.mp ha_f.1
              have hca : c a = i := of_decide_eq_true ha_f.2
              refine ⟨a, v1, han, hv1n, hca.trans hv1i.symm, ?_⟩
              have hc2_a : c2 a = j := by
                dsimp only [c2]; rw [if_pos ⟨han, hHa⟩, hca, if_pos rfl]
              have hc2_1 : c2 v1 = i := by
                dsimp only [c2]; rw [if_neg (fun h => by rw [h.2] at hHv1; cases hHv1), hv1i]
              rw [hc2_a, hc2_1]; exact Nat.ne_of_gt hij
            · have hb_f := List.mem_filter.mp hb
              have hbn := List.mem_range.mp hb_f.1
              have hcb : c b = j := of_decide_eq_true hb_f.2
              refine ⟨v0, b, hv0n, hbn, hv0j.trans hcb.symm, ?_⟩
              have hc2_0 : c2 v0 = i := by
                dsimp only [c2]; rw [if_pos ⟨hv0n, hHv0⟩, hv0j, if_neg (Nat.ne_of_gt hij), if_pos rfl]
              have hc2_b : c2 b = j := by
                dsimp only [c2]; rw [if_neg (fun h => by rw [h.2] at hHb; cases hHb), hcb]
              rw [hc2_0, hc2_b]; exact Nat.ne_of_lt hij
          · exact absurd (hv0j.trans hv1j.symm) hceq
      exact ⟨c, c2, hc, hc2, hes, hes2, hdiff, fun _ => ⟨hsurj, hsurj2⟩⟩
    · -- `hnot_ji` false: `H` is `false` on all of `Ci` and `true` on all of `Cj`, so `esij = []`
      have h_no_links : esij = [] := by
        cases h_es : esij with
        | nil => rfl
        | cons e _ =>
            exfalso
            have he_mem : e ∈ esij := by rw [h_es]; exact List.Mem.head _
            have hHe := hH_link e he_mem
            have hel := hes_lt e (List.mem_filter.mp he_mem).1
            have hec := of_decide_eq_true (List.mem_filter.mp he_mem).2
            have hAllCi : ∀ a ∈ Ci, H a = false := fun a ha => by
              cases h : H a with
              | false => rfl
              | true => exact absurd (Or.inl ⟨a, ha, h⟩) hnot_ji
            have hAllCj : ∀ b ∈ Cj, H b = true := fun b hb => by
              cases h : H b with
              | true => rfl
              | false => exact absurd (Or.inr ⟨b, hb, h⟩) hnot_ji
            rcases hec with ⟨h1, h2⟩ | ⟨h1, h2⟩
            · have ha := hAllCi e.1 (List.mem_filter.mpr ⟨List.mem_range.mpr hel.1, decide_eq_true h1⟩)
              have hb := hAllCj e.2 (List.mem_filter.mpr ⟨List.mem_range.mpr hel.2.1, decide_eq_true h2⟩)
              rw [ha, hb] at hHe; cases hHe
            · have hb := hAllCj e.1 (List.mem_filter.mpr ⟨List.mem_range.mpr hel.1, decide_eq_true h1⟩)
              have ha := hAllCi e.2 (List.mem_filter.mpr ⟨List.mem_range.mpr hel.2.1, decide_eq_true h2⟩)
              rw [hb, ha] at hHe; cases hHe
      -- Factor out the zero-link swap/merge cleanly
      by_cases hltNn : N < n
      · have hex_big : ∃ k < N, 2 ≤ (C k).length := by
          cases hany : (List.range N).any (fun k => decide (2 ≤ (C k).length)) with
          | true =>
              obtain ⟨k, hk, hle⟩ := List.any_eq_true.mp hany
              exact ⟨k, List.mem_range.mp hk, of_decide_eq_true hle⟩
          | false =>
              exfalso
              have hall : ∀ k ∈ List.range N, (C k).length ≤ 1 := by
                intro k hk
                cases Nat.lt_or_ge 1 (C k).length with
                | inr hle => exact hle
                | inl hgt =>
                    have hm : (List.range N).any (fun k => decide (2 ≤ (C k).length)) = true :=
                      List.any_eq_true.mpr ⟨k, hk, decide_eq_true (by omega)⟩
                    rw [hm] at hany
                    cases hany
              have hsum_le := foldl_add_le_of_le (List.range N) (fun k => (C k).length) (fun _ => 1) hall
              rw [hsum_C, foldl_add_one, List.length_range] at hsum_le
              omega
        obtain ⟨k, hkN, hk_len⟩ := hex_big
        have hCk_nd : (C k).Nodup := List.Pairwise.filter _ (nodup_range_n n)
        obtain ⟨w1, hw1, w2, hw2, hwne⟩ : ∃ w1 ∈ C k, ∃ w2 ∈ C k, w1 ≠ w2 := by
          cases hck : C k with
          | nil => rw [hck] at hk_len; simp at hk_len
          | cons a as =>
              cases as with
              | nil => rw [hck] at hk_len; simp at hk_len
              | cons b bs =>
                  rw [hck] at hCk_nd
                  have hne_ab : a ≠ b := fun e => (List.nodup_cons.mp hCk_nd).1 (e ▸ List.Mem.head _)
                  exact ⟨a, List.Mem.head _, b, List.Mem.tail _ (List.Mem.head _), hne_ab⟩
        have hw1_lt := List.mem_range.mp (List.mem_filter.mp hw1).1
        have hw2_lt := List.mem_range.mp (List.mem_filter.mp hw2).1
        have hcw1 : c w1 = k := of_decide_eq_true (List.mem_filter.mp hw1).2
        have hcw2 : c w2 = k := of_decide_eq_true (List.mem_filter.mp hw2).2
        have hno_ij_es : ∀ e ∈ es, ¬ ((c e.1 = i ∧ c e.2 = j) ∨ (c e.1 = j ∧ c e.2 = i)) := by
          intro e he hpair
          have hm : e ∈ esij := List.mem_filter.mpr ⟨he, decide_eq_true hpair⟩
          rw [h_no_links] at hm
          cases hm
        by_cases hki : k = i
        · subst hki
          let c2 : Nat → Nat := fun z => if z = w1 then j else c z
          refine ⟨c, c2, hc, ?_, hes, ?_, ⟨w1, w2, hw1_lt, hw2_lt, hcw1.trans hcw2.symm, ?_⟩,
            fun _ => ⟨hsurj, ?_⟩⟩
          · intro x hx
            dsimp only [c2]
            by_cases h : x = w1
            · rw [if_pos h]; exact hjN
            · rw [if_neg h]; exact hc x hx
          · intro e he heq
            have hel := hes_lt e he
            dsimp only [c2] at heq
            by_cases h1 : e.1 = w1
            · rw [if_pos h1] at heq
              by_cases h2 : e.2 = w1
              · exact (hes_lt e he).2.2 (h1.trans h2.symm)
              · rw [if_neg h2] at heq
                exact hno_ij_es e he (Or.inl ⟨h1 ▸ hcw1, heq.symm⟩)
            · by_cases h2 : e.2 = w1
              · rw [if_neg h1, if_pos h2] at heq
                exact hno_ij_es e he (Or.inr ⟨heq, h2 ▸ hcw1⟩)
              · rw [if_neg h1, if_neg h2] at heq
                exact hes e he heq
          · dsimp only [c2]; rw [if_pos rfl, if_neg hwne.symm, hcw2]; exact Nat.ne_of_gt hij
          · intro col hcol
            by_cases hcolk : col = k
            · subst hcolk
              exact ⟨w2, hw2_lt, by dsimp only [c2]; rw [if_neg hwne.symm, hcw2]⟩
            · obtain ⟨x, hx, hcx⟩ := hsurj col hcol
              have hxw1 : x ≠ w1 := fun h => hcolk (hcx.symm.trans (h ▸ hcw1))
              exact ⟨x, hx, by dsimp only [c2]; rw [if_neg hxw1, hcx]⟩
        · by_cases hkj : k = j
          · subst hkj
            let c2 : Nat → Nat := fun z => if z = w1 then i else c z
            refine ⟨c, c2, hc, ?_, hes, ?_, ⟨w1, w2, hw1_lt, hw2_lt, hcw1.trans hcw2.symm, ?_⟩,
              fun _ => ⟨hsurj, ?_⟩⟩
            · intro x hx
              dsimp only [c2]
              by_cases h : x = w1
              · rw [if_pos h]; exact hiN
              · rw [if_neg h]; exact hc x hx
            · intro e he heq
              dsimp only [c2] at heq
              by_cases h1 : e.1 = w1
              · rw [if_pos h1] at heq
                by_cases h2 : e.2 = w1
                · exact (hes_lt e he).2.2 (h1.trans h2.symm)
                · rw [if_neg h2] at heq
                  exact hno_ij_es e he (Or.inr ⟨h1 ▸ hcw1, heq.symm⟩)
              · by_cases h2 : e.2 = w1
                · rw [if_neg h1, if_pos h2] at heq
                  exact hno_ij_es e he (Or.inl ⟨heq, h2 ▸ hcw1⟩)
                · rw [if_neg h1, if_neg h2] at heq
                  exact hes e he heq
            · dsimp only [c2]; rw [if_pos rfl, if_neg hwne.symm, hcw2]; exact Nat.ne_of_lt hij
            · intro col hcol
              by_cases hcolk : col = k
              · subst hcolk
                exact ⟨w2, hw2_lt, by dsimp only [c2]; rw [if_neg hwne.symm, hcw2]⟩
              · obtain ⟨x, hx, hcx⟩ := hsurj col hcol
                have hxw1 : x ≠ w1 := fun h => hcolk (hcx.symm.trans (h ▸ hcw1))
                exact ⟨x, hx, by dsimp only [c2]; rw [if_neg hxw1, hcx]⟩
          · let c2 : Nat → Nat := fun z => if z = w1 then i else if c z = i then j else c z
            refine ⟨c, c2, hc, ?_, hes, ?_, ⟨w1, w2, hw1_lt, hw2_lt, hcw1.trans hcw2.symm, ?_⟩,
              fun _ => ⟨hsurj, ?_⟩⟩
            · intro x hx
              dsimp only [c2]
              by_cases h1 : x = w1
              · rw [if_pos h1]; exact hiN
              · rw [if_neg h1]
                by_cases h2 : c x = i
                · rw [if_pos h2]; exact hjN
                · rw [if_neg h2]; exact hc x hx
            · intro e he heq
              dsimp only [c2] at heq
              by_cases h1 : e.1 = w1
              · rw [if_pos h1] at heq
                by_cases h2 : e.2 = w1
                · exact (hes_lt e he).2.2 (h1.trans h2.symm)
                · rw [if_neg h2] at heq
                  by_cases h2i : c e.2 = i
                  · rw [if_pos h2i] at heq; exact Nat.ne_of_lt hij heq
                  · rw [if_neg h2i] at heq; exact h2i heq.symm
              · rw [if_neg h1] at heq
                by_cases h2 : e.2 = w1
                · rw [if_pos h2] at heq
                  by_cases h1i : c e.1 = i
                  · rw [if_pos h1i] at heq; exact Nat.ne_of_gt hij heq
                  · rw [if_neg h1i] at heq; exact h1i heq
                · rw [if_neg h2] at heq
                  by_cases h1i : c e.1 = i <;> by_cases h2i : c e.2 = i
                  · exact hes e he (h1i.trans h2i.symm)
                  · rw [if_pos h1i, if_neg h2i] at heq
                    exact hno_ij_es e he (Or.inl ⟨h1i, heq.symm⟩)
                  · rw [if_neg h1i, if_pos h2i] at heq
                    exact hno_ij_es e he (Or.inr ⟨heq, h2i⟩)
                  · rw [if_neg h1i, if_neg h2i] at heq
                    exact hes e he heq
            · dsimp only [c2]; rw [if_pos rfl, if_neg hwne.symm, hcw2, if_neg hki]; exact fun h => hki h.symm
            · intro col hcol
              by_cases hcoli : col = i
              · subst hcoli; exact ⟨w1, hw1_lt, by dsimp only [c2]; rw [if_pos rfl]⟩
              · by_cases hcolk : col = k
                · subst hcolk
                  exact ⟨w2, hw2_lt, by dsimp only [c2]; rw [if_neg hwne.symm, hcw2, if_neg hki]⟩
                · obtain ⟨x, hx, hcx⟩ := hsurj col hcol
                  have hxw1 : x ≠ w1 := fun h => hcolk (hcx.symm.trans (h ▸ hcw1))
                  have hcxi : c x ≠ i := fun h => hcoli (hcx.symm.trans h)
                  exact ⟨x, hx, by dsimp only [c2]; rw [if_neg hxw1, if_neg hcxi, hcx]⟩
      · -- `N = n`: merge `i` into `j`
        obtain ⟨x0, hx0n, hcx0⟩ := hsurj i hiN
        obtain ⟨y0, hy0n, hcy0⟩ := hsurj j hjN
        let c2 : Nat → Nat := fun z => if c z = i then j else c z
        refine ⟨c2, c, ?_, hc, ?_, hes, ⟨x0, y0, hx0n, hy0n, ?_, ?_⟩, fun h => absurd h hltNn⟩
        · intro x hx
          dsimp only [c2]
          by_cases h : c x = i
          · rw [if_pos h]; exact hjN
          · rw [if_neg h]; exact hc x hx
        · intro e he heq
          dsimp only [c2] at heq
          have hno_ij_es : ∀ e ∈ es, ¬ ((c e.1 = i ∧ c e.2 = j) ∨ (c e.1 = j ∧ c e.2 = i)) := by
            intro e' he' hpair
            have hm : e' ∈ esij := List.mem_filter.mpr ⟨he', decide_eq_true hpair⟩
            rw [h_no_links] at hm
            cases hm
          by_cases h1i : c e.1 = i <;> by_cases h2i : c e.2 = i
          · exact hes e he (h1i.trans h2i.symm)
          · rw [if_pos h1i, if_neg h2i] at heq; exact hno_ij_es e he (Or.inl ⟨h1i, heq.symm⟩)
          · rw [if_neg h1i, if_pos h2i] at heq; exact hno_ij_es e he (Or.inr ⟨heq, h2i⟩)
          · rw [if_neg h1i, if_neg h2i] at heq; exact hes e he heq
        · dsimp only [c2]; rw [if_pos hcx0, if_neg (fun h => Nat.ne_of_lt hij (h.symm.trans hcy0)), hcy0]
        · rw [hcx0, hcy0]; exact Nat.ne_of_lt hij
  · -- `hnot_ij` false: `H` is `true` on all of `Ci` and `false` on all of `Cj`, so `esij = []`
    have h_no_links : esij = [] := by
      cases h_es : esij with
      | nil => rfl
      | cons e _ =>
          exfalso
          have he_mem : e ∈ esij := by rw [h_es]; exact List.Mem.head _
          have hHe := hH_link e he_mem
          have hel := hes_lt e (List.mem_filter.mp he_mem).1
          have hec := of_decide_eq_true (List.mem_filter.mp he_mem).2
          have hAllCi : ∀ a ∈ Ci, H a = true := fun a ha => by
            cases h : H a with
            | true => rfl
            | false => exact absurd (Or.inl ⟨a, ha, h⟩) hnot_ij
          have hAllCj : ∀ b ∈ Cj, H b = false := fun b hb => by
            cases h : H b with
            | false => rfl
            | true => exact absurd (Or.inr ⟨b, hb, h⟩) hnot_ij
          rcases hec with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · have ha := hAllCi e.1 (List.mem_filter.mpr ⟨List.mem_range.mpr hel.1, decide_eq_true h1⟩)
            have hb := hAllCj e.2 (List.mem_filter.mpr ⟨List.mem_range.mpr hel.2.1, decide_eq_true h2⟩)
            rw [ha, hb] at hHe; cases hHe
          · have hb := hAllCj e.1 (List.mem_filter.mpr ⟨List.mem_range.mpr hel.1, decide_eq_true h1⟩)
            have ha := hAllCi e.2 (List.mem_filter.mpr ⟨List.mem_range.mpr hel.2.1, decide_eq_true h2⟩)
            rw [hb, ha] at hHe; cases hHe
    -- Exact symmetric zero-link handling
    by_cases hltNn : N < n
    · have hex_big : ∃ k < N, 2 ≤ (C k).length := by
        cases hany : (List.range N).any (fun k => decide (2 ≤ (C k).length)) with
        | true =>
            obtain ⟨k, hk, hle⟩ := List.any_eq_true.mp hany
            exact ⟨k, List.mem_range.mp hk, of_decide_eq_true hle⟩
        | false =>
            exfalso
            have hall : ∀ k ∈ List.range N, (C k).length ≤ 1 := by
              intro k hk
              cases Nat.lt_or_ge 1 (C k).length with
              | inr hle => exact hle
              | inl hgt =>
                  have hm : (List.range N).any (fun k => decide (2 ≤ (C k).length)) = true :=
                    List.any_eq_true.mpr ⟨k, hk, decide_eq_true (by omega)⟩
                  rw [hm] at hany
                  cases hany
            have hsum_le := foldl_add_le_of_le (List.range N) (fun k => (C k).length) (fun _ => 1) hall
            rw [hsum_C, foldl_add_one, List.length_range] at hsum_le
            omega
      obtain ⟨k, hkN, hk_len⟩ := hex_big
      have hCk_nd : (C k).Nodup := List.Pairwise.filter _ (nodup_range_n n)
      obtain ⟨w1, hw1, w2, hw2, hwne⟩ : ∃ w1 ∈ C k, ∃ w2 ∈ C k, w1 ≠ w2 := by
        cases hck : C k with
        | nil => rw [hck] at hk_len; simp at hk_len
        | cons a as =>
            cases as with
            | nil => rw [hck] at hk_len; simp at hk_len
            | cons b bs =>
                rw [hck] at hCk_nd
                have hne_ab : a ≠ b := fun e => (List.nodup_cons.mp hCk_nd).1 (e ▸ List.Mem.head _)
                exact ⟨a, List.Mem.head _, b, List.Mem.tail _ (List.Mem.head _), hne_ab⟩
      have hw1_lt := List.mem_range.mp (List.mem_filter.mp hw1).1
      have hw2_lt := List.mem_range.mp (List.mem_filter.mp hw2).1
      have hcw1 : c w1 = k := of_decide_eq_true (List.mem_filter.mp hw1).2
      have hcw2 : c w2 = k := of_decide_eq_true (List.mem_filter.mp hw2).2
      have hno_ij_es : ∀ e ∈ es, ¬ ((c e.1 = i ∧ c e.2 = j) ∨ (c e.1 = j ∧ c e.2 = i)) := by
        intro e he hpair
        have hm : e ∈ esij := List.mem_filter.mpr ⟨he, decide_eq_true hpair⟩
        rw [h_no_links] at hm
        cases hm
      by_cases hki : k = i
      · subst hki
        let c2 : Nat → Nat := fun z => if z = w1 then j else c z
        refine ⟨c, c2, hc, ?_, hes, ?_, ⟨w1, w2, hw1_lt, hw2_lt, hcw1.trans hcw2.symm, ?_⟩,
          fun _ => ⟨hsurj, ?_⟩⟩
        · intro x hx
          dsimp only [c2]
          by_cases h : x = w1
          · rw [if_pos h]; exact hjN
          · rw [if_neg h]; exact hc x hx
        · intro e he heq
          dsimp only [c2] at heq
          by_cases h1 : e.1 = w1
          · rw [if_pos h1] at heq
            by_cases h2 : e.2 = w1
            · exact (hes_lt e he).2.2 (h1.trans h2.symm)
            · rw [if_neg h2] at heq
              exact hno_ij_es e he (Or.inl ⟨h1 ▸ hcw1, heq.symm⟩)
          · by_cases h2 : e.2 = w1
            · rw [if_neg h1, if_pos h2] at heq
              exact hno_ij_es e he (Or.inr ⟨heq, h2 ▸ hcw1⟩)
            · rw [if_neg h1, if_neg h2] at heq
              exact hes e he heq
        · dsimp only [c2]; rw [if_pos rfl, if_neg hwne.symm, hcw2]; exact Nat.ne_of_gt hij
        · intro col hcol
          by_cases hcolk : col = k
          · subst hcolk
            exact ⟨w2, hw2_lt, by dsimp only [c2]; rw [if_neg hwne.symm, hcw2]⟩
          · obtain ⟨x, hx, hcx⟩ := hsurj col hcol
            have hxw1 : x ≠ w1 := fun h => hcolk (hcx.symm.trans (h ▸ hcw1))
            exact ⟨x, hx, by dsimp only [c2]; rw [if_neg hxw1, hcx]⟩
      · by_cases hkj : k = j
        · subst hkj
          let c2 : Nat → Nat := fun z => if z = w1 then i else c z
          refine ⟨c, c2, hc, ?_, hes, ?_, ⟨w1, w2, hw1_lt, hw2_lt, hcw1.trans hcw2.symm, ?_⟩,
            fun _ => ⟨hsurj, ?_⟩⟩
          · intro x hx
            dsimp only [c2]
            by_cases h : x = w1
            · rw [if_pos h]; exact hiN
            · rw [if_neg h]; exact hc x hx
          · intro e he heq
            dsimp only [c2] at heq
            by_cases h1 : e.1 = w1
            · rw [if_pos h1] at heq
              by_cases h2 : e.2 = w1
              · exact (hes_lt e he).2.2 (h1.trans h2.symm)
              · rw [if_neg h2] at heq
                exact hno_ij_es e he (Or.inr ⟨h1 ▸ hcw1, heq.symm⟩)
            · by_cases h2 : e.2 = w1
              · rw [if_neg h1, if_pos h2] at heq
                exact hno_ij_es e he (Or.inl ⟨heq, h2 ▸ hcw1⟩)
              · rw [if_neg h1, if_neg h2] at heq
                exact hes e he heq
          · dsimp only [c2]; rw [if_pos rfl, if_neg hwne.symm, hcw2]; exact Nat.ne_of_lt hij
          · intro col hcol
            by_cases hcolk : col = k
            · subst hcolk
              exact ⟨w2, hw2_lt, by dsimp only [c2]; rw [if_neg hwne.symm, hcw2]⟩
            · obtain ⟨x, hx, hcx⟩ := hsurj col hcol
              have hxw1 : x ≠ w1 := fun h => hcolk (hcx.symm.trans (h ▸ hcw1))
              exact ⟨x, hx, by dsimp only [c2]; rw [if_neg hxw1, hcx]⟩
        · let c2 : Nat → Nat := fun z => if z = w1 then i else if c z = i then j else c z
          refine ⟨c, c2, hc, ?_, hes, ?_, ⟨w1, w2, hw1_lt, hw2_lt, hcw1.trans hcw2.symm, ?_⟩,
            fun _ => ⟨hsurj, ?_⟩⟩
          · intro x hx
            dsimp only [c2]
            by_cases h1 : x = w1
            · rw [if_pos h1]; exact hiN
            · rw [if_neg h1]
              by_cases h2 : c x = i
              · rw [if_pos h2]; exact hjN
              · rw [if_neg h2]; exact hc x hx
          · intro e he heq
            dsimp only [c2] at heq
            by_cases h1 : e.1 = w1
            · rw [if_pos h1] at heq
              by_cases h2 : e.2 = w1
              · exact (hes_lt e he).2.2 (h1.trans h2.symm)
              · rw [if_neg h2] at heq
                by_cases h2i : c e.2 = i
                · rw [if_pos h2i] at heq; exact Nat.ne_of_lt hij heq
                · rw [if_neg h2i] at heq; exact h2i heq.symm
            · rw [if_neg h1] at heq
              by_cases h2 : e.2 = w1
              · rw [if_pos h2] at heq
                by_cases h1i : c e.1 = i
                · rw [if_pos h1i] at heq; exact Nat.ne_of_gt hij heq
                · rw [if_neg h1i] at heq; exact h1i heq
              · rw [if_neg h2] at heq
                by_cases h1i : c e.1 = i <;> by_cases h2i : c e.2 = i
                · exact hes e he (h1i.trans h2i.symm)
                · rw [if_pos h1i, if_neg h2i] at heq
                  exact hno_ij_es e he (Or.inl ⟨h1i, heq.symm⟩)
                · rw [if_neg h1i, if_pos h2i] at heq
                  exact hno_ij_es e he (Or.inr ⟨heq, h2i⟩)
                · rw [if_neg h1i, if_neg h2i] at heq
                  exact hes e he heq
          · dsimp only [c2]; rw [if_pos rfl, if_neg hwne.symm, hcw2, if_neg hki]; exact fun h => hki h.symm
          · intro col hcol
            by_cases hcoli : col = i
            · subst hcoli; exact ⟨w1, hw1_lt, by dsimp only [c2]; rw [if_pos rfl]⟩
            · by_cases hcolk : col = k
              · subst hcolk
                exact ⟨w2, hw2_lt, by dsimp only [c2]; rw [if_neg hwne.symm, hcw2, if_neg hki]⟩
              · obtain ⟨x, hx, hcx⟩ := hsurj col hcol
                have hxw1 : x ≠ w1 := fun h => hcolk (hcx.symm.trans (h ▸ hcw1))
                have hcxi : c x ≠ i := fun h => hcoli (hcx.symm.trans h)
                exact ⟨x, hx, by dsimp only [c2]; rw [if_neg hxw1, if_neg hcxi, hcx]⟩
    · obtain ⟨x0, hx0n, hcx0⟩ := hsurj i hiN
      obtain ⟨y0, hy0n, hcy0⟩ := hsurj j hjN
      let c2 : Nat → Nat := fun z => if c z = i then j else c z
      refine ⟨c2, c, ?_, hc, ?_, hes, ⟨x0, y0, hx0n, hy0n, ?_, ?_⟩, fun h => absurd h hltNn⟩
      · intro x hx
        dsimp only [c2]
        by_cases h : c x = i
        · rw [if_pos h]; exact hjN
        · rw [if_neg h]; exact hc x hx
      · intro e he heq
        dsimp only [c2] at heq
        have hno_ij_es : ∀ e ∈ es, ¬ ((c e.1 = i ∧ c e.2 = j) ∨ (c e.1 = j ∧ c e.2 = i)) := by
          intro e' he' hpair
          have hm : e' ∈ esij := List.mem_filter.mpr ⟨he', decide_eq_true hpair⟩
          rw [h_no_links] at hm
          cases hm
        by_cases h1i : c e.1 = i <;> by_cases h2i : c e.2 = i
        · exact hes e he (h1i.trans h2i.symm)
        · rw [if_pos h1i, if_neg h2i] at heq; exact hno_ij_es e he (Or.inl ⟨h1i, heq.symm⟩)
        · rw [if_neg h1i, if_pos h2i] at heq; exact hno_ij_es e he (Or.inr ⟨heq, h2i⟩)
        · rw [if_neg h1i, if_neg h2i] at heq; exact hes e he heq
      · dsimp only [c2]; rw [if_pos hcx0, if_neg (fun h => Nat.ne_of_lt hij (h.symm.trans hcy0)), hcy0]
      · rw [hcx0, hcy0]; exact Nat.ne_of_lt hij

/-- **Matching Adaptive Lower Bound (`AtMostClasses N n`):** For all `1 ≤ N ≤ n`, every adaptive
    protocol `pol`, every evaluator rule `rl`, and every probe budget `k < atMostNBound N n`,
    some actor `p` with `AtMostClasses N n p` is not sharply acquired by `rl (runP pol p k)`. -/
theorem at_most_n_lower_bound (N n : Nat) (hN : 1 ≤ N) (hNn : N ≤ n)
    (pol : Proto) (rl : Tr → Eval) (k : Nat) (hk : k < atMostNBound N n) :
    ∃ p : Nat → Nat, AtMostClasses N n p ∧ ¬ Sharp n (rl (runP pol p k)) p := by
  cases Nat.lt_or_ge N 2 with
  | inl hNlt2 =>
      have hN1 : N = 1 := by omega
      subst hN1
      simp [atMostNBound] at hk
  | inr hN2 =>
      obtain ⟨hlen, hflen, hes_lt, ⟨c0, hc0, hes0⟩, hcons⟩ := advRun_spec (n := n) hN pol k
      have hfew : (advRun N n pol k).2.length < atMostNBound N n := by omega
      obtain ⟨c1, c2, hc1, hc2, hes1, hes2, ⟨x, y, hx, hy, hc1eq, hc2ne⟩, _⟩ :=
        two_colorings_of_few_links hN2 hNn (advRun N n pol k).2 hes_lt hfew c0 hc0 hes0
      let p1 := extActor N n c1
      let p2 := extActor N n c2
      have hp1_at : AtMostClasses N n p1 := by
        refine ⟨List.range N, Nat.le_of_eq List.length_range, fun z hz => ?_⟩
        unfold p1 extActor
        rw [if_pos hz]
        exact List.mem_range.mpr (hc1 z hz)
      have hp2_at : AtMostClasses N n p2 := by
        refine ⟨List.range N, Nat.le_of_eq List.length_range, fun z hz => ?_⟩
        unfold p2 extActor
        rw [if_pos hz]
        exact List.mem_range.mpr (hc2 z hz)
      have hrun1 : runP pol p1 k = (advRun N n pol k).1 :=
        consistent_runP_of_advRun N n pol k p1 (hcons c1 hc1 hes1)
      have hrun2 : runP pol p2 k = (advRun N n pol k).1 :=
        consistent_runP_of_advRun N n pol k p2 (hcons c2 hc2 hes2)
      have hp1eq : p1 x = p1 y := by
        unfold p1 extActor; rw [if_pos hx, if_pos hy]; exact hc1eq
      have hp2ne : p2 x ≠ p2 y := by
        unfold p2 extActor; rw [if_pos hx, if_pos hy]; exact hc2ne
      cases hval : rl (advRun N n pol k).1 x y with
      | true =>
          refine ⟨p2, hp2_at, fun hsh => ?_⟩
          rw [hrun2] at hsh
          exact hp2ne ((hsh x hx y hy).mp hval)
      | false =>
          refine ⟨p1, hp1_at, fun hsh => ?_⟩
          rw [hrun1] at hsh
          have ht := (hsh x hx y hy).mpr hp1eq
          rw [hval] at ht
          cases ht

/-- **Matching Adaptive Lower Bound (`ExactlyClasses N n`, `N < n`):** Strictly off the diagonal
    (`1 ≤ N < n`), the `exactly N`-class family has the identical lower bound `atMostNBound N n`,
    complementing `ProbeAcquisition.promised_count_refuted` on the diagonal `N = n`. -/
theorem exactly_n_lower_bound_lt (N n : Nat) (hN : 1 ≤ N) (hNn : N < n)
    (pol : Proto) (rl : Tr → Eval) (k : Nat) (hk : k < atMostNBound N n) :
    ∃ p : Nat → Nat, ExactlyClasses N n p ∧ ¬ Sharp n (rl (runP pol p k)) p := by
  cases Nat.lt_or_ge N 2 with
  | inl hNlt2 =>
      have hN1 : N = 1 := by omega
      subst hN1
      simp [atMostNBound] at hk
  | inr hN2 =>
      obtain ⟨hlen, hflen, hes_lt, ⟨c0, hc0, hes0⟩, hcons⟩ := advRun_spec (n := n) hN pol k
      have hfew : (advRun N n pol k).2.length < atMostNBound N n := by omega
      obtain ⟨c1, c2, hc1, hc2, hes1, hes2, ⟨x, y, hx, hy, hc1eq, hc2ne⟩, hsurj_fn⟩ :=
        two_colorings_of_few_links hN2 (Nat.le_of_lt hNn) (advRun N n pol k).2 hes_lt hfew c0 hc0 hes0
      obtain ⟨hs1, hs2⟩ := hsurj_fn hNn
      let p1 := extActor N n c1
      let p2 := extActor N n c2
      have hp1_ex : ExactlyClasses N n p1 := surjOn_to_exactlyClasses hc1 hs1
      have hp2_ex : ExactlyClasses N n p2 := surjOn_to_exactlyClasses hc2 hs2
      have hrun1 : runP pol p1 k = (advRun N n pol k).1 :=
        consistent_runP_of_advRun N n pol k p1 (hcons c1 hc1 hes1)
      have hrun2 : runP pol p2 k = (advRun N n pol k).1 :=
        consistent_runP_of_advRun N n pol k p2 (hcons c2 hc2 hes2)
      have hp1eq : p1 x = p1 y := by
        unfold p1 extActor; rw [if_pos hx, if_pos hy]; exact hc1eq
      have hp2ne : p2 x ≠ p2 y := by
        unfold p2 extActor; rw [if_pos hx, if_pos hy]; exact hc2ne
      cases hval : rl (advRun N n pol k).1 x y with
      | true =>
          refine ⟨p2, hp2_ex, fun hsh => ?_⟩
          rw [hrun2] at hsh
          exact hp2ne ((hsh x hx y hy).mp hval)
      | false =>
          refine ⟨p1, hp1_ex, fun hsh => ?_⟩
          rw [hrun1] at hsh
          have ht := (hsh x hx y hy).mpr hp1eq
          rw [hval] at ht
          cases ht

/-- **Exact Worst-Case Cost (`AtMostClasses N n`, `1 ≤ N ≤ n`):**
    Combines lower bound and attainment for `OWE-19` (`DISCHARGED_BY DER-14850`). -/
theorem at_most_n_cost_exact (N n : Nat) (hN : 1 ≤ N) (hNn : N ≤ n) :
    (∀ (pol : Proto) (rl : Tr → Eval) (k : Nat), k < atMostNBound N n →
      ∃ p : Nat → Nat, AtMostClasses N n p ∧ ¬ Sharp n (rl (runP pol p k)) p) ∧
    (∃ (pol : Proto) (rl : Tr → Eval),
      ∀ p : Nat → Nat, AtMostClasses N n p →
        (runP pol p (atMostNBound N n)).length ≤ atMostNBound N n ∧
        Sharp n (rl (runP pol p (atMostNBound N n))) p) :=
  ⟨fun pol rl k hk => at_most_n_lower_bound N n hN hNn pol rl k hk,
   ⟨cappedProbeProto N n, cappedEval N n, fun p hp => at_most_n_upper_bound N n hN hNn p hp⟩⟩

/-- **Exact Worst-Case Cost (`ExactlyClasses N n`, `1 ≤ N < n`):**
    Completes the off-diagonal row of `OWE-19` (`DISCHARGED_BY DER-14850`). -/
theorem exactly_n_cost_exact (N n : Nat) (hN : 1 ≤ N) (hNn : N < n) :
    (∀ (pol : Proto) (rl : Tr → Eval) (k : Nat), k < atMostNBound N n →
      ∃ p : Nat → Nat, ExactlyClasses N n p ∧ ¬ Sharp n (rl (runP pol p k)) p) ∧
    (∃ (pol : Proto) (rl : Tr → Eval),
      ∀ p : Nat → Nat, ExactlyClasses N n p →
        (runP pol p (atMostNBound N n)).length ≤ atMostNBound N n ∧
        Sharp n (rl (runP pol p (atMostNBound N n))) p) :=
  ⟨fun pol rl k hk => exactly_n_lower_bound_lt N n hN hNn pol rl k hk,
   ⟨cappedProbeProto N n, cappedEval N n, fun p hp => exactly_n_upper_bound N n hN (Nat.le_of_lt hNn) p hp⟩⟩

/-! ## 5. Promise-Blind `closureEval` Separation and `N = 1..4, n = N..6` Censuses -/

/-- Helper: `closureEval T a b = true` forces `a` and `b` to lie in the same `true`-connected
    component; if every entry of `T` has `e.2.2 = false`, `cls T` equals `id`. -/
theorem cls_eq_id_of_all_false : ∀ (T : Tr), (∀ e ∈ T, e.2.2 = false) → ∀ z, cls T z = z
  | [], _, _ => rfl
  | (u, v, b) :: rest, hall, z => by
      have hb : b = false := hall (u, v, b) (List.Mem.head _)
      subst hb
      exact cls_eq_id_of_all_false rest (fun e he => hall e (List.Mem.tail _ he)) z

theorem cls_cons_self_true (u : Nat) (rest : Tr) (z : Nat) :
    cls ((u, u, true) :: rest) z = cls rest z := by
  dsimp only [cls]
  rw [if_pos rfl]
  by_cases h : cls rest z = cls rest u
  · rw [if_pos h, h]
  · rw [if_neg h]

theorem cls_eq_id_of_false_or_diag : ∀ (T : Tr),
    (∀ e ∈ T, e.2.2 = false ∨ e.1 = e.2.1) → ∀ z, cls T z = z
  | [], _, _ => rfl
  | (u, v, b) :: rest, hall, z => by
      have hrec := cls_eq_id_of_false_or_diag rest (fun e he => hall e (List.Mem.tail _ he)) z
      cases b with
      | false => exact hrec
      | true =>
          rcases hall (u, v, true) (List.Mem.head _) with hfalse | heq
          · cases hfalse
          · dsimp only at heq
            subst heq
            rw [cls_cons_self_true, hrec]

theorem canSeparateBool_two_three_le_one (es : List (Nat × Nat))
    (hes_lt : ∀ e ∈ es, e.1 < 3 ∧ e.2 < 3 ∧ e.1 ≠ e.2)
    (hlen : es.length ≤ 1) {u v : Nat} (hu : u < 3) (hv : v < 3) (huv : u ≠ v) :
    canSeparateBool 2 3 es u v = true := by
  have hes_lt2 : ∀ e ∈ es, e.1 < 3 ∧ e.2 < 3 := fun e he => ⟨(hes_lt e he).1, (hes_lt e he).2.1⟩
  rw [canSeparateBool_iff 2 3 es hes_lt2 hu hv]
  cases es with
  | nil =>
      refine ⟨fun z => if z = u then 0 else 1, ?_, (fun _ h => by cases h), ?_⟩
      · intro x _
        dsimp only
        by_cases h : x = u
        · rw [if_pos h]; decide
        · rw [if_neg h]; decide
      · dsimp only
        rw [if_pos rfl, if_neg huv.symm]; decide
  | cons e rest =>
      have hrest : rest = [] := by cases rest with | nil => rfl | cons _ _ => simp at hlen
      subst hrest
      have hne_ab : e.1 ≠ e.2 := (hes_lt e (List.Mem.head _)).2.2
      by_cases hu_mem : u ≠ e.1 ∧ u ≠ e.2
      · let c : Nat → Nat := fun z =>
          if z = e.1 then 0 else if z = e.2 then 1 else if z = u then (if v = e.1 then 1 else 0) else 1
        refine ⟨c, ?_, ?_, ?_⟩
        · intro x _
          dsimp only [c]
          split
          · decide
          · split
            · decide
            · split
              · split <;> decide
              · decide
        · intro e' he'
          rw [List.mem_singleton.mp he']
          dsimp only [c]
          rw [if_pos rfl, if_neg hne_ab.symm, if_pos rfl]
          decide
        · dsimp only [c]
          rw [if_neg hu_mem.1, if_neg hu_mem.2, if_pos rfl]
          by_cases hv1 : v = e.1
          · rw [if_pos hv1, if_pos hv1]; decide
          · rw [if_neg hv1, if_neg hv1]
            by_cases hv2 : v = e.2
            · rw [if_pos hv2]; decide
            · rw [if_neg hv2, if_neg huv.symm]; decide
      · by_cases hv_mem : v ≠ e.1 ∧ v ≠ e.2
        · let c : Nat → Nat := fun z =>
            if z = e.1 then 0 else if z = e.2 then 1 else if z = v then (if u = e.1 then 1 else 0) else 1
          refine ⟨c, ?_, ?_, ?_⟩
          · intro x _
            dsimp only [c]
            split
            · decide
            · split
              · decide
              · split
                · split <;> decide
                · decide
          · intro e' he'
            rw [List.mem_singleton.mp he']
            dsimp only [c]
            rw [if_pos rfl, if_neg hne_ab.symm, if_pos rfl]
            decide
          · dsimp only [c]
            rw [if_neg hv_mem.1, if_neg hv_mem.2, if_pos rfl]
            by_cases hu1 : u = e.1
            · rw [if_pos hu1, if_pos hu1]; decide
            · rw [if_neg hu1, if_neg hu1]
              by_cases hu2 : u = e.2
              · rw [if_pos hu2]; decide
              · rw [if_neg hu2, if_neg huv]; decide
        · let c : Nat → Nat := fun z => if z = e.1 then 0 else 1
          refine ⟨c, ?_, ?_, ?_⟩
          · intro x _; dsimp only [c]; split <;> decide
          · intro e' he'; rw [List.mem_singleton.mp he']; dsimp only [c]
            rw [if_pos rfl, if_neg hne_ab.symm]; decide
          · have hpair : (u = e.1 ∧ v = e.2) ∨ (u = e.2 ∧ v = e.1) := by
              by_cases hu1 : u = e.1
              · by_cases hv2 : v = e.2
                · exact Or.inl ⟨hu1, hv2⟩
                · exfalso; exact hv_mem ⟨hu1 ▸ huv.symm, hv2⟩
              · by_cases hu2 : u = e.2
                · by_cases hv1 : v = e.1
                  · exact Or.inr ⟨hu2, hv1⟩
                  · exfalso; exact hv_mem ⟨hv1, hu2 ▸ huv.symm⟩
                · exfalso; exact hu_mem ⟨hu1, hu2⟩
            dsimp only [c]
            rcases hpair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            · rw [if_pos rfl, if_neg hne_ab.symm]; decide
            · rw [if_neg hne_ab.symm, if_pos rfl]; decide

/-- **Negative Control:** Promise-blind `closureEval` (from `DER-14801`) cannot match
    `atMostNBound 2 3 = 2` on `0..2`: against ANY adaptive protocol running `2` steps on `0..2`,
    some `AtMostClasses 2 3` actor produces only `false` (or diagonal `true`) entries leaving
    `closureEval` unable to identify the repeated class, whereas `cappedEval 2 3` succeeds. -/
theorem closureEval_insufficient_at_n3_N2 (pol : Proto) :
    ∃ p : Nat → Nat, AtMostClasses 2 3 p ∧ ¬ Sharp 3 (closureEval (runP pol p 2)) p := by
  have hadv_step : ∀ k, k ≤ 2 →
      (∀ e ∈ (advRun 2 3 pol k).1, e.2.2 = false ∨ e.1 = e.2.1) ∧
      (advRun 2 3 pol k).2.length ≤ k := by
    intro k hk
    induction k with
    | zero => exact ⟨(fun _ h => by cases h), Nat.le_refl 0⟩
    | succ m ih =>
        obtain ⟨ih_tr, ih_len⟩ := ih (by omega)
        have hspec := advRun_spec (N := 2) (n := 3) (by decide) pol m
        unfold advRun
        dsimp only
        cases hpol : pol (advRun 2 3 pol m).1 with
        | none => exact ⟨ih_tr, Nat.le_trans ih_len (Nat.le_succ _)⟩
        | some pr =>
            rcases pr with ⟨u, v⟩
            dsimp only
            by_cases huv : u = v
            · rw [if_pos huv]
              refine ⟨fun e he => ?_, Nat.le_trans ih_len (Nat.le_succ _)⟩
              rcases List.mem_append.mp he with h1 | h1
              · exact ih_tr e h1
              · rw [List.mem_singleton.mp h1]; exact Or.inr huv
            · rw [if_neg huv]
              by_cases hbd : u < 3 ∧ v < 3
              · rw [if_pos hbd]
                have hsep : canSeparateBool 2 3 (advRun 2 3 pol m).2 u v = true :=
                  canSeparateBool_two_three_le_one (advRun 2 3 pol m).2 hspec.2.2.1
                    (by omega) hbd.1 hbd.2 huv
                rw [if_pos hsep]
                refine ⟨fun e he => ?_, by rw [List.length_cons]; omega⟩
                rcases List.mem_append.mp he with h1 | h1
                · exact ih_tr e h1
                · rw [List.mem_singleton.mp h1]; exact Or.inl rfl
              · rw [if_neg hbd]
                refine ⟨fun e he => ?_, Nat.le_trans ih_len (Nat.le_succ _)⟩
                rcases List.mem_append.mp he with h1 | h1
                · exact ih_tr e h1
                · rw [List.mem_singleton.mp h1]; exact Or.inl rfl
  have hspec2 := advRun_spec (N := 2) (n := 3) (by decide) pol 2
  obtain ⟨c, hc, hes⟩ := hspec2.2.2.2.1
  let p := extActor 2 3 c
  have hp_at : AtMostClasses 2 3 p := by
    refine ⟨List.range 2, Nat.le_of_eq List.length_range, fun z hz => ?_⟩
    unfold p extActor
    rw [if_pos hz]
    exact List.mem_range.mpr (hc z hz)
  have hrun : runP pol p 2 = (advRun 2 3 pol 2).1 :=
    consistent_runP_of_advRun 2 3 pol 2 p (hspec2.2.2.2.2 c hc hes)
  refine ⟨p, hp_at, fun hsh => ?_⟩
  rw [hrun] at hsh
  have hid : ∀ z, cls (advRun 2 3 pol 2).1 z = z :=
    cls_eq_id_of_false_or_diag _ (hadv_step 2 (Nat.le_refl 2)).1
  have hc0 := hc 0 (by decide)
  have hc1 := hc 1 (by decide)
  have hc2 := hc 2 (by decide)
  have hp_pair : p 0 = p 1 ∨ p 0 = p 2 ∨ p 1 = p 2 := by
    unfold p extActor
    rw [if_pos (by decide), if_pos (by decide), if_pos (by decide)]
    omega
  rcases hp_pair with h01 | h02 | h12
  · have ht := (hsh 0 (by decide) 1 (by decide)).mpr h01
    unfold closureEval at ht
    rw [hid 0, hid 1] at ht
    exact absurd (of_decide_eq_true ht) (by decide)
  · have ht := (hsh 0 (by decide) 2 (by decide)).mpr h02
    unfold closureEval at ht
    rw [hid 0, hid 2] at ht
    exact absurd (of_decide_eq_true ht) (by decide)
  · have ht := (hsh 1 (by decide) 2 (by decide)).mpr h12
    unfold closureEval at ht
    rw [hid 1, hid 2] at ht
    exact absurd (of_decide_eq_true ht) (by decide)

/-- Canonical restricted-growth partitions of `0..n-1` with class labels in `0..k-1`. -/
def rgStringsAux : Nat → Nat → Nat → List (List Nat)
  | 0, _, _ => [[]]
  | m + 1, maxSeen, maxN =>
      let lim := if maxSeen + 1 < maxN then maxSeen + 1 else maxN
      (List.range lim).foldr (fun c acc =>
        let max' := if c == maxSeen then maxSeen + 1 else maxSeen
        (rgStringsAux m max' maxN).map (fun rest => c :: rest) ++ acc) []

/-- All canonical partitions of `0..n-1` with at most `N` classes (`≤ N`). -/
def allCanonicalPartitionsAtMost (N n : Nat) : List (List Nat) :=
  rgStringsAux n 0 N

def evalProtoCell (N n : Nat) : Nat × Nat × Nat × Bool :=
  let parts := allCanonicalPartitionsAtMost N n
  let bnd := atMostNBound N n
  let proto := cappedProbeProto N n
  let eval := cappedEval N n
  parts.foldl (fun (cnt, maxP, _, ok) cs =>
    let p : Nat → Nat := fun x => cs.getD x 0
    let tr := runP proto p bnd
    let used := tr.length
    let sh := sharpBool n (eval tr) p
    (cnt + 1, if used > maxP then used else maxP, bnd, ok && decide (used ≤ bnd) && sh))
    (0, 0, bnd, true)

/-- Exact 18-cell census across `N = 1..4, n = N..6` verifying `cappedProbeProto` + `cappedEval`
    attains `maxProbes = atMostNBound N n` and `100%` sharpness across all `18` cells. -/
def eighteenCellSummary : List (Nat × Nat × Nat × Nat × Nat × Bool) :=
  [ (1, 1, evalProtoCell 1 1)
  , (1, 2, evalProtoCell 1 2)
  , (1, 3, evalProtoCell 1 3)
  , (1, 4, evalProtoCell 1 4)
  , (1, 5, evalProtoCell 1 5)
  , (1, 6, evalProtoCell 1 6)
  , (2, 2, evalProtoCell 2 2)
  , (2, 3, evalProtoCell 2 3)
  , (2, 4, evalProtoCell 2 4)
  , (2, 5, evalProtoCell 2 5)
  , (2, 6, evalProtoCell 2 6)
  , (3, 3, evalProtoCell 3 3)
  , (3, 4, evalProtoCell 3 4)
  , (3, 5, evalProtoCell 3 5)
  , (3, 6, evalProtoCell 3 6)
  , (4, 4, evalProtoCell 4 4)
  , (4, 5, evalProtoCell 4 5)
  , (4, 6, evalProtoCell 4 6) ].map (fun (N, n, res) => (N, n, res.1, res.2.1, res.2.2.1, res.2.2.2))

theorem capped_proto_18_cell_census :
    eighteenCellSummary =
      [ (1, 1, 1, 0, 0, true)
      , (1, 2, 1, 0, 0, true)
      , (1, 3, 1, 0, 0, true)
      , (1, 4, 1, 0, 0, true)
      , (1, 5, 1, 0, 0, true)
      , (1, 6, 1, 0, 0, true)
      , (2, 2, 2, 1, 1, true)
      , (2, 3, 4, 2, 2, true)
      , (2, 4, 8, 3, 3, true)
      , (2, 5, 16, 4, 4, true)
      , (2, 6, 32, 5, 5, true)
      , (3, 3, 5, 3, 3, true)
      , (3, 4, 14, 5, 5, true)
      , (3, 5, 41, 7, 7, true)
      , (3, 6, 122, 9, 9, true)
      , (4, 4, 15, 6, 6, true)
      , (4, 5, 51, 9, 9, true)
      , (4, 6, 187, 12, 12, true) ] := by
  decide +kernel

end WitnessedDifference.AtMostNProbeCount
