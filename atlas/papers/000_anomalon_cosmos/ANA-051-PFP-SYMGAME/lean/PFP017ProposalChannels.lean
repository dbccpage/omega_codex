import Aleph.«0.8.6.1.1.ChannelsFrontier»
import Aleph.«0.4.1.13.4.FiniteObstruction»
import Aleph.«0.8.6.1.0.OperadicInterface»

/-!
# PFP 017 — ProposalChannels
Source: `ANA-050-PFP/017_pfp_proposal_channels_and_internal_interventions/paper.md`
Base: 245dcbdafe8559f5350ab04f21bde8470bd3234c
Source blob: 426c497c546354834fb4d0d331f40a484fa06388
AuthorityEffect: None. See PFPCompressionReview.md for the Lean 4.33.0 build audit.

Paper 017: T1 pointwise soundness and T2 scaled-integer primal/dual cycle bound+attainment via canonical owners; §§3–5 T3 two-sided NullTree guard absorption, P4 whole-token prefix soundness, T5 deterministic retry, T6 complete/partial kernel parameterization and residual, T7 independent chord coordinate correction, T8 arity, T9 conditional tree integration + exact syndrome, T10 scalar syndrome relation, T11 migration, T12 exact witness-label closure. These are source-derived finite statements with explicit hypothesis boundaries.

Retained obligations / evidence (not implied by the Lean fragment):
OPEN high-value: T2 general rational cycle cochain/dual basis equivalence; T3 genuine coloured operad ideal with actual byte/decoy/parameter checker soundness; P4 integer-slot DFA, merged-token completeness and fixed-seed causal decoder; T5 full rational probability/conditional Stage-2 precision (exact scaled failure numerator included) (requires history-conditional independence and positive admission); T7 punctured restriction and rank identification (unrestricted multi-coordinate parameterization included) and tree-dominance primal/dual; T8 actual spanning-tree uniqueness; T9 explicit simple cycle witness and false-refusal branch; T10 construct S (signed tree-path/chord matrix) and column-support classification; T11 general depth lower bound under specified coordinate policy; T12 nonempty/infinite invalid schema-valid witness classes for each C011–C020 and concrete exact verifiers. Source T12 description and displayed guard disagree about label relevance: keep label requirement as in displayed theorem, distinguish content-only checker. Empirical trials 1–12, tables, exact held-out data remain original evidence; no provider calls.

Existing owners below are checked by name on import; their declarations are not
cloned. New proofs are source-specific finite abstractions, not verification of
Python/Rust execution, cryptography, provider data, or historical experiments.
-/

#check Aleph.Discovery.Pfp.channel_independent_soundness
#check Aleph.Discovery.Pfp.no_accepted_invalid
#check Aleph.Discovery.Pfp.channel_substitution_invariant
#check Aleph.Discovery.Pfp.registered_not_executed_refused
#check Aleph.Discovery.Pfp.certificate_acceptance_sound
#check Aleph.Discovery.Pfp.weak_duality
#check Aleph.Discovery.Pfp.certificate_isPhi
#check Aleph.Discovery.Pfp.cycle_lower_bound
#check Aleph.Discovery.Pfp.cycle_attainment
#check Aleph.Discovery.Pfp.cycle_tie_split_optimal
#check Aleph.Discovery.Pfp.edgeCost_eq_zero
#check Aleph.Discovery.Pfp.plug_some_iff
#check Aleph.Discovery.Pfp.residual_closure

namespace PFPReview.F017

/-! §3 Exact transport: left inverse on messages, not on arbitrary glyphs. -/
theorem transport_injective {M G : Type} (enc : M → G) (dec : G → Option M)
    (h : ∀ m, dec (enc m) = some m) (a b : M) (he : enc a = enc b) : a = b := by
  have hd := congrArg dec he
  rw [h a,h b] at hd
  exact Option.some.inj hd

/-! Theorem 3: ideal absorption for *supplied* leaf and graft guards.
A checked tree encodes the truth of all represented guard judgments.
The connection of guards to byte spans, exact parameters and real colour
tables requires a separate soundness obligation. -/
inductive Tree where
  | leaf (valid : Bool)
  | graft (matchColour : Bool) (left right : Tree)

def allValid : Tree → Bool
  | .leaf b => b
  | .graft c l r => c && allValid l && allValid r

def project (t : Tree) : Option Tree := if allValid t then some t else none

def graft (c : Bool) (l r : Option Tree) : Option Tree :=
  match l,r with
  | some a,some b => project (.graft c a b)
  | _,_ => none

theorem null_left (c : Bool) (r : Option Tree) : graft c none r = none := by
  cases r <;> rfl

theorem null_right (c : Bool) (l : Option Tree) : graft c l none = none := by
  cases l <;> rfl

theorem invalid_child_left (c : Bool) (l r : Tree)
    (h : allValid l = false) : allValid (.graft c l r) = false := by
  simp [allValid,h]

theorem invalid_child_right (c : Bool) (l r : Tree)
    (h : allValid r = false) : allValid (.graft c l r) = false := by
  simp [allValid,h]

theorem graft_valid_iff (c : Bool) (l r : Tree) :
    allValid (.graft c l r) = true ↔
      c = true ∧ allValid l = true ∧ allValid r = true := by
  simp [allValid,Bool.and_eq_true,and_assoc]

/-! Proposition 4: token frontier defined on the entire appended token.
EOS requires membership in the language; viable prefixes alone are not
complete words. Tokenizer/provider implementation remains separate. -/
def Prefix {A : Type} (language : List A → Prop) (pre : List A) : Prop :=
  ∃ rest, language (pre ++ rest)

def Frontier {A : Type} (language : List A → Prop) (pre token : List A) : Prop :=
  token ≠ [] ∧ Prefix language (pre ++ token)

inductive Trace {A : Type} (language : List A → Prop) : List A → Prop where
  | start (h : Prefix language []) : Trace language []
  | next {p token} (prior : Trace language p)
      (allowed : Frontier language p token) : Trace language (p ++ token)

theorem every_prefix_viable {A : Type} {language : List A → Prop}
    {p : List A} (h : Trace language p) : Prefix language p := by
  cases h with
  | start h => exact h
  | next _ allowed => exact allowed.2

/-- An F-null mask leaves every vocabulary logit exactly unchanged.
This is pointwise equality, not observed generation reproducibility. -/
def mask {V L : Type} (allowed : V → Bool) (bottom : L) (logit : V → L) (v : V) : L :=
  if allowed v then logit v else bottom

theorem full_frontier_identity {V L : Type} (bottom : L) (logit : V → L) :
    mask (fun _ => true) bottom logit = logit := by
  funext v
  rfl

/-! Theorem 5: finite bounded guard; each accepted value equals the target.
Independence and conditional probabilities are source hypotheses, not
consequences of this deterministic guard. -/
def firstAccepted {T : Type} (guard : T → Bool) : List T → Option T
  | [] => none
  | t :: ts => if guard t then some t else firstAccepted guard ts

theorem retry_sound {T : Type} (guard : T → Bool) (target : T)
    (sound : ∀ t, guard t = true → t = target) :
    ∀ candidates t, firstAccepted guard candidates = some t → t = target := by
  intro candidates
  induction candidates with
  | nil => intro t h; cases h
  | cons c cs ih =>
    intro t h
    cases hg : guard c with
    | false =>
      have ht : firstAccepted guard cs = some t := by simpa [firstAccepted,hg] using h
      exact ih t ht
    | true =>
      have hc : c = t := by simpa [firstAccepted,hg] using h
      exact hc.symm.trans (sound c hg)


/-- Exact integer numerator of repeated failure factors. With initial
denominator D0, retry denominator D, and success counts p0,p, the
independence/constant-conditional-failure hypothesis supplies the product.
The result below gives its common-denominator numerator. -/
def failNumerator (D0 p0 D p : Nat) : Nat → Nat
  | 0 => D0 - p0
  | n + 1 => failNumerator D0 p0 D p n * (D - p)

theorem failNumerator_formula (D0 p0 D p n : Nat) :
    failNumerator D0 p0 D p n = (D0-p0) * (D-p)^n := by
  induction n with
  | zero => simp [failNumerator]
  | succ n ih =>
    rw [failNumerator, ih, Nat.pow_succ, Nat.mul_assoc]

/-- The admission probability numerator has no negative subtraction
when supplied success counts are in range. (The normalizer is D0*D^n.) -/
theorem retry_failure_le_total (D0 p0 D p n : Nat) :
    failNumerator D0 p0 D p n ≤ D0 * D^n := by
  induction n with
  | zero => simp [failNumerator]
  | succ n ih =>
    rw [failNumerator, Nat.pow_succ, ← Nat.mul_assoc]
    exact Nat.mul_le_mul ih (Nat.sub_le D p)


/-! Theorem 6: exact partial guard kernel with first minimum edge and
old edge value supplied. Error parameter is the cycle-sum discrepancy. -/
structure Slots where
  holonomy : Int
  edge : Nat
  old : Int
  repair : Int
deriving DecidableEq

def slots (s : Int) (i : Nat) (c error : Int) : Slots :=
  ⟨s+error,i,c,c-s-error⟩

def Partial (i : Nat) (c : Int) (z : Slots) : Prop :=
  z.edge = i ∧ z.old = c ∧ z.repair = c-z.holonomy

def Complete (s : Int) (i : Nat) (c : Int) (z : Slots) : Prop :=
  Partial i c z ∧ z.holonomy = s

theorem partial_param (s : Int) (i : Nat) (c error : Int) :
    Partial i c (slots s i c error) := by
  refine ⟨rfl,rfl,?_⟩
  simp [slots]
  omega

theorem partial_param_surjective (s : Int) (i : Nat) (c : Int) (z : Slots)
    (h : Partial i c z) : z = slots s i c (z.holonomy-s) := by
  rcases z with ⟨holo,edge,old,repair⟩
  change edge = i ∧ old = c ∧ repair = c-holo at h
  rcases h with ⟨he,ho,hr⟩
  subst edge
  subst old
  subst repair
  have h1 : s+(holo-s) = holo := by omega
  have h2 : c-s-(holo-s) = c-holo := by omega
  simp [slots,h1,h2]

theorem partial_param_injective (s : Int) (i : Nat) (c e f : Int)
    (h : slots s i c e = slots s i c f) : e = f := by
  have hh := congrArg Slots.holonomy h
  change s+e = s+f at hh
  omega

theorem complete_closes_kernel (s : Int) (i : Nat) (c : Int) (z : Slots) :
    Complete s i c z ↔ z = slots s i c 0 := by
  constructor
  · rintro ⟨hp,hs⟩
    have h := partial_param_surjective s i c z hp
    rw [hs,Int.sub_self] at h
    exact h
  · intro h
    subst z
    exact ⟨partial_param s i c 0,by simp [slots]⟩

theorem induced_cycle_residual (s c error : Int) (i : Nat) :
    s-c+(slots s i c error).repair = -error := by
  simp [slots]
  omega

theorem nonzero_error_is_false_green (s c error : Int) (i : Nat)
    (he : error ≠ 0) :
    Partial i c (slots s i c error) ∧ ¬ Complete s i c (slots s i c error) := by
  refine ⟨partial_param s i c error,?_⟩
  intro hc
  exact he (partial_param_injective s i c error 0 ((complete_closes_kernel s i c _).mp hc))

/-! Theorem 7: chord decoupling AFTER the tree integration is fixed.
Parameterization is independent at each potential and chord coordinate.
The graph proof of the fundamental cycle basis and tree-dominant weighted
dual optimality are deliberately not replaced by this coordinate theorem. -/
def patchedChords {C : Type} (claims residual : C → Int) : C → Int :=
  fun c => claims c - residual c

theorem chord_error {C : Type} (claims ideal delta : C → Int) (i : C) :
    patchedChords claims (fun j => claims j-ideal j+delta j) i = ideal i-delta i := by
  simp [patchedChords]
  omega

theorem chord_repair_exact_iff {C : Type} (claims ideal residual : C → Int) :
    patchedChords claims residual = ideal ↔
      ∀ i, residual i = claims i-ideal i := by
  constructor
  · intro h i
    have hi := congrFun h i
    change claims i-residual i = ideal i at hi
    omega
  · intro h
    funext i
    have hi := h i
    change claims i - residual i = ideal i
    omega


/-- Multi-coordinate version of the paper's partial guard. A tuple is
(potential, residual, replacement). Its third coordinate is dependent
on the residual, not an independently free variable. -/
abbrev MultiSlots (P C : Type) := (P → Int) × (C → Int) × (C → Int)

def multiParam {P C : Type} (p0 : P → Int) (r0 claims : C → Int)
    (dp : P → Int) (dr : C → Int) : MultiSlots P C :=
  (fun v => p0 v + dp v,
   fun i => r0 i + dr i,
   fun i => claims i - r0 i - dr i)

def multiPartial {P C : Type} (claims : C → Int) (z : MultiSlots P C) : Prop :=
  ∀ i, z.2.2 i = claims i - z.2.1 i

theorem multi_param_partial {P C : Type} (p0 : P → Int) (r0 claims : C → Int)
    (dp : P → Int) (dr : C → Int) :
    multiPartial claims (multiParam p0 r0 claims dp dr) := by
  intro i
  change claims i-r0 i-dr i = claims i-(r0 i+dr i)
  omega

theorem multi_param_injective {P C : Type} (p0 : P → Int) (r0 claims : C → Int)
    (dp dq : P → Int) (dr ds : C → Int)
    (h : multiParam p0 r0 claims dp dr = multiParam p0 r0 claims dq ds) :
    dp = dq ∧ dr = ds := by
  constructor
  · funext v
    have hv := congrArg (fun z : MultiSlots P C => z.1 v) h
    change p0 v + dp v = p0 v + dq v at hv
    omega
  · funext i
    have hi := congrArg (fun z : MultiSlots P C => z.2.1 i) h
    change r0 i + dr i = r0 i + ds i at hi
    omega

theorem multi_param_surjective {P C : Type} (p0 : P → Int) (r0 claims : C → Int)
    (z : MultiSlots P C) (h : multiPartial claims z) :
    ∃ dp : P → Int, ∃ dr : C → Int, multiParam p0 r0 claims dp dr = z := by
  rcases z with ⟨p,r,k⟩
  refine ⟨fun v => p v-p0 v,fun i => r i-r0 i,?_⟩
  have hp : (fun v => p0 v+(p v-p0 v)) = p := by
    funext v
    omega
  have hr : (fun i => r0 i+(r i-r0 i)) = r := by
    funext i
    omega
  have hk : (fun i => claims i-r0 i-(r i-r0 i)) = k := by
    funext i
    have hi := h i
    change k i = claims i-r i at hi
    omega
  unfold multiParam
  rw [hp,hr,hk]


/-! Theorem 8: source slot arities, with at least one tree slot and
at least one chord. Arithmetic is independent of LLM performance. -/
theorem two_stage_strict_arity {t b : Nat} (ht : 0 < t) (hb : 0 < b) :
    max t b < t + 2*b := by
  rw [Nat.max_def]
  split <;> omega

theorem arity_examples :
    [(max 5 4),(max 7 5),(max 4 6),(max 9 6),(max 7 7)] =
    ([5,7,6,9,7] : List Nat) := by decide

/-! Theorems 8–9: a finite vertex/tree/chord report, with supplied tree
integration p and its normalization/uniqueness law. The guard must
recompute each chord, not merely trust a consistency label. -/
def diff {V : Type} (p : V → Int) (edge : V × V) : Int :=
  p edge.2 - p edge.1

def ExactOn {V : Type} (p : V → Int) (edges : List (V × V))
    (report : V × V → Int) : Prop :=
  ∀ e ∈ edges, report e = diff p e

theorem glued_tree_chords {V : Type} (tree chords : List (V × V))
    (report : V × V → Int) (p : V → Int)
    (ht : ExactOn p tree report) (hc : ExactOn p chords report) :
    ExactOn p (tree ++ chords) report := by
  intro e he
  rw [List.mem_append] at he
  cases he with
  | inl h => exact ht e h
  | inr h => exact hc e h

def syndrome {V : Type} (p : V → Int) (report : V × V → Int)
    (edge : V × V) : Int := diff p edge - report edge

theorem syndrome_zero_iff {V : Type} (p : V → Int)
    (report : V × V → Int) (chords : List (V × V)) :
    (∀ e ∈ chords, syndrome p report e = 0) ↔ ExactOn p chords report := by
  constructor
  · intro h e he
    have hi := h e he
    unfold syndrome at hi
    omega
  · intro h e he
    have hi := h e he
    unfold syndrome
    omega

theorem unique_tree_fredholm {V : Type} (root : V) (tree chords : List (V × V))
    (report : V × V → Int) (p : V → Int)
    (hroot : p root = 0) (ht : ExactOn p tree report)
    (unique : ∀ q : V → Int, q root = 0 → ExactOn q tree report → q = p) :
    (∃ q : V → Int, q root = 0 ∧ ExactOn q (tree ++ chords) report) ↔
    ∀ e ∈ chords, syndrome p report e = 0 := by
  constructor
  · rintro ⟨q,hqroot,hq⟩
    have hqt : ExactOn q tree report := fun e he => hq e (List.mem_append.mpr (Or.inl he))
    have heq := unique q hqroot hqt
    subst q
    exact (syndrome_zero_iff p report chords).mpr
      (fun e he => hq e (List.mem_append.mpr (Or.inr he)))
  · intro h
    exact ⟨p,hroot,glued_tree_chords tree chords report p ht
      ((syndrome_zero_iff p report chords).mp h)⟩

/-! Theorem 10: with supplied linear syndrome law, exact single-edge
repair iff the syndrome matches the scaled edge column. This is the
algebraic equivalence, not the graph-specific construction of S. -/
theorem single_edge_syndrome (s column shift : Int) :
    s-shift*column = 0 ↔ s = shift*column := by omega

theorem chord_perturbation {V : Type} (p : V → Int)
    (edge : V × V) (delta : Int) :
    syndrome p (fun e => diff p e + delta) edge = -delta := by
  simp [syndrome]
  omega


/-- Vector single-edge repair: the graph construction supplies the linear
syndrome operator and the signed column. Repaired syndrome vanishes
exactly when every syndrome coordinate equals the scaled column. -/
theorem vector_single_edge_syndrome {E C : Type}
    (S : (E → Int) → C → Int) (reports perturbation : E → Int)
    (linear : ∀ a b : E → Int, ∀ i : C,
      S (fun e => a e-b e) i = S a i-S b i) :
    (∀ i, S (fun e => reports e-perturbation e) i = 0) ↔
    (∀ i, S reports i = S perturbation i) := by
  constructor
  · intro h i
    have hi := h i
    rw [linear reports perturbation i] at hi
    omega
  · intro h i
    rw [linear reports perturbation i,h i,Int.sub_self]


/-! Theorem 11: edge-local correction of a shifted internal vertex
moves the residual to each uncorrected shifted child. Parallel correction
of both affected slots restores their local difference. -/
theorem equal_shift_invisible (u v delta : Int) :
    (v+delta)-(u+delta) = v-u := by omega

theorem repair_parent_migrates (u v delta : Int) (h : delta ≠ 0) :
    (v+delta)-u-(v-u) = delta ∧ (v+delta)-u ≠ v-u := by omega

theorem path_integrated_pair_correct (u v du dv : Int) :
    ((v+dv)-dv)-((u+du)-du) = v-u := by omega

/-! Theorem 12: SOLVED label and mathematical witness relation both
required by the source admission contract. The algebraic verifier is
supplied (not implemented here for C011–C020). -/
def Certified {W : Type} (R : W → Prop) (solved : Bool) (w : W) : Prop :=
  solved = true ∧ R w

theorem false_solved_kernel_nonempty {W : Type} (R : W → Prop)
    (w : W) (h : ¬ R w) : ∃ label : Bool, label = true ∧ ¬ Certified R label w :=
  ⟨true,rfl,fun hc => h hc.2⟩

theorem exact_certificate_closes_kernel {W : Type} (R : W → Prop) (label : Bool)
    (w : W) (h : Certified R label w) : R w := h.2

theorem no_false_certified {W : Type} (R : W → Prop) :
    ¬ ∃ (label : Bool) (w : W), Certified R label w ∧ ¬ R w := by
  rintro ⟨label,w,h,hn⟩
  exact hn h.2

end PFPReview.F017
