/-!
# Aleph.«1.2.0.0.12.ContextParityCertificates»

Absorbed from `fm/lean/AnomalonCosmos/loose_files/ContextParityCertificates.lean`.
Declarations keep their source statements and namespaces.
Terms are the hypotheses of each declaration.
The reading address `1.2.0.0.12.ContextParityCertificates` is a filing address.
-/

/-!
# Parity certificates for contextuality: generic list statement and decided instances

Source: PFP (proposal_fidelity_protocol_pfp) at revision
`8050c66900899771766f33e8f5fdd200b7dd9120`, paths
`workflows/tasks/certified_challenges/c027_kochen_specker_contextuality/judge_packet/checkers/exact_checker.py`
(`verify_exact`), `.../c027_kochen_specker_contextuality/CHALLENGE.md` (section 9),
`ops/lean4/quantum_mechanics/DerivationDagQMClosure.lean`
(`ds_qm120_mermin_peres_f2_no_global_section`) and
`operads/tests/fixtures/prompt_hierarchy/p_qm_230_ghz_mermin_paradox.binding.yaml`; and LGGR
(local_green_global_red_lggr) at revision `0b026fac77076df047bcc77f2dfd6533d9e91f11`, path
`lean4/LggrVIII.lean` (`mermin_peres_magic_square_parity_obstruction`,
`pairwise_compatible_three_cycle_contextual_obstruction`). This module is a Lean 4.33
core-only reconstruction, not a copy. It is the generic, list-based sibling of
`WitnessedDifference.CabelloParity` (node DER-94, one fixed 18-ray table and `double_count`
over `Fin`); the pattern is generalised and nothing is imported. The legacy LGGR theorems and
the PFP checker are per-fixture; this module adds the generic list statement.

Layer: structural obstruction over the comparison class of finite context tables with
`Nat`-valued valuations (part A) and over three small decided finite tables (part B). It is
not a statement about quantum mechanics, Pauli operators, the Born rule or Gleason's
theorem; it is not an operational specification and not a performed witnessing.

Content. Part A, on `List (List Nat)` (contexts as lists of ray indices, no `Fintype`):
`sum_flatten` states that the total over contexts is the sum of `v` over the flattened
incidence list; `double_count_degree` states that this equals the sum over any duplicate-free
ray list covering the incidences of `degree r * v r`; `sum_split` and `sum_even_of_even_count`
(the parity lemma) state that if every ray has even degree the total is even
(`total_even`); `parity_certificate_sound` states that with every degree even and an odd
number of contexts no valuation gives every context sum exactly 1; `even_contexts_of_odd_size`
states that uniform odd context size with every degree even forces an even number of contexts,
and `no_odd_size_certificate` restates this as: no parity certificate exists with uniform odd
context size. Part B: `mermin_peres_no_assignment` states that a 3 x 3 Bool table with all
row parities even and column parities (even, even, odd) has no assignment (512 cases);
`ghz_no_sign_assignment` states that signs for x1, y1, x2, y2, x3, y3 cannot satisfy
x1 x2 x3 = +1, x1 y2 y3 = -1, y1 x2 y3 = -1, y1 y2 x3 = -1; `specker_no_global_table` states
that no nonnegative `Int` masses on the eight cells of {0,1}^3 have the three pairwise
anti-correlated marginals (scaled by 2).

Admissions, by name:
* `S0_lean_core_host`: Lean 4.33 core as host logic.
* Parity and sign constraints are supplied as bits (Bool); they are not derived from Pauli
  operators or any operator algebra. This is a structural claim about finite tables, not a
  quantum-mechanical one.
* Valuations are `Nat`-valued (`v : Nat -> Nat`), not `Int`, not real.
* Degree readout: the degree of a ray is `List.count` of the ray on the flattened incidence
  list, so a ray repeated inside one context counts twice. `AllEven` quantifies over every
  `Nat`, so rays that occur nowhere have degree 0 and are even.
* Chosen carriers: contexts are `List Nat`, `Bool` for bits, `Int` masses scaled by 2
  (mass 1 stands for probability one half) in the Specker triangle. `DecidableEq` on `Nat`
  and `Bool` is used by `count` and `filter`.
* GHZ sign convention: `sgn false = 1` and `sgn true = -1`. The yaml fixture carries no
  explicit sign table (only slot names and pins, such as the parity product pin);
  the four products +1, -1, -1, -1 are the Mermin choice supplied by the task statement.

Restated. `ds_qm120_mermin_peres_f2_no_global_section` bundles a trivial first conjunct
(row-sum parity equals column-sum parity) with the non-existence claim; here only the
non-existence is carried, over `Bool` with `xor`. LGGR theorem 46
(`pairwise_compatible_three_cycle_contextual_obstruction`) is vacuous in its second part: it
computes `2 - 1 - 1 - 1 + 0 + 0 + 0 = -1` on constants and never ties a global table to the
marginals. Here `specker_no_global_table` quantifies over arbitrary nonnegative masses with
the twelve marginal equations as hypotheses; omega needs only the two diagonal cells
`d000` and `d111` to be nonnegative, so the statement is stated with exactly those two
nonnegativity hypotheses (the other six are not used, hence not carried; any table with all
eight masses nonnegative is covered). LGGR theorem 52 gives the Mermin-Peres
satisfiable-contexts part as constants; here the positive control `mermin_peres_even_control`
is an exhibited assignment. The PFP checker `verify_exact` works on ray lists of dimension 3
or 4 with a 60-ray cap and is not a parity statement; no part of it is carried.

Left out: the Kochen-Specker orthogonality-graph colouring check itself (ray parsing,
context enumeration, the 60-ray cap) of `verify_exact`; derivation of the parity data from
operator products; the GHZ quantum eigenvalue pins of the yaml (no tables there); a
numerical reading of the Specker masses as probabilities. The second form of double counting
needs a duplicate-free covering list and is carried as `double_count_degree`.

Negative fixtures. Both hypotheses of `parity_certificate_sound` are needed:
`odd_degree_valuation` (a three-context table with odd-degree rays and a valuation giving
every context sum 1) and `even_count_valuation` (every degree even, four contexts, a
valuation giving every context sum 1). `triangle_certificate` is a positive instance of the
soundness theorem. The hypothesis `d` odd of `even_contexts_of_odd_size` is needed:
`even_size_triangle` (uniform size 2, all degrees even, three contexts).
`double_count_degree` needs a duplicate-free list: `double_count_needs_nodup`. Part B
controls: `mermin_peres_even_control` (column parities (even, even, even) has an assignment),
`ghz_flipped_control` (one right-hand side flipped has an assignment) and
`specker_two_pairs_table` (dropping the pair constraint on (C, A) gives a table);
`specker_needs_nonneg` shows a signed table exists, so nonnegativity is needed.

No minimum is claimed.
-/

namespace WitnessedDifference.ContextParityCertificates

/-! ### Part A: generic list statement -/

/-- Sum of the valuation over the rays of one context (a repeated ray counts twice). -/
def ctxSum (v : Nat → Nat) (c : List Nat) : Nat := (c.map v).sum

/-- Total over contexts of the context sums. -/
def total (v : Nat → Nat) (cs : List (List Nat)) : Nat := (cs.map (ctxSum v)).sum

/-- Degree of a ray: its number of occurrences over all contexts, read as `List.count` on
the flattened incidence list. -/
def degree (cs : List (List Nat)) (r : Nat) : Nat := cs.flatten.count r

/-- Every ray (every `Nat`) has even degree. -/
def AllEven (cs : List (List Nat)) : Prop := ∀ r, degree cs r % 2 = 0

theorem sum_flatten (v : Nat → Nat) (cs : List (List Nat)) :
    total v cs = (cs.flatten.map v).sum := by
  induction cs with
  | nil => rfl
  | cons c cs ih =>
    simp only [total, List.map_cons, List.sum_cons, List.flatten_cons, List.map_append,
      List.sum_append, ctxSum] at ih ⊢
    rw [ih]

theorem sum_split (v : Nat → Nat) (x : Nat) (L : List Nat) :
    (L.map v).sum = L.count x * v x + ((L.filter (fun y => y != x)).map v).sum := by
  induction L with
  | nil => simp
  | cons y ys ih =>
    by_cases h : y = x
    · subst h
      have hf : (y :: ys).filter (fun z => z != y) = ys.filter (fun z => z != y) := by
        simp
      have hc : (y :: ys).count y = ys.count y + 1 := by simp
      rw [hf, hc, List.map_cons, List.sum_cons, Nat.add_mul]
      omega
    · have h' : (y != x) = true := by simpa using h
      have hf : (y :: ys).filter (fun z => z != x) = y :: ys.filter (fun z => z != x) := by
        simp [h']
      have hc : (y :: ys).count x = ys.count x := by
        rw [List.count_cons]
        have : (y == x) = false := by simpa using h
        simp [this]
      rw [hf, hc, List.map_cons, List.sum_cons, List.map_cons, List.sum_cons]
      omega

theorem count_filter_ne (L : List Nat) (x r : Nat) (h : r ≠ x) :
    (L.filter (fun y => y != x)).count r = L.count r := by
  rw [List.count_filter (by simpa using h)]

theorem count_filter_self (L : List Nat) (x : Nat) :
    (L.filter (fun y => y != x)).count x = 0 := by
  apply List.count_eq_zero_of_not_mem
  intro hm
  have := (List.mem_filter.mp hm).2
  simp at this

theorem double_count_degree (v : Nat → Nat) (cs : List (List Nat)) (R : List Nat)
    (hR : R.Nodup) (hcov : ∀ x ∈ cs.flatten, x ∈ R) :
    total v cs = (R.map (fun r => degree cs r * v r)).sum := by
  rw [sum_flatten]
  have key : ∀ (R L : List Nat), R.Nodup → (∀ x ∈ L, x ∈ R) →
      (L.map v).sum = (R.map (fun r => L.count r * v r)).sum := by
    intro R
    induction R with
    | nil =>
      intro L _ hc
      cases L with
      | nil => rfl
      | cons a as => exact absurd (hc a (List.mem_cons_self)) (by simp)
    | cons r R ih =>
      intro L hn hc
      have hn' := List.nodup_cons.mp hn
      rw [sum_split v r L, List.map_cons, List.sum_cons]
      have hc' : ∀ x ∈ L.filter (fun y => y != r), x ∈ R := by
        intro x hx
        have hx' := List.mem_filter.mp hx
        have hne : x ≠ r := by simpa using hx'.2
        have := hc x hx'.1
        simp only [List.mem_cons] at this
        exact this.resolve_left hne
      rw [ih _ hn'.2 hc']
      have hmap : (R.map (fun s => (L.filter (fun y => y != r)).count s * v s)) =
          (R.map (fun s => L.count s * v s)) := by
        apply List.map_congr_left
        intro s hs
        have hne : s ≠ r := fun e => hn'.1 (e ▸ hs)
        rw [count_filter_ne L r s hne]
      rw [hmap]
  exact key R _ hR hcov

/-- Parity lemma, by strong induction on the length of the list. -/
theorem sum_even_of_even_count (v : Nat → Nat) :
    ∀ (n : Nat) (L : List Nat), L.length ≤ n → (∀ r, L.count r % 2 = 0) →
      (L.map v).sum % 2 = 0 := by
  intro n
  induction n with
  | zero =>
    intro L hl _
    have : L = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst this
    rfl
  | succ n ih =>
    intro L hl he
    cases L with
    | nil => rfl
    | cons x xs =>
      rw [sum_split v x (x :: xs)]
      have hfl : (x :: xs).filter (fun y => y != x) = xs.filter (fun y => y != x) := by
        simp
      have hlen : ((x :: xs).filter (fun y => y != x)).length ≤ n := by
        rw [hfl]
        have := List.length_filter_le (fun y => y != x) xs
        simp at hl
        omega
      have hev : ∀ r, ((x :: xs).filter (fun y => y != x)).count r % 2 = 0 := by
        intro r
        by_cases h : r = x
        · subst h
          rw [count_filter_self]
        · rw [count_filter_ne _ x r h]
          exact he r
      have h1 := ih _ hlen hev
      have h2 := he x
      have h3 : (x :: xs).count x * v x % 2 = 0 := by
        rw [Nat.mul_mod, h2]
        simp
      omega

theorem total_even (v : Nat → Nat) (cs : List (List Nat)) (h : AllEven cs) :
    total v cs % 2 = 0 := by
  rw [sum_flatten]
  exact sum_even_of_even_count v _ _ (Nat.le_refl _) h

theorem sum_const_ctx (cs : List (List Nat)) (f : List Nat → Nat) (k : Nat)
    (h : ∀ c ∈ cs, f c = k) : (cs.map f).sum = cs.length * k := by
  induction cs with
  | nil => simp
  | cons c cs ih =>
    have h1 := h c List.mem_cons_self
    have h2 := ih (fun c' hc' => h c' (List.mem_cons_of_mem _ hc'))
    simp only [List.map_cons, List.sum_cons, List.length_cons, h1, h2]
    rw [Nat.add_mul]
    omega

theorem parity_certificate_sound (cs : List (List Nat)) (he : AllEven cs)
    (ho : cs.length % 2 = 1) :
    ¬ ∃ v : Nat → Nat, ∀ c ∈ cs, ctxSum v c = 1 := by
  rintro ⟨v, hv⟩
  have h1 := total_even v cs he
  have h2 : total v cs = cs.length * 1 := sum_const_ctx cs (ctxSum v) 1 hv
  omega

theorem ctxSum_one (c : List Nat) : ctxSum (fun _ => 1) c = c.length := by
  induction c with
  | nil => rfl
  | cons a as ih =>
    simp only [ctxSum, List.map_cons, List.sum_cons, List.length_cons] at ih ⊢
    omega

theorem even_contexts_of_odd_size (cs : List (List Nat)) (d : Nat) (he : AllEven cs)
    (hd : d % 2 = 1) (hu : ∀ c ∈ cs, c.length = d) : cs.length % 2 = 0 := by
  have h1 := total_even (fun _ => 1) cs he
  have h2 : total (fun _ => 1) cs = cs.length * d :=
    sum_const_ctx cs (ctxSum (fun _ => 1)) d (fun c hc => by rw [ctxSum_one]; exact hu c hc)
  rw [h2, Nat.mul_mod, hd] at h1
  simpa using h1

theorem no_odd_size_certificate (cs : List (List Nat)) (d : Nat) (hd : d % 2 = 1)
    (hu : ∀ c ∈ cs, c.length = d) :
    ¬ (AllEven cs ∧ cs.length % 2 = 1) := by
  rintro ⟨he, ho⟩
  have := even_contexts_of_odd_size cs d he hd hu
  omega

theorem allEven_of_mem (cs : List (List Nat))
    (h : ∀ r ∈ cs.flatten, degree cs r % 2 = 0) : AllEven cs := by
  intro r
  by_cases hr : r ∈ cs.flatten
  · exact h r hr
  · simp [degree, List.count_eq_zero_of_not_mem hr]

/-! Negative fixtures for part A. -/

/-- Three contexts, rays 0 and 3 have degree 1. -/
def pathCtx : List (List Nat) := [[0, 1], [1, 2], [2, 3]]

/-- Four contexts on a 4-cycle: every ray has degree 2. -/
def cycleCtx : List (List Nat) := [[0, 1], [1, 2], [2, 3], [3, 0]]

/-- Three contexts on a triangle: every ray has degree 2, odd count. -/
def triangleCtx : List (List Nat) := [[0, 1], [1, 2], [2, 0]]

/-- The valuation 1, 0, 1, 0 on rays 0 to 3. -/
def altVal (n : Nat) : Nat := if n % 2 = 0 then 1 else 0

theorem odd_degree_valuation :
    ¬ AllEven pathCtx ∧ pathCtx.length % 2 = 1 ∧ ∀ c ∈ pathCtx, ctxSum altVal c = 1 := by
  refine ⟨fun h => ?_, by decide, by decide⟩
  have := h 0
  revert this
  decide

theorem even_count_valuation :
    AllEven cycleCtx ∧ cycleCtx.length % 2 = 0 ∧ ∀ c ∈ cycleCtx, ctxSum altVal c = 1 := by
  refine ⟨allEven_of_mem _ (by decide), by decide, by decide⟩

theorem triangle_certificate : ¬ ∃ v : Nat → Nat, ∀ c ∈ triangleCtx, ctxSum v c = 1 :=
  parity_certificate_sound triangleCtx (allEven_of_mem _ (by decide)) (by decide)

theorem even_size_triangle :
    AllEven triangleCtx ∧ triangleCtx.length % 2 = 1 ∧ (∀ c ∈ triangleCtx, c.length = 2) := by
  refine ⟨allEven_of_mem _ (by decide), by decide, by decide⟩

theorem double_count_needs_nodup :
    ¬ (total (fun _ => 1) [[0]] = (([0, 0] : List Nat).map
        (fun r => degree [[0]] r * (fun _ => 1) r)).sum) := by
  decide

/-! ### Part B: decided instances -/

/-- 3 x 3 Bool table, entries `s i j` flattened row by row: `s0 s1 s2 / s3 s4 s5 / s6 s7 s8`.
Constraints: row parities even, column parities (even, even, odd), parity as `xor`. -/
theorem mermin_peres_no_assignment :
    ∀ s0 s1 s2 s3 s4 s5 s6 s7 s8 : Bool,
      ¬ ((s0 ^^ s1 ^^ s2) = false ∧ (s3 ^^ s4 ^^ s5) = false ∧ (s6 ^^ s7 ^^ s8) = false ∧
         (s0 ^^ s3 ^^ s6) = false ∧ (s1 ^^ s4 ^^ s7) = false ∧ (s2 ^^ s5 ^^ s8) = true) := by
  decide

theorem mermin_peres_even_control :
    ∃ s0 s1 s2 s3 s4 s5 s6 s7 s8 : Bool,
      (s0 ^^ s1 ^^ s2) = false ∧ (s3 ^^ s4 ^^ s5) = false ∧ (s6 ^^ s7 ^^ s8) = false ∧
      (s0 ^^ s3 ^^ s6) = false ∧ (s1 ^^ s4 ^^ s7) = false ∧ (s2 ^^ s5 ^^ s8) = false :=
  ⟨true, true, false, true, true, false, false, false, false, by decide⟩

/-- Sign of a bit: `false` is `+1`, `true` is `-1`. -/
def sgn (b : Bool) : Int := if b then -1 else 1

theorem ghz_no_sign_assignment :
    ∀ x1 y1 x2 y2 x3 y3 : Bool,
      ¬ (sgn x1 * sgn x2 * sgn x3 = 1 ∧ sgn x1 * sgn y2 * sgn y3 = -1 ∧
         sgn y1 * sgn x2 * sgn y3 = -1 ∧ sgn y1 * sgn y2 * sgn x3 = -1) := by
  decide

theorem ghz_flipped_control :
    ∃ x1 y1 x2 y2 x3 y3 : Bool,
      sgn x1 * sgn x2 * sgn x3 = -1 ∧ sgn x1 * sgn y2 * sgn y3 = -1 ∧
      sgn y1 * sgn x2 * sgn y3 = -1 ∧ sgn y1 * sgn y2 * sgn x3 = -1 :=
  ⟨true, false, true, false, true, false, by decide⟩

/-- Pair (A, B) anti-correlated, masses scaled by 2: cell `dabc` is the mass of A=a, B=b, C=c. -/
abbrev MargAB (d000 d001 d010 d011 d100 d101 d110 d111 : Int) : Prop :=
  d000 + d001 = 0 ∧ d010 + d011 = 1 ∧ d100 + d101 = 1 ∧ d110 + d111 = 0

/-- Pair (B, C) anti-correlated. -/
abbrev MargBC (d000 d001 d010 d011 d100 d101 d110 d111 : Int) : Prop :=
  d000 + d100 = 0 ∧ d001 + d101 = 1 ∧ d010 + d110 = 1 ∧ d011 + d111 = 0

/-- Pair (C, A) anti-correlated. -/
abbrev MargCA (d000 d001 d010 d011 d100 d101 d110 d111 : Int) : Prop :=
  d000 + d010 = 0 ∧ d001 + d011 = 1 ∧ d100 + d110 = 1 ∧ d101 + d111 = 0

theorem specker_no_global_table (d000 d001 d010 d011 d100 d101 d110 d111 : Int)
    (n0 : 0 ≤ d000) (n7 : 0 ≤ d111)
    (hab : MargAB d000 d001 d010 d011 d100 d101 d110 d111)
    (hbc : MargBC d000 d001 d010 d011 d100 d101 d110 d111)
    (hca : MargCA d000 d001 d010 d011 d100 d101 d110 d111) : False := by
  unfold MargAB at hab
  unfold MargBC at hbc
  unfold MargCA at hca
  omega

theorem specker_two_pairs_table :
    ∃ d000 d001 d010 d011 d100 d101 d110 d111 : Int,
      0 ≤ d000 ∧ 0 ≤ d001 ∧ 0 ≤ d010 ∧ 0 ≤ d011 ∧ 0 ≤ d100 ∧ 0 ≤ d101 ∧ 0 ≤ d110 ∧
      0 ≤ d111 ∧ MargAB d000 d001 d010 d011 d100 d101 d110 d111 ∧
      MargBC d000 d001 d010 d011 d100 d101 d110 d111 :=
  ⟨0, 0, 1, 0, 0, 1, 0, 0, by decide, by decide, by decide, by decide, by decide, by decide,
    by decide, by decide, by decide, by decide⟩

theorem specker_needs_nonneg :
    ∃ d000 d001 d010 d011 d100 d101 d110 d111 : Int,
      MargAB d000 d001 d010 d011 d100 d101 d110 d111 ∧
      MargBC d000 d001 d010 d011 d100 d101 d110 d111 ∧
      MargCA d000 d001 d010 d011 d100 d101 d110 d111 :=
  ⟨-1, 1, 1, 0, 1, 0, 0, 0, by decide, by decide, by decide⟩

end WitnessedDifference.ContextParityCertificates
