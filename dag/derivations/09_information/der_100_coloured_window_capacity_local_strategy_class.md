---
id: "DER-100"
code: "L57-COLOURED-WINDOW-CAPACITY-AND-FINITE-LOCAL-STRATEGY-CLASS-EXCLUSION"
title: "Coloured Radius-d Window Capacity Bound, Finite-Alphabet Local Strategy Class Exclusion and 2^w Signature Capacity (N21-N22)"
stage: "09_information"
spine_rung: 4
status: "DERIVED"
status_detail: "LEAN4_AND_RUST_VERIFIED"
lean_module: "LocalStrategyCapacity"
lean_file: "fm/lean/LocalStrategyCapacity.lean"
receipt: "dag/derivations/09_information/evidence/lean_receipts/local_strategy_capacity_verification.json"
parents:
  - "OWE-01"
  - "OWE-04"
  - "DER-26"
  - "DER-23"
children:
  - "DER-167"
  - "OWE-43"
rust_checks:
  - "code/rust/checks/checks_g02/src/bin/check_primitive_difference.rs"
  - "code/rust/checks/checks_g08/tests/test_local_strategy_capacity_mutations.rs"
claim_hygiene: "STRICT_COMPLIANT"
---

# DER-100: Coloured Radius-d Window Capacity Bound, Finite-Alphabet Local Strategy Class Exclusion and 2^w Signature Capacity (N21-N22)

## §1. Mathematical Statement

**Claim label: DERIVED.** Labels used in this paper: DERIVED (a Lean statement checked in core Lean 4.33 under propext and Quot.sound, in the stated model), CONDITIONAL (checked, with a premise that is an owed node), IMPORTED (a literature result that is cited and not carried), OPEN (no answer is claimed), READING (an interpretation with no theorem).

Layer: structural obstruction over a declared comparison class. Everything is finite counting on `Nat`. It is not an operational specification of repair or of import, not a performed witnessing, and it says nothing about any view or strategy outside the declared class.

**The model.** The carrier at chain length `n` is `{0, …, n}` with the reflective chain `reflState n` of DER-23. A colouring assigns each index a colour in `Nat`. The radius-`d` colour window at `i` is the list of colours on `ball i d` (length `2d + 1`). An index is deep when `d < i` and `i + d < n`. A view `v` is window-local (`ViewLocal v colour d n`) when on the deep interior it factors through the colour window. A `LocalStrategy d` supplies, for each chain length, a colouring and a window-local view; `FiniteDeclaration k S` says one `k` bounds the colours on the carrier at every chain length. A pair is an inherited obstruction (`BaseObstructed n i j`) when the two points are distinct chain points with equal `profile1 (reflState n)`.

**What is derived.**

1. Pigeonhole, collision form: a map of the indices below `N` into values below `M` with `M < N` takes one value at two indices `p < q < N`, and `M < N` is the exact condition.
2. **Window capacity bound.** Task: separate every pair of distinct deep indices of the chain `{0, …, n}`. Comparison class: views that are window-local of radius `d` over a colouring with values below `k` on the carrier. Cost measure: the alphabet size `k` at fixed radius `d`. Bound: once `k^(2d+1) + 2d + 2 ≤ n`, two deep indices have equal windows and equal views.
3. **Strategy class bound.** Task `ClearsOn S n`: different view values on every inherited obstructed pair at chain length `n`. Comparison class: `LocalStrategy d` with `FiniteDeclaration k`. Cost measure: `k` at fixed `d`. Bound: clearing chain length `n` needs `n < k^(2d+1) + 2d + 2`; so no member clears every chain length, and no member is identity-grade.
4. Exactness, where carried: at radius 0 a `k`-colour member clearing chain length `n` exists exactly when `n < k + 2` (every `k ≥ 1`). At `k = 2`, `d = 1` a window-local view has no deep collision at `n = 11`, one below the threshold. At `k = 2`, `d = 2` the supplied member `radiusTwoMember` clears exactly `n < 2^5 + 6 = 38`. For other `k` and `d` no matching construction is carried (OWE-43).
5. Six supplied strategies are classified with exact clearing ranges (§2, step 5).
6. **Signature capacity.** Task: pairwise distinct signatures on `n` indices. Comparison class: maps into `Bool` lists of length `w`. Cost measure: the width `w`. With `2^w < n` two indices share a signature, and `2^w < n` is the exact condition.
7. Negative fixtures for the colour bound and for locality (§2, step 7).

## §2. Derivation

Step 1 (pigeonhole). `collision_of_lt`: from `∀ x < N, f x < M` and `M < N`, `∃ p q, p < q ∧ q < N ∧ f p = f q`. It is obtained from `pigeonhole_inj_le` (DER-26) by a bounded search. `collision_forced_iff`: the collision is forced for every such `f` iff `M < N` (the identity map is the countermodel at `N ≤ M`).

Step 2 (window code). `encode k l` reads a list as a base-`k` number. `digit_split` recovers a digit, `encode_lt` gives `encode k l < k ^ l.length`, `encode_inj` gives injectivity on equal-length lists with entries below `k`. `colourBall_length`: the window has length `2 * d + 1`. `mem_ball_iff` and `window_on_chain`: at a deep index the window is the symmetric one and lies on the chain. `colourBall_bounded`: its entries are below `k`.

Step 3 (window capacity). `colour_window_collision`: with colours below `k` on the carrier and `k ^ (2 * d + 1) + 2 * d + 2 ≤ n`, there are deep `i < j` with equal colour windows. `local_view_blind`: a window-local view takes equal values at deep indices with equal windows. `capacity_bound` combines them: `∃ i j, i ≠ j ∧ d < i ∧ i + d < n ∧ d < j ∧ j + d < n ∧ v i = v j`, for any view type.

Step 4 (strategy class). `baseObstructed_iff`: `BaseObstructed n i j ↔ (i ≠ j ∧ 1 ≤ i ∧ i < n ∧ 1 ≤ j ∧ j < n)`. `inherited_obstruction_iff`: such a pair exists iff `3 ≤ n`. `strategy_capacity_collision`: at the threshold some inherited obstructed pair has equal views. `clearing_alphabet_lower_bound`: `ClearsOn S n` with colours below `k` on the carrier gives `n < k ^ (2 * d + 1) + 2 * d + 2`. `finite_local_not_clears`: `FiniteDeclaration k S → ¬ Clears S`. `identityGrade_implies_clears`. `g1_class_exclusion`:

    (∀ n, k ^ (2 * d + 1) + 2 * d + 2 ≤ n → ¬ ClearsOn S n) ∧ ¬ Clears S ∧ ¬ IdentityGrade S.

Step 5 (supplied strategies).

- `bare_classification`: 8 colours, not identity-grade, clears exactly `n < 3` (`structuralColour_lt_eight`, `bare_clearsOn_iff`).
- `presence_classification`: 16 colours, clears exactly `n < 3`; `presence_same_kernel`: it identifies the same pairs as `bare`.
- `depthTwo_classification`: radius 1, 8 colours, clears exactly `n ≤ 4` (`depthTwo_clearsOn_iff`).
- `stagewise_classification`: `stagewiseFreshMark` clears, uses fewer than `n − 1` colours at stage `n ≥ 2`, is not identity-grade, and has no `k` with `FiniteDeclaration k`.
- `valued_classification`: `valued d` is identity-grade and clears at every radius, with no finite declaration (`point_code_local`).
- `radiusTwo_classification`: `FiniteDeclaration 2 radiusTwoMember`, not identity-grade, `ClearsOn radiusTwoMember n ↔ n < 2 ^ (2 * 2 + 1) + 2 * 2 + 2`.
- `radius_zero_minimum_alphabet` (`0 < k`): `(∃ S : LocalStrategy 0, FiniteDeclaration k S ∧ ClearsOn S n) ↔ n < k + 2`.
- `class_nonvacuity`: a member exists at every radius and every `k ≥ 1` (the statement asserts existence; the member supplied by its proof term, whose component functions are constant, is a property of the construction, not of the statement); a radius-1 member with 8 colours clears chain length 4 and a radius-2 member with 2 colours clears chain length 37, both lengths having an inherited obstruction; at every radius some strategy clears. `clearsOn_of_lt_three`: every strategy clears `n < 3`.
- `clears_does_not_imply_not_fires`: a clearing radius-0 strategy separates, at every `n ≥ 3`, a pair that is still an inherited obstruction.

Step 6 (signatures). `bits_length`, `bits_inj`: `bits w` is an injective width-`w` code of the numbers below `2 ^ w`. `signature_capacity`: `2 ^ w < n` gives `p < q < n` with `sig p = sig q`. `signature_capacity_exact`: forced for every `sig` iff `2 ^ w < n`.

Step 7 (negative fixtures). `colour_bound_needed`: at the threshold, a window-local view over a colouring not bounded by `k` has no deep collision. `locality_needed`: at the threshold with one colour, a view that is not window-local has no deep collision. `local_view_can_separate` (`0 < k`, radius 0): a deep collision exists exactly when `k + 2 ≤ n` (`mod_separates`). `radius_one_separates_below_threshold`: `k = 2`, `d = 1`, `n = 11`, with `11 + 1 = 2 ^ 3 + 2 + 2`, no deep collision. `all_index_locality_collapses` with `ball_left_clipped`: if locality is asked at every index, then for `d ≥ 2`, `n ≥ 3` the pair `1, 2` is an inherited obstruction with `v 1 = v 2`, with no alphabet hypothesis.

## §3. Lean Correspondence

Module `LocalStrategyCapacity` in `fm/lean/LocalStrategyCapacity.lean`, receipt `dag/derivations/09_information/evidence/lean_receipts/local_strategy_capacity_verification.json`: the receipt records 45 theorems on toolchain `leanprover/lean4:v4.33.0`, axiom tally Quot.sound, propext: 42; none: 2; propext: 1. Allowed axioms are `propext` and `Quot.sound`; no `Classical.choice`, no `sorry`, no Mathlib. The receipt was read for this paper; it was not regenerated and no build was run.

All 45 theorems of the receipt are bound to this node.

Main statements (names checked against the Lean source):

- `collision_of_lt`
- `collision_forced_iff`
- `colour_window_collision`
- `capacity_bound`
- `local_view_blind`
- `strategy_capacity_collision`
- `clearing_alphabet_lower_bound`
- `finite_local_not_clears`
- `g1_class_exclusion`
- `identityGrade_implies_clears`
- `baseObstructed_iff`
- `inherited_obstruction_iff`
- `bare_classification`
- `presence_classification`
- `depthTwo_classification`
- `stagewise_classification`
- `valued_classification`
- `radiusTwo_classification`
- `radius_zero_minimum_alphabet`
- `class_nonvacuity`
- `clears_does_not_imply_not_fires`
- `signature_capacity`
- `signature_capacity_exact`
- `colour_bound_needed`
- `locality_needed`
- `local_view_can_separate`
- `radius_one_separates_below_threshold`
- `all_index_locality_collapses`

Supporting statements bound to the node: `digit_split`, `encode_lt`, `encode_inj`, `mem_ball_iff`, `ball_left_clipped`, `window_on_chain`, `colourBall_length`, `colourBall_bounded`, `point_code_local`, `mod_separates`, `clearsOn_of_lt_three`, `structuralColour_lt_eight`, `bare_clearsOn_iff`, `presence_same_kernel`, `depthTwo_clearsOn_iff`, `bits_length`, `bits_inj`.

## §4. Admissions and Neighbours

Admissions named in the DAG: `S0_lean_core_host` (OWE-01), `M2_indexed_context_family` (OWE-04), `M3_step_history_dynamics` (OWE-04).

Edges:

- from `OWE-01` (requires_admission): LocalStrategyCapacity requires the Lean core host S0_lean_core_host.
- from `OWE-04` (requires_admission): LocalStrategyCapacity reads the Nat-indexed chain reflState and its readout profile1 (M2_indexed_context_family, M3_step_history_dynamics) in BaseObstructed, structuralColour and window_on_chain.
- from `DER-26` (derives): collision_of_lt is the collision form of pigeonhole_inj_le, obtained by a bounded search; the window bound, the strategy class exclusion and the 2 ^ w signature bound all pass through it.
- from `DER-23` (derives): Reuses reflState, profile1, ball, ball_length, profileD, depth_d_outrun and depth1_obstructions_are_exactly_middle_pairs; the inherited obstruction is equality of profile1 (reflState n) and depthTwo colours by the radius-one profile.
- to `DER-167` (derives; DERIVED): The finite computation instantiates 2 statements of this module at a stated bound and extends none of them beyond it.
- to `OWE-43` (motivates_bridge; OWED): The module carries the collision at the threshold for every alphabet size and radius and a matching construction at three parameter families only.

## §5. Source Provenance and Differences from the Source

Recorded in the node and the module header: a core-only reconstruction of 19L57G1 at revision `217130a61a1c591d42f746f7508ffa27b6f7b03b`, `lean4/Derivation/{Pigeonhole,CapacityBound,LocalStrategy,G1Class}.lean`, and of the `2 ^ w` obligation recorded in `research/limit_and_observer/CLAIM_LEDGER.md` row LO-11 (a Python computation at widths 1 to 3 and an open Lean obligation in the source). It imports `ProfilePreorderAndGenerator` and reuses `pigeonhole_inj_le` (DER-26) and `reflState`, `profile1`, `ball`, `profileD`, `depth_d_outrun`, `depth1_obstructions_are_exactly_middle_pairs` (DER-23). The header records a measured copy share of 116 of 655 code lines (17.7 percent).

Differences from the source, as recorded:

- `ViewLocal` is asked on the deep interior only. The source's all-index form over the left-clipped window makes its exclusion hold at radius `≥ 2` with the finite-alphabet hypothesis idle (`all_index_locality_collapses`). The class here is larger, so the exclusion here implies the source one.
- The colour bound is relative to the carrier `x ≤ n`.
- The source import-label field, `RecurringImport`, `OneTimeIdentity` and `Fires` (which does not read the strategy) are not carried. No sentence here says that a member of the class fires.
- The exclusion is failure to clear from the threshold on, `¬ Clears` and `¬ IdentityGrade`.
- The source `perPairFreshMark` is restated as `stagewiseFreshMark`; `presence` carries an explicit presence bit; the source below-threshold witness (`k = 2`, `d = 0`, `n = 3`) is restated as an exact criterion at radius 0.
- The `2 ^ w` bound had no source Lean statement. `radiusTwoMember`, `radiusTwo_classification` and `digit_split` have no source counterpart.

Named modelling inputs (not Lean axioms): chosen carrier `Nat` with stage carrier `{0, …, n}`; colours and strategy views in `Nat`; chosen window `ball i d`; chosen cost measures `k` and `w`; the supplied strategies, `deBruijnColour`, `radiusTwoColour` and `radiusTwoCentre`; decidable equality and order on `Nat` for the bounded search.

## §6. Limits and What Is Not Claimed

- The bound is for the whole class and is not the failure point of a given member: `depthTwo` stops clearing at `n = 5`, far below `8^3 + 4`.
- Exactness of the threshold is carried at radius 0 for every `k ≥ 1`, and for `k = 2` at radii 1 (view form) and 2 (strategy form). A matching construction at other `k` and `d` is not carried and is owed (OWE-43).
- For radius `d ≥ 3` no member with a view that is not constant is exhibited. The member that the proof term of `class_nonvacuity` supplies at every radius is constant; the theorem statement records only that a member exists.
- Strategies with a growing or unbounded alphabet (`stagewiseFreshMark`, `valued`) and views that are not window-local are outside the class and are not excluded.
- OWE-07 and OWE-13 stay OWED. The module narrows both by excluding one declared class. No acquisition, invocation or persistence of a rule is derived.
- The signature bound is a counting bound on abstract width-`w` signatures. It is not an entropy or rate statement; Shannon's source coding bound is not recovered in this node; entropy needs a real-number host, which is owed (OWE-59).

## §7. Discrepancies between the DAG Text and the Lean

One wording point, not a contradiction. The DAG text says the class "is inhabited at every radius and every k >= 1 by a constant member". The Lean statement `class_nonvacuity` asserts existence only (`∀ d k, 0 < k → ∃ S : LocalStrategy d, FiniteDeclaration k S`); that the witness is constant is a property of the term used in the derivation and of the module header's description, and is not part of the theorem statement. Otherwise every theorem name in the DAG statement is declared in the Lean file and the statements read for this paper agree with the DAG wording.
