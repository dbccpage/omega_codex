---
id: "DER-117"
code: "CW-ACTION-SUFFICIENCY-HELLY2-ACT1-ID11"
title: "Choice-Free Action Sufficiency on Listed Carriers, Helly-2 Failure, and Acting Cost 1 versus Identification Cost 11 on One Fixture"
stage: "09_information"
spine_rung: 4
status: "DERIVED"
status_detail: "LEAN4_AND_RUST_VERIFIED"
lean_module: "WitnessedDifference.ActionSufficiency"
lean_file: "fm/lean/Math/WitnessedDifference/ActionSufficiency.lean"
receipt: "dag/derivations/09_information/evidence/lean_receipts/wdp_action_sufficiency_verification.json"
parents:
  - "OWE-01"
  - "TFQ-0626"
  - "DER-11"
  - "DER-52"
children:
  - "DER-152"
rust_checks:
  - "code/rust/checks/checks_g02/src/bin/check_primitive_difference.rs"
  - "code/rust/checks/checks_g10/tests/test_action_sufficiency_mutations.rs"
  - "code/rust/checks/checks_g06/src/bin/check_acquisition_minimax.rs"
claim_hygiene: "STRICT_COMPLIANT"
---

# DER-117: Choice-Free Action Sufficiency on Listed Carriers, Helly-2 Failure, and Acting Cost 1 versus Identification Cost 11 on One Fixture

## §1. Mathematical Statement

**Claim label: DERIVED.** Labels used in this paper: DERIVED (a Lean statement checked in core Lean 4.33 under propext and Quot.sound, in the stated model), CONDITIONAL (checked, with a premise that is an owed node), IMPORTED (a literature result that is cited and not carried), OPEN (no answer is claimed), READING (an interpretation with no theorem).

Layer: formal distinction for the iff (a policy on the report exists iff every occupied report class has a common permitted action); structural obstruction and exact finite comparison for the two fixtures. It is not an operational specification, not a performed witnessing, not a statement about institutions or mandates, and not a general optimisation theorem.

**The model.** Models are listed in `ps : List P`. A report is `Q : P → D` with decidable equality on `D`. Permissions are a `Bool` table `allowed : P → Act → Bool`. Actions are listed in `acts`, with a declared default `dflt`. A policy is `pi : D → Act`.

**What is derived.**

1. **Action sufficiency.** A listed policy (every `pi d` in `dflt :: acts`) with `allowed p (pi (Q p)) = true` for every listed `p` exists iff every listed `p0` has an action of `dflt :: acts` that is permitted for all listed `p` with `Q p = Q p0`. The policy is built by `List.find?` over the fibre test, falling back to the default; no choice principle is used.
2. If `acts` lists every action, the restriction to listed actions can be dropped.
3. The default is an admission: with an empty action type the fibre condition holds vacuously and yet no function `Unit → Empty` exists.
4. Deciding a query `q` from the report is the bridge's `FiberConstant Q q`, over a full listing of the carrier.
5. **Fixture three-way-v1.** Three models with permitted actions `{a, b}`, `{b, c}`, `{a, c}` pairwise share an action and have none in common. So no policy on a constant report exists, while the full two-test signature admits one.
6. **Two minima on the fixture.** Comparison class for both: the non-repeating adaptive trees over exactly the tests `t1`, `t2` (stop, or run a test and branch on its Boolean outcome); there are 9, all listed. Cost measure for both: the worst case over the three models of the total price of the tests on that model's path, with prices 1 and 10.
   - Acting. Task: every leaf's models share a permitted action. Minimum: 1.
   - Identifying. Task: every leaf is reached by at most one model. Minimum: 11.

   Both are values on this fixture with these prices. The ratio 11 to 1 is not a general bound.

## §2. Derivation

Step 1 (the fibre test and the policy). `fiberOK_iff`: `fiberOK ps Q allowed d a = true ↔ ∀ p ∈ ps, Q p = d → allowed p a = true`. `policy_listed`: `policy ps Q allowed acts dflt d ∈ dflt :: acts`. `policy_fiber_ok`: if some `a ∈ dflt :: acts` passes the fibre test at `d`, the policy's action at `d` passes it.

Step 2 (the iff). `policy_iff_fibers`:

    (∃ pi : D → Act, (∀ d, pi d ∈ dflt :: acts) ∧ ∀ p ∈ ps, allowed p (pi (Q p)) = true)
      ↔ (∀ p0 ∈ ps, ∃ a ∈ dflt :: acts, ∀ p ∈ ps, Q p = Q p0 → allowed p a = true).

`policy_iff_fibers_complete` (hypothesis `∀ a, a ∈ acts`): the same with unrestricted `pi` and unrestricted `a`.

Step 3 (the default). `empty_fiber_condition_vacuous`: over `([] : List Unit)` and `([] : List Empty)` the fibre condition holds. `empty_action_no_policy`: `¬ Nonempty (Unit → Empty)`.

Step 4 (queries). `query_policy_iff_fiberConstant` (hypothesis `∀ p, p ∈ ps`): a policy with values in `dflt :: ps.map q` and `pi (Q p) = q p` on the list exists iff `WitnessedDifference.ProposalAdmissionBridge.FiberConstant Q q`.

Step 5 (Helly-2 failure). `helly_pairwise_share`: any two listed models share a listed permitted action. `helly_no_common_action`: no listed action is permitted for all three. `helly_no_constant_policy`: no listed policy on the constant report `Unit`. `full_signature_policy`: a listed policy on the report `signature : Mod → Bool × Bool` exists.

Step 6 (the comparison class). `allTrees_length`: `allTrees.length = 9`. `allTrees_complete`: every tree with `nr [] t = true` is in `allTrees`. `allTrees_nonrepeating`: every listed tree is non-repeating.

Step 7 (the minima). `act_min_cost`: `(∃ t ∈ allTrees, solvesAct t ∧ worst t = 1) ∧ (∀ t ∈ allTrees, solvesAct t → 1 ≤ worst t)`. `identify_min_cost`: the same with `solvesId` and 11. Class-level forms: `act_min_cost_class` (`nr [] t = true → solvesAct t → 1 ≤ worst t`) and `identify_min_cost_class` (`… → 11 ≤ worst t`).

Step 8 (negative fixtures). `stop_not_acting`: the zero-test tree does not solve acting. `t2_alone_acting`: `t2` alone solves acting at cost 10, so the minimum does compare trees. `t1_alone_not_identifying`, `t2_alone_not_identifying`: neither test alone identifies.

## §3. Lean Correspondence

Module `WitnessedDifference.ActionSufficiency` in `fm/lean/Math/WitnessedDifference/ActionSufficiency.lean`, receipt `dag/derivations/09_information/evidence/lean_receipts/wdp_action_sufficiency_verification.json`: the receipt records 25 theorems on toolchain `leanprover/lean4:v4.33.0`, axiom tally Quot.sound, propext: 7; none: 4; propext: 14. Allowed axioms are `propext` and `Quot.sound`; no `Classical.choice`, no `sorry`, no Mathlib. The receipt was read for this paper; it was not regenerated and no build was run.

All 25 theorems of the receipt are bound to this node.

Main statements (names checked against the Lean source):

- `policy_iff_fibers`
- `policy_iff_fibers_complete`
- `policy_listed`
- `policy_fiber_ok`
- `fiberOK_iff`
- `empty_fiber_condition_vacuous`
- `empty_action_no_policy`
- `query_policy_iff_fiberConstant`
- `helly_pairwise_share`
- `helly_no_common_action`
- `helly_no_constant_policy`
- `full_signature_policy`
- `allTrees_length`
- `allTrees_complete`
- `allTrees_nonrepeating`
- `act_min_cost`
- `identify_min_cost`
- `act_min_cost_class`
- `identify_min_cost_class`
- `stop_not_acting`
- `t2_alone_acting`
- `t1_alone_not_identifying`
- `t2_alone_not_identifying`

Supporting statements bound to the node: `nr_nil_tree_stop`, `nr_one_tree`.

## §4. Admissions and Neighbours

Admissions named in the DAG: `S0_lean_core_host` (OWE-01).

Edges:

- from `OWE-01` (requires_admission): Lean 4.33 core as host logic carries the list quantifiers, find? construction and decided fixtures.
- from `TFQ-0626` (derives): The query corollary uses FiberConstant of ProposalAdmissionBridge, imported by this module.
- from `DER-11` (extends_to): Sits beside choice-free finite report decoding: the policy exists iff the fibers have a common permitted action, built without a choice principle.
- from `DER-52` (extends_to): Sits beside overlap frustration: three models whose pairs share an action while no triple does.
- to `DER-152` (extends_to; DERIVED): sits beside the adaptive test trees and cost fixture of ActionSufficiency without importing it; adds the exact budget recursion equal to bounded valid plans and the depth 2 versus fixed 3 fixture

## §5. Source Provenance and Differences from the Source

Recorded in the node and the module header: a core-only reconstruction of the CW repository at revision `15df75f8c153e30a7f5902447fef7e310ed10b2d`: `lean4/Finite.lean` (`policy_iff_fibers`, which there uses a choice principle and a chosen witness), `documentation/programme/research_core.md` sections 3 to 5, `documentation/programme/claims.md` (ACT-04, ACT-05, ACT-06), `fixtures/institution.json` (fixture `three-way-v1`); the header also names `witnessed_decisions/demo.py`. The module imports `WitnessedDifference.ProposalAdmissionBridge` for `FiberConstant`.

Differences from the source, as recorded: listed carriers and `find?` in place of the choice principle; the policy is restricted to listed actions, because with an unrestricted `pi` the forward direction would give an action not in `acts`, so the iff would not hold as stated; the source's no-solution certificate (ACT-06) is not carried as a general theorem; the full-signature passage is carried as one instance; ACT-04 is carried by the three Helly statements on the fixture, not on arbitrary families.

Named modelling inputs (not Lean axioms): `DecidableEq` on reports; listed carriers; `Bool`-valued permissions as a stipulated table; the declared default action; a deterministic truthful test table with the true model among the three; `Nat` prices 1 and 10.

## §6. Limits and What Is Not Claimed

- Nothing is said about models or actions outside the lists.
- The two minima are over 9 trees on one fixture. They are not general bounds on acting against identifying.
- OPEN/OWED, as recorded: the general no-solution certificate; other fixtures; budgets; unreliable, repeated or randomized tests.
- Not claimed: any mandate or institutional reading; any entropy or rate statement.

## §7. Discrepancies between the DAG Text and the Lean

None found: every theorem name in the DAG statement is declared in the Lean file, and the Lean statements read for this paper agree with the DAG wording.
