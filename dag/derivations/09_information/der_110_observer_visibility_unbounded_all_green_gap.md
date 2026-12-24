---
id: "DER-110"
code: "L57-OBSERVER-VISIBILITY-UNBOUNDED-ALL-GREEN-GAP"
title: "Observer Visibility: Passivity, Joint-Kernel Cover, and an Unbounded All-Green Mass Gap on the Three-Patch Family"
stage: "09_information"
spine_rung: 4
status: "DERIVED"
status_detail: "LEAN4_AND_RUST_VERIFIED"
lean_module: "WitnessedDifference.ObserverVisibility"
lean_file: "fm/lean/Math/WitnessedDifference/ObserverVisibility.lean"
receipt: "dag/derivations/09_information/evidence/lean_receipts/wdp_observer_visibility_verification.json"
parents:
  - "OWE-01"
  - "DER-43"
  - "DER-51"
children:
  - "DER-212"
rust_checks:
  - "code/rust/checks/checks_g02/bin/check_primitive_difference.rs"
  - "code/rust/checks/checks_g10/tests/test_observer_visibility_mutations.rs"
claim_hygiene: "STRICT_COMPLIANT"
---

# DER-110: Observer Visibility: Passivity, Joint-Kernel Cover, and an Unbounded All-Green Mass Gap on the Three-Patch Family

- **Statement** For every function from a reported natural size to a proposed bound, some member of the six-edge scaled family reads zero on the first coordinate and exceeds that bound in full mass. A watcher with trivial zero kernel ensures that an all-zero report implies zero mass on any finite list.

- **Holds On (Terms)** DER-110 holds on `S0_lean_core_host`. The general statements take a pointed carrier, a faithful natural-valued gauge and contractive watchers. The unbounded gap uses a specific integer-pair gauge, six edges and a chosen coordinate projection.

- **Discharges / Extends** S6.4 makes the existing result executable as a classroom comparison of two viewing strips. The source register locates the archive’s broader observer-visibility development and the separate questions of family determination and authorization.

- **Counterexamples / Excluded Scope** A zero readout under the first coordinate is compatible with arbitrarily large second coordinates. Whether a pair of parties has access to another watcher or can perform a physical measurement requires additional terms.

- **Lean / Rust / Receipt Pointers** [Maintained Lean proof](../../../fm/lean/Math/WitnessedDifference/ObserverVisibility.lean) · [Existing compiler receipt](evidence/lean_receipts/wdp_observer_visibility_verification.json) · [Viewing-strip lesson and research map](../../../education/004_u1_genesis/primitives/omega_codex_eschaton/Observer_Visibility.md). The lesson binds the source to this receipt. Atlas records the missing current Rust execution evidence.

countermodel: Give three patches (0,0) and three overlaps (0,λ). All six overlap-to-patch differences are (0,−λ). The watcher sees only their first coordinates, while their full mass is 6|λ|.

obstructs: No function of that watcher’s total readout bounds the full mass on the entire supplied family.

## §1. Mathematical Statement

**Claim label: DERIVED.** Labels used in this paper: DERIVED (a Lean statement checked in core Lean 4.33 under propext and Quot.sound, in the stated model), CONDITIONAL (checked, with a premise that is an owed node), IMPORTED (a literature result that is cited and not carried), OPEN (no answer is claimed), READING (an interpretation with no theorem).

Layer: structural obstruction over a stated finite class. The class is: a supplied pointed carrier with a `Nat`-valued gauge, watchers that are supplied contractive maps, and a finite list of edge coboundaries. The obstruction is that the watchers' all-zero reading (All-Green) does not bound the coboundary mass. This is a statement about lists of elements and `Nat` sums. It is not a measurement statement, not a statement about any real-valued norm, and it does not say which watchers a real observer has.

**The model.** A gauge `Gauge G` is a carrier with a distinguished zero and a map `nu : G → Nat` with `nu zero = 0` and faithfulness (`nu x = 0` only at zero) as supplied fields. A watcher `LinCon NG NH` is a map with the supplied field `contract`: it does not increase the gauge. For a list `xs` of elements, the mass is `I = sumNu NG xs = Σ nu x`. For a list of optional watchers the read mass `J` is `Jobs`; for one watcher it is `Jwatch`. `allGreen fs xs`: every listed watcher reads zero on every listed element.

**What is derived.**

1. Passivity: `J ≤ I` for any list of optional watchers. This is the supplied contraction field summed over the list. If `I = 0`, every listed observer has `J = 0`. Mass 0 holds iff every element is the zero.
2. Kernel cover: All-Green holds iff every element lies in the joint kernel of the watchers. This is a reformulation (a swap of two binders between two definitions) and carries no further content.
3. Three-patch witness on `Int × Int` with the l1 gauge `|x| + |y|`, a chosen list of six edges and the first-coordinate watcher: every edge coboundary is `(0, −1)`, the watcher reads zero everywhere, and `I = 6`.
4. Scaled family: the section scaled by `lam` has `I = 6·|lam|`, stays All-Green and keeps the watcher's `J` at 0. So for every bound `B` some All-Green section has `I > B`, and no function `f : Nat → Nat` gives `I ≤ f(J)` on the family.
5. Trivial-kernel soundness: a watcher with trivial kernel that reads zero on a list forces mass 0, for any supplied gauge.
6. Two `Nat` truncated-subtraction identities for the gap, stated as arithmetic, with passivity as their only structural input.
7. Six negative fixtures (§2, step 6).

**No minimum is claimed.** Item 4 is a non-existence statement. Comparison class: functions `f : Nat → Nat` applied to the single watcher's `J`. Instances: the scaled family. Quantity bounded: the mass `I`. It is not an optimum.

## §2. Derivation

Step 1 (passivity). `jobs_le_mass`: `Jobs NG NH fs xs ≤ sumNu NG xs` for every list `fs` of optional watchers; an unwatched slot adds only to `I`. `jwatch_le_mass`: `Jwatch f xs ≤ sumNu NG xs`. `i_zero_forces_every_j_zero`: from `sumNu NG xs = 0`, every `fs` in a list of observers has `Jobs NG NH fs xs = 0`. `sumNu_zero_iff`: `sumNu N xs = 0 ↔ ∀ x ∈ xs, x = N.zero`.

Step 2 (kernel cover). `allGreen_iff_joint_kernel`: `allGreen fs xs ↔ ∀ x ∈ xs, inJointKer fs x`.

Step 3 (three-patch witness). `three_patch_cob`: `∀ e ∈ patch3_edges, cob patch3_s e = (0, -1)`. `three_patch_all_green`: `allGreen [coord] (patch3_edges.map (cob patch3_s))`. `three_patch_mass`: the mass of that list is 6.

Step 4 (scaled family). `scaled_mass (lam)`: mass `6 * lam.natAbs`. `scaled_all_green (lam)`. `scaled_j_zero (lam)`: `Jwatch coord … = 0`. `unbounded_all_green_gap (B)`: `∃ lam`, All-Green and `B <` mass. `no_recovery_modulus (f : Nat → Nat)`: `∃ lam`, the watcher's `J` is 0 and `f J <` mass. The value of `J` is computed on each scaled section; it is fixed to 0 by the family.

Step 5 (trivial kernel; gap arithmetic). `trivial_kernel_sound`: if `f.toFun x = NH.zero → x = NG.zero` for all `x`, and `f` reads zero on every element of `xs`, then `sumNu NG xs = 0`. `identity_all_green_mass_zero` is the instance for the identity watcher on `Int × Int`. `gap_split_nat`: for `obs ≤ I` and `maxJ ≤ obs`, `I - maxJ = (I - obs) + (obs - maxJ)`. `disjoint_fragment_nat`: `j1 + j2 - max j1 j2 = min j1 j2`. `gap_split_instance` applies the first with `obs = Jwatch f xs`, using `jwatch_le_mass`.

Step 6 (negative fixtures).

- `non_contractive_breaks_passivity`: the doubling map on `Int` has read mass 2 against mass 1. Contraction is used.
- `unwatched_slot_strict`: `J = 3` and `I = 9` on a two-element list with one unwatched slot. `J < I` can be strict.
- `joint_kernel_depends_on_watchers`: `(0, −1)` is in the joint kernel of `[coord]` and not of `[coord, coord2]`.
- `trivial_kernel_needed`: the first-coordinate watcher has a nonzero kernel element, and some list on which it reads zero has nonzero mass. The statement is existential; the three-patch list and its mass 6 are the content of `three_patch_all_green` and `three_patch_mass` (step 3), not of this theorem.
- `gap_split_needs_observed_le_mass`, `gap_split_needs_max_le_observed`: each side condition of `gap_split_nat` is used.

## §3. Lean Correspondence

Module `WitnessedDifference.ObserverVisibility` in `fm/lean/Math/WitnessedDifference/ObserverVisibility.lean`, receipt `dag/derivations/09_information/evidence/lean_receipts/wdp_observer_visibility_verification.json`: the receipt records 26 theorems on toolchain `leanprover/lean4:v4.33.0`, axiom tally Quot.sound, propext: 8; none: 11; propext: 7. Allowed axioms are `propext` and `Quot.sound`; no `Classical.choice`, no `sorry`, no Mathlib. The receipt was read for this paper; it was not regenerated and no build was run.

All 26 theorems of the receipt are bound to this node.

Main statements (names checked against the Lean source):

- `jobs_le_mass`
- `jwatch_le_mass`
- `i_zero_forces_every_j_zero`
- `sumNu_zero_iff`
- `allGreen_iff_joint_kernel`
- `three_patch_cob`
- `three_patch_all_green`
- `three_patch_mass`
- `scaled_mass`
- `scaled_all_green`
- `scaled_j_zero`
- `unbounded_all_green_gap`
- `no_recovery_modulus`
- `trivial_kernel_sound`
- `identity_all_green_mass_zero`
- `gap_split_nat`
- `disjoint_fragment_nat`
- `gap_split_instance`
- `non_contractive_breaks_passivity`
- `unwatched_slot_strict`
- `joint_kernel_depends_on_watchers`
- `trivial_kernel_needed`
- `gap_split_needs_observed_le_mass`
- `gap_split_needs_max_le_observed`

Supporting statements bound to the node: `jwatch_zero_of_green`, `scaled_cob`.

## §4. Admissions and Neighbours

Admissions named in the DAG: `S0_lean_core_host` (OWE-01).

Edges:

- from `OWE-01` (requires_admission): Uses the Lean 4 core host logic with propext and Quot.sound only.
- from `DER-43` (derives): Same observer-kernel vocabulary: a watcher reading zero is a kernel membership statement; no Lean import.
- from `DER-51` (derives): Same obstruction vocabulary: coboundary mass and watcher passivity; no Lean import.
- to `DER-212` (extends_to; DERIVED): the observer-visibility node does not carry the legacy repair-mass witness on the scalar coupled diagram; repair_mass_ge_two and repair_mass_attained carry it on Int; cited, not imported.

## §5. Source Provenance and Differences from the Source

Recorded in the node and the module header: a core-only reconstruction, with no import, of 19L57G1 at revision `217130a61a1c591d42f746f7508ffa27b6f7b03b`, `research/observer_visibility/lean/ObserverVisibility.lean`. The header also cites counterparts written over the external math library, kept as read-only archival copies under `atlas/` and neither imported nor edited.

Differences from the source, as recorded: the length of the edge list is not carried as a coverage claim (the source's `patch3_full_coverage` is dropped); `no_recovery_modulus` quantifies over all `f` with `J` computed on each scaled section, where the source fixes the section and needs `f 0 = 0`; it concerns a single watcher and computes no maximum over observers; `trivial_kernel_sound` is for any gauge, where the source states it on `Int × Int`. The source's abelian-group laws, the gauge laws for negation and the triangle inequality, and the watcher's additivity fields are dropped because no carried statement uses them.

Named modelling inputs (not Lean axioms), as listed in the module: `nat_valued_gauge`, `contraction_bound_supplied`, `carrier_int_pair`, `l1_gauge`, `first_coordinate_readout`, `chosen_edge_list`, `max_j_not_computed`.

The edges from DER-43 and DER-51 record shared vocabulary; there is no Lean import.

## §6. Limits and What Is Not Claimed

- Passivity is the supplied contraction field summed over a list. It is not derived from anything weaker; `non_contractive_breaks_passivity` shows what happens without the field.
- `patch3_edges` is a chosen list. Nothing here relates it to a cover of anything.
- The unbounded gap is shown for one watcher (first coordinate) on one family. No maximum over several observers is computed.
- OPEN/OWED, as recorded: the equivalence of soundness with `im D ∩ ∏ K_e = {0}` over arbitrary edge lists; the dual-coefficient bound; any statement about which cover a given edge list is. The source's repair-mass witness is not carried here (DER-212 carries a version on `Int`; cited, not imported).
- Not claimed: any statement about real-valued norms, measurement, or which watchers a physical observer has; any minimum or lower bound on a cost.

## §7. Discrepancies between the DAG Text and the Lean

Two wording points in the DAG statement.

1. The statement opens with "structural obstruction over a supplied abelian group with a Nat-valued gauge". In the Lean, `Gauge` is a pointed carrier with `nu`, `nu_zero` and `nu_faith`; the module header says "A gauge here is pointed (a carrier zero), not an abelian group" and lists the group laws as dropped. The same DAG statement later says "a pointed Nat gauge supplied (unused legacy group, additivity, triangle and negation laws dropped)", which agrees with the Lean. The opening phrase is the one that does not match. Correct reading, used throughout this paper: the setting is a pointed carrier with a `Nat`-valued gauge (`Gauge`: a carrier zero, `nu`, `nu_zero`, `nu_faith`), not an abelian group; "the group zero" in the same statement is read as the carrier zero. The DAG opening is to be corrected to that setting.
2. The statement describes `trivial_kernel_needed` as "the three-patch list is All-Green with mass 6". The Lean statement is existential: `∃ xs, (∀ x ∈ xs, coord.toFun x = 0) ∧ sumNu vGauge xs ≠ 0`. The three-patch list may be the witness used in the derivation, but the theorem statement does not name it or the value 6; those are carried by `three_patch_all_green` (the three-patch list is All-Green for `[coord]`) and `three_patch_mass` (its mass is 6). This paper cites those two theorems for the three-patch and mass-6 facts, and `trivial_kernel_needed` only for the existence of a nonzero kernel element and of some zero-reading list with nonzero mass.

Every theorem name in the DAG statement is declared in the Lean file.
