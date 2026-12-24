---
id: "DER-500"
code: "SPINE-R3-NATURALS-FROM-SUCCESSION-PRICED-COMPOSITION"
title: "Naturals Recovered from Succession: Three Priced Clauses, the Forced Composition Law, and Counting as the Count of Occurrences"
stage: "08_succession"
status: "DERIVED"
status_detail: "LEAN4_VERIFIED_RUST_FINITE_CHECKS"
placeholder: "R3-EXIT"
lean_module: "WitnessedDifference.SuccessionNaturals"
lean_file: "fm/lean/Math/WitnessedDifference/SuccessionNaturals.lean"
receipt: "dag/derivations/08_succession/evidence/lean_receipts/wdp_succession_naturals_verification.json"
rust_module: "code/rust/math/information_theory/succession/naturals.rs"
parents:
  - "OWE-01"
  - "OWE-07"
  - "TFQ-0550"
children:
  - "DER-60"
  - "OWE-250"
  - "OWE-251"
rust_checks:
  - "code/rust/checks/checks_g02/bin/check_primitive_difference.rs"
claim_hygiene: "STRICT_COMPLIANT"
---

# DER-500: Naturals Recovered from Succession, with the Composition Law Priced

## §1. Mathematical Statement

**Claim label: DERIVED.** Labels used in this paper: DERIVED (a Lean statement checked in core Lean 4.33 under propext and Quot.sound, in the stated model), CONDITIONAL (checked, with a premise that is an owed node), OPEN (no answer is claimed), READING (an interpretation with no theorem).

Layer: formal distinction, with countermodels as structural obstructions. No operational specification and no performed witnessing is claimed. No physical reading.

Spine rung 3 exit test: "Counting and the naturals recovered from succession of occurrences, with the composition law priced."

**Setting.** A pointed step structure S is a carrier α with an origin o and a step s : α → α. No clause is assumed. Three clauses are kept apart:

- (I) `StepInjective`: s a = s b implies a = b.
- (O) `OriginFresh`: s a ≠ o for every a.
- (M) `Minimal`: every predicate that holds at o and is closed under s holds everywhere.

`stepN S n a` is n steps from a, and `iter S n = stepN S n o` is the iterate map from the host naturals.

**Recovery (DERIVED).** The iterate map commutes with origin and step and is the only map from Nat that does (`iter_zero`, `iter_succ`, `iter_unique`; no clause). It is injective under I and O (`iter_injective`) and surjective under M (`iter_surjective`). It is a bijection exactly when the three clauses hold (`iter_bijective_iff`), so the clauses are not only sufficient: each is forced by the bijection. Nat with 0 and successor satisfies the three clauses and its iterate map is the identity (`natSucc_isSuccession`, `iter_natSucc`). Any two structures satisfying the clauses correspond by a relation that is total and single-valued both ways and respects origin and step (`corr_bijective`). The bijection is stated as injective plus surjective; no inverse function is built, because core Lean without `Classical.choice` cannot turn unique existence into a function.

**Price of each clause (DERIVED).** Each clause fails in a model where the other two hold, and in each the iterate map is not a bijection:

| Dropped | Model | Other two hold | Iterate map |
|---|---|---|---|
| I | `boolRho`: Bool, origin false, every element steps to true | `boolRho_fresh`, `boolRho_minimal` | iter 1 = iter 2 (`boolRho_iter_collision`, `boolRho_not_bijective`) |
| O | `cycle n`: Fin (n+1), origin 0, step with wrap | `cycle_injective`, `cycle_minimal` | iter (n+1) = iter 0 (`cycle_iter_wrap`, `cycle_not_bijective`) |
| M | `twoChain`: Nat ⊕ Nat, origin inl 0, each chain steps within itself | `twoChain_injective`, `twoChain_fresh` | inr 0 is never reached (`twoChain_not_surjective`, `twoChain_not_bijective`) |

**Composition law (DERIVED).** `Plus S a b c` says: c is reached from a by as many steps as reach b from the origin, that is, there is n with iter n = b and stepN n a = c. It is a relation, for the same reason no inverse is built. `Coherent S` says that two step counts reaching the same element from the origin act the same way everywhere.

| Law | Clauses used | Lean | Fails without them |
|---|---|---|---|
| a + o = a | none | `plus_origin_right` | |
| o + b has value b | none | `plus_origin_left_eq` | |
| o + b = b exists | M | `plus_origin_left` | |
| a + s b = s (a + b) | none | `plus_step_right` | |
| associativity, existence form | none | `plus_assoc_exists` | |
| associativity between given sums | Coherent | `plus_assoc` | |
| totality | M | `plus_total` | `twoChain_plus_not_total` |
| single-valuedness | Coherent | `plus_functional` | `loopSwap_not_functional` (I holds, O and M fail) |
| Coherent | M alone, or I with O | `coherent_of_minimal`, `coherent_of_inj_fresh` | `loopSwap_not_coherent` |
| commutativity | M | `plus_comm` | `twoChain_comm_fails` |
| right cancellation | I, Coherent | `plus_cancel_right` | `boolRho_cancel_fails` |
| left cancellation | I, M | `plus_cancel_left` | `boolRho_cancel_fails` (the law commutes there) |
| only o has an inverse | O | `plus_conical` | `cycle_conical_fails` |

Two consequences. First, the law is not a further admission once the step is given: any operation f with f a o = a and f a (s b) = s (f a b) agrees with `Plus` (`plus_unique_law`), on Nat the law is Nat addition (`nat_plus_iff`), and under I and O it is addition of step counts on iterates (`plus_iter_iff`). Second, the prices differ from those of the bijection: M alone already gives a total, single-valued, commutative, associative law with identity (every structure with M is a quotient of the naturals); I buys cancellation; O buys only that nothing but the origin can be undone. Cancellation does not need O: the cycle is a group.

**Succession of occurrences (DERIVED).** A history is a finite list of occurrences of any type ω. Extending a history by an occurrence x is a step (`history x`), which satisfies I and O for every ω (`history_injective`, `history_fresh`). Length sends that step to the successor whatever the occurrence is (`length_step`, `length_class_step`), and n steps give length n (`history_length_iter`). Histories of one kind of occurrence, `List Unit`, satisfy I, O and M (`unitHistory_isSuccession`), so by the recovery theorem they are the naturals up to the unique correspondence. Forgetting which occurrence each entry is sends a history to the iterate of its length (`forget_eq_iter`). Appending histories is the composition law on lengths (`count_append`, `count_append_plus`). Length is the only map to Nat that is additive over append and sends each single occurrence to 1 (`count_unique`). In that sense counting is the count of occurrences.

**Relation to existing nodes (DERIVED for the two stated equations, READING otherwise).** For the typed paths of TFQ-0550, the number of steps of a path is additive over concatenation and equals the TFQ-0550 duration with every step weighted 1 (`steps_append`, `steps_eq_duration`). DER-139 (changing count), DER-134 (round counts) and DER-149 (unique length of additions-only reachability) each count occurrences of a chosen kind on their own carriers; this node does not import them and proves nothing about them. The relation is a READING: their counts are lengths of filtered histories. DER-60 completes a cancellative commutative monoid to a group; this node shows where cancellation and commutativity of the count come from (I and M) but does not instantiate DER-60's class.

## §2. Lean Correspondence

Module `WitnessedDifference.SuccessionNaturals` in `fm/lean/Math/WitnessedDifference/SuccessionNaturals.lean`, receipt `dag/derivations/08_succession/evidence/lean_receipts/wdp_succession_naturals_verification.json`: 79 theorems, axiom tally none: 67; propext: 9; propext, Quot.sound: 3. No `Classical.choice`, no `sorry`, no Mathlib. Direct import: `WitnessedDifference.Succession`.

Main statements (DERIVED):

- `iter_bijective_iff : IterBijective S ↔ StepInjective S ∧ OriginFresh S ∧ Minimal S`
- `iter_unique`, `iter_injective`, `iter_surjective`, `natSucc_isSuccession`, `corr_bijective`
- `boolRho_not_bijective`, `cycle_not_bijective`, `twoChain_not_bijective`
- `plus_total`, `plus_functional`, `plus_comm`, `plus_assoc_exists`, `plus_cancel_right`, `plus_cancel_left`, `plus_conical`, `plus_unique_law`, `nat_plus_iff`
- `boolRho_cancel_fails`, `cycle_conical_fails`, `twoChain_plus_not_total`, `twoChain_comm_fails`, `loopSwap_not_functional`
- `unitHistory_isSuccession`, `forget_eq_iter`, `count_unique`, `steps_eq_duration`

All 79 theorems of the receipt are bound to this node.

## §3. Rust Counterpart

`code/rust/math/information_theory/succession/naturals.rs` (`spine::succession::naturals`), standard library only, exact integers. It mirrors the countermodels as finite step tables and checks, by enumeration: the clause profile and the collision of each countermodel; the law tables of `bool_rho` and `cycle(n)` for n below 8 (commutative, associative, cancellative or not, conical or not); for all 1 + 4 + 27 + 256 step structures on carriers of 1 to 4 elements with origin 0, that none has all three clauses, that M gives a total single-valued commutative associative law with identity and the step law, that I adds cancellation and O adds conicality, and that without M the law is not total; and for histories over three letters up to length 4, that the count is additive and is the only weight-sum map that agrees with length. `twoChain` is infinite and is checked on a window of 200 per chain; that `Right(0)` is never reached is the Lean theorem, not the Rust check. These are finite checks and prove no general statement.

One minimum is checked in Rust only. Task: a pointed step structure where O and M hold and I fails. Comparison class: all step structures on carriers of 1 to 4 elements. Cost measure: carrier size. Result: 2, attained by `bool_rho`; a one-element carrier cannot satisfy O. It is not a Lean theorem.

## §4. Admissions, Neighbours and Labelled Claims

Admitted and still admitted:

- **The step itself (OWE-07).** Every theorem here starts from a structure whose step is given. Nothing derives that anything happens next. Rung 3's "Missing: a step that is not supplied" is unchanged.
- **The host (OWE-01).** Lean core supplies `Nat` as the index of `stepN` and `iter`, `List` as the carrier of histories, and structural recursion on both. The recovery is therefore a characterisation: any carrier with the three clauses is the host naturals up to a unique correspondence, and histories of one kind of occurrence are such a carrier. It is not a construction of the naturals from a host that lacks them.

Forced, given a step: uniqueness of the iterate map; the bijection from I, O, M and each clause from the bijection; the composition law and its uniqueness; the table of which clause each law uses; length as the unique additive unit count.

Not forced by the other two (shown by countermodel): each of I, O, M.

Owed (proposed ids, for the lead to add or drop):

- **OWE-250 (OPEN).** A recovery that does not use the host naturals as the index of iteration and host lists as histories. Here both are host inductive types.
- **OWE-251 (OPEN).** The recursion principle as a function: for a structure with I, O, M and any target with an origin and a step, a map commuting with both. Here it is carried only as the relation `Corr`, and the sum only as the relation `Plus`, because a function would need unique choice, which core Lean without `Classical.choice` does not give. A decidable-equality or search-bounded version is not attempted.

Edges (draft):

- from `OWE-01` (requires_admission): Lean 4.33 core is the host; Nat indexes iteration and List carries histories.
- from `OWE-07` (requires_admission): the step of every structure is supplied, not generated.
- from `TFQ-0550` (derives): imports WitnessedDifference.Succession; `steps_append` and `steps_eq_duration` tie the step count to FinitePath duration with unit weight.
- to `DER-60` (extends_to): I and M give the commutative cancellative count that DER-60 completes to a group; the instance is not constructed here.
- to `OWE-250`, `OWE-251` (motivates_bridge, OPEN).

## §5. Legacy Differences and Falsification Boundary

New derivation; no legacy Lean or Rust is reconstructed, and no legacy repository was read for it. The three clauses are the Dedekind-Peano clauses and the results are classical; what is new to the Codex is that they are carried in core Lean with each clause priced by a model, and tied to histories of occurrences.

Falsification boundary: the receipt fails if a theorem is removed, renamed or gains an axiom outside propext and Quot.sound.

What is not claimed: that the naturals are constructed without the host naturals; that a step exists or is generated; any statement about order, multiplication or exponentiation on the structure; any minimum beyond the Rust-only carrier-size check stated in §3; any statement about DER-134, DER-139 or DER-149 beyond the READING in §1; any physical reading of "occurrence", "history" or "step".
