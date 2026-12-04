---
id: "OWE-34"
code: "TRANSLATION-EVENT-LIST-SELECTION-RULE"
title: "Selection Rule or Canonicity for the Target Event Lists of a Commuting Translation Between Step Systems"
stage: "08_succession"
spine_rung: 3
status: "OWED"
status_detail: "PRICED_PROOF_OBLIGATION"
dag_layer: "6_OWED_BRIDGES"
parents:
  - "DER-127"
children: []
ledger_rows:
  - "N14"
  - "N15"
claim_hygiene: "STRICT_COMPLIANT"
---

# OWE-34: Selection Rule or Canonicity for the Target Event Lists of a Commuting Translation Between Step Systems

**Checked price at DER-14202.** Event-list selection is needed on the unrestricted class. Endpoints agree for a fixed encoding, and run-injectivity suffices for uniqueness. [Derivation report](../08_spine/ready_obligations_2026_11_20.md)

The original obligation and its earlier evidence follow.

## §1. What Is Owed

**Claim label: OWED.** Labels used in this paper: DERIVED (a Lean statement checked in core Lean 4.33 under propext and Quot.sound, in the stated model), FIXTURE (a decided finite instance), COMPUTED (a finite enumeration recorded in the node, bounded as stated), OWED (no Lean statement is carried), OPEN (no answer is claimed), READING (an interpretation with no theorem).

Setting: the commuting translation `Sim g f` of `WitnessedDifference.SimulationCycleCollapse`
(DER-127), with fields `enc : S -> sigma` (encoding), `tr : S -> E -> List eps` (the target event
list of each source event) and `comm : run f (tr s e) (enc s) = enc (g s e)`.

Owed, one of:

- a rule that produces `tr` from the source step system (for a described class of sources), so
  that the square commutes; or
- a statement that no such rule exists;

together with a statement of whether the resulting translation is determined up to a stated
relation (canonicity).

In plain English: when one step system is simulated in another, who chooses which target events
stand for each source event, and is the choice forced?

## §2. Why It Is Owed

Every carried statement about translations takes `tr` as supplied data. Nothing in the module
chooses it. The legacy claims table lists selection and canonicity as open with no result (item
NB-15). Because the counter-encoding refutation of DER-127 shows that a commuting square with an
injective encoding can be had cheaply, the content of a translation lies in which `tr` is used,
so leaving it unselected is a real gap and not a formality.

Admission while open (`translation_event_list_selection_terms`): the target event lists of
the translation are supplied by the author of the translation.

## §3. Partial Results Already Carried

In `fm/lean/Math/WitnessedDifference/SimulationCycleCollapse.lean` (DER-127), all with `tr` supplied:

- a translation lifts runs and reachability: `run_trHist`, `lift_reach`;
- a source cycle is sent to equal cores: `lift_cycle_core`;
- an injective core of the encoding forces the source to have no cycle through two states:
  `acyclic_of_core_injective`;
- translations exist too easily to be informative on their own: `counter_encoding` (every system
  with an injective numbering commutes into the register host with an injective encoding and
  constant core) and `rot_const_sim_exists`.

These bound what any selected translation can do. None of them selects one.

## §4. What Would Discharge It

Either of:

- a core-only Lean construction of `tr` from a described class of source systems, with the
  commuting square derived, and a statement of the relation up to which it is determined;
- a carried countermodel: two translations with the same encoding that differ on a target
  observation factoring through the core, stated with its comparison class.

A negative answer (no rule) needs its class of rules stated; otherwise it is not a theorem.

## §5. Admission and Neighbours

Admissions named by the DAG node: `translation_event_list_selection_terms`.

Admission defined by this node: `translation_event_list_selection_terms`.

Edges:

- from `DER-127` (motivates_bridge): The commuting translation carries runs and cycles but takes its target event lists as supplied data.

No Lean file, module or receipt is attached to this node. Node doc reference: `dag/derivations/integration/legacy_2026-11-09/WAVE4_OWED.md`.

## §6. Source Provenance

Recorded in the node: 19L57G1@217130a `research/native_bridge/CLAIMS.md` (event selection), and
`WAVE3_REPORT.md` section 8 (SimulationCycleCollapse) of this repository's integration notes.
The integration note `dag/derivations/integration/legacy_2026-11-09/WAVE4_OWED.md` records that this
node covers NB-15 only (NB-17 was dropped there), and that OWE-12, which the module docstring
mentions, is about a different bridge and is not a duplicate.

## §7. What Is Not Claimed

- No selection rule is claimed and no non-existence is claimed.
- Canonicity is not claimed in either direction.
- This node says nothing about whether a step of the source is itself supplied or generated; that
  is OWE-07 and OWE-13 on this rung.

## §8. Discrepancies

None found: every Lean name this paper cites as carried was checked against the named source file, and the items the node lists as not carried were checked to be absent.
