# B016 - Prove that positive apartness alone does not supply a quotient

- **Evidence status:** `OPEN`
- **Obligation kind:** `DERIVATION`
- **Path role:** `MANDATORY_TRUNK`
- **Dependencies:** [B013](B013_positive_apartness_witness.md), [B014](B014_relation_polarity_firewall.md), [B015](B015_apartness_observer_bridge.md)
- **Authority effect:** `None`

## Target statement

Add a no-canonical-quotient result or an explicit bridge package before B008 is invoked from
Fable data.

## Invariant

A residual quotient requires a supplied equivalence ZeroRel; positive Apart data alone do
not determine one canonically.

## Boundary

Any complement construction states classical or decidability imports and proves the
resulting equivalence laws.

## Witness

The equality/inequality finite model admits a complement after decidability is supplied.

## Falsifier

Two compatible zero-equivalences for one sparse Apart relation show nonuniqueness; closing
Apart itself collapses the wrong pairs.

## Current evidence

- Candidate Lean (2026-08-18 night walk; not estate close): `lean4/genx/_work_review_queue/grok_pd_night_20260814/B016_no_quotient_from_apartness.lean`
- GOM_010 v0.2.0 self-contained host: `coda_research/006_genesis_to_omega_to_mtheory/010_forced_trunk_assembly/lean4/PolarityHost.lean` (`GOM010.apartness_does_not_supply_unique_zero`). It proves multiplicity of compatible zero-equivalences, not absence of a natural selector, and does not close this campaign row.

- lean4/shared_kernel/primitive_difference.lean:24-65
- external 19L57G1 ContactKernel frontier

## Required deliverables and gates

- A Lean statement whose hypotheses expose every item named in the boundary.
- A positive finite fixture implementing the witness.
- A negative test or theorem implementing the falsifier.
- An axiom report and source hash bound to the checked theorem statement.
- Paper and claim-ledger wording no stronger than the checked statement.

## Nonclaims

Cantor-style diagonal witnesses and pair multiplicity do not by themselves prove no natural
selector.
