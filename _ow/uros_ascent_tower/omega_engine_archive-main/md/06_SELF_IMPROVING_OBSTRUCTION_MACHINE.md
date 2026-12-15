# Omega First-Principles Review: Self-Improving Obstruction Machine

## Verdict

The repo supports a design for a self-improving obstruction machine, but not yet a complete implemented one.

Supported:

- finite terminalization theory for self-revising discovery under strong hypotheses;
- diagnostic ledgers;
- prompt packet identity;
- product analyzers and sweep terminalizer.

Unsupported:

- measured improvement from historical obstruction ledgers;
- autonomous repair-policy updates;
- protection against circular self-validation in an implemented loop.

Evidence:

- Paper 022 says it supplies finite residual terminalization for self-revising systems, not global convergence (`022...md:13-20`, `47-53`, `115-120`).
- EPK ledgers map residual readings to refused residuals, not authority (`omega_engine/crates/omega_epk/src/ledger.rs:75-88`).
- Prompt packets provide stable raw-text-free IDs (`omega_engine/crates/omega_prompt_packets/src/core.rs:1-8`, `52-80`).

## 1. What Does "Self-Improvement" Mean Here?

Weakest adequate definition:

Self-improvement is a measured improvement in future obstruction-audit performance caused by retrieval and use of prior obstruction ledgers.

It is not:

- becoming generally intelligent;
- proving every claim;
- increasing narrative confidence;
- passing a local gate;
- generating more text.

## 2. What Would Count As Measurable Improvement?

Acceptable metrics:

- fewer false `Certificate`/success labels under adversarial fixtures;
- higher precision/recall for known obstruction classes;
- fewer missing-witness rows;
- higher rate of correct typed refusals;
- lower replay mismatch rate;
- shorter path to terminal status under a fixed budget;
- better repair proposal acceptance under deterministic retest.

Unacceptable metrics alone:

- model confidence;
- number of generated repairs;
- local pass count;
- verbal plausibility;
- human liking without blind rubric.

## 3. What Data Structure Stores Past Obstruction?

Currently supported pieces:

- `EpkResidualLedger` stores `ngd`, optional `nrke`, and obstruction status (`omega_epk/src/ledger.rs:38-55`).
- Encyclopedia entries and generated ledgers store canonical theorem/proof status (`encyclopedia/readme.md:105-119`).
- Prompt packet IDs can key reports without raw prompt retention (`omega_prompt_packets/src/core.rs:52-80`).

Missing unified data structure:

```text
ObstructionLedgerEntry {
  entry_id,
  input_packet_id,
  claim_id,
  carrier_decl,
  delta_decl,
  zero_rel_decl,
  obstruction_class,
  evidence_refs,
  terminal_status,
  authority_ceiling,
  repair_attempts[],
  replay_hashes[],
  future_retrieval_tags[]
}
```

## 4. What Algorithm Reuses Past Obstruction?

Not implemented as a full loop.

Minimal algorithm:

1. Hash and packetize new input.
2. Extract candidate claims.
3. Retrieve ledger entries by claim type, obstruction class, and carrier similarity.
4. Use retrieved entries to propose decomposition and tests.
5. Run deterministic terminalizer.
6. Write new ledger entry.
7. Compare with baseline without retrieval.

The key missing evidence is step 7.

## 5. What Prevents Circular Self-Validation?

Required safeguards:

- generator cannot terminalize its own output;
- terminalizer must be deterministic and separate;
- replay hash must bind input, code version, terminalizer version, and evidence;
- learned retrieval hints cannot directly set terminal status;
- repair proposals must be retested.

Current support:

- `omega_sweep_kernel` host-stamps author/gate provenance and requires author/gate separation for survivor certification (`terminalize.rs:8-15`, `215-236`).
- `omega_types` requires `DescentWitness` and `IsAuth`, but says replay soundness is external (`authority.rs:25-33`, `517-540`).

Gap:

- No single end-to-end production loop proves these safeguards across ingestion, retrieval, repair, and retest.

## 6. What Prevents Reward Hacking Or Fake Terminalization?

Required:

- terminal statuses must be sealed or generated only by the terminalizer;
- product certificate strings must not be accepted as authority;
- validators must check witness content, replay, and scope;
- negative fixtures must try to forge success.

Current support:

- `TerminalRecord` is sealed and `Certificate` is derived only from `Decision::Certified` (`terminalize.rs:54-126`).
- Product `Certificate` is explicitly evidence-only (`terminalize.rs:19-20`).

Missing:

- cross-crate test that no product certificate becomes `CertifiedAuthority`.

## 7. What Prevents The System From Merely Becoming A Prompt Wrapper?

Required:

- structured packets;
- deterministic checks;
- replayable evidence;
- typed terminal statuses;
- residual ledger and retest.

Current support:

- prompt packets, Rust terminalizers, Lean kernels, and EPK ledgers.

Gap:

- arbitrary text still needs a robust claim extractor. Without it, the system is a disciplined prompt wrapper plus several good typed tools.

## 8. What Minimal Loop Is Implementable Now?

Manual-first loop:

```text
Input markdown
-> parse tables/claims
-> produce obstruction packet
-> classify missing evidence / owner / deadline / claim support
-> propose Meta repair
-> rerun analyzer
-> emit report with residual ledger
```

Best target: business plan or paper sweeper.

Existing support:

- `omega_business_plan_analyzer` diagnostic packet (`lib.rs:1-15`).
- `omega_sweep_kernel` terminalizer (`terminalize.rs:78-236`).

## 9. What Experiments Would Show Real Improvement?

1. Build a fixed corpus of 50 paper/business-plan inputs with human-labeled obstructions.
2. Run baseline analyzer without ledger retrieval.
3. Run ledger-assisted analyzer after each batch.
4. Measure false terminalizations, correct typed refusals, exact repairs, and unresolved residuals.
5. Freeze code and dataset hashes.
6. Publish the ledger and replay commands.

Pass condition:

- ledger-assisted run improves at least one primary metric without worsening false terminalization.

## 10. What Would Falsify The Self-Improvement Claim?

- Retrieval does not improve any metric over baseline.
- Retrieval increases false success/certificate labels.
- Same input/code/replay produces different terminal statuses without a recorded nondeterminism boundary.
- Human reviewers find that "improvements" are just looser claims.
- Ledger entries cannot be traced to evidence.

## Minimal Architecture

```text
Input
-> Claim decomposition
-> Difference extraction
-> Obligation generation
-> Descent attempt
-> Obstruction detection
-> Ledger write
-> Repair proposal
-> Retest
-> Terminal verdict
-> Memory update
-> Future retrieval
```

## Types And Interfaces Needed

```rust
trait ClaimExtractor<I> {
    type Claim;
    fn extract(&self, input: I) -> Vec<Self::Claim>;
}

trait DifferenceModel<C> {
    type Carrier;
    type Difference;
    type ZeroRel;
    fn model(&self, claim: &C) -> DifferencePacket<Self::Carrier, Self::Difference, Self::ZeroRel>;
}

trait Terminalizer<P> {
    type Status;
    type Evidence;
    fn terminalize(&self, packet: &P, evidence: &Self::Evidence) -> Self::Status;
}

trait LedgerStore<E> {
    fn write(&mut self, entry: E);
    fn retrieve(&self, query: LedgerQuery) -> Vec<E>;
}

trait RepairPolicy<P, E> {
    type Repair;
    fn propose(&self, packet: &P, evidence: &[E]) -> Vec<Self::Repair>;
}
```

## Terminal Status

`TERMINAL_RESIDUAL`: pieces are present, but the self-improving machine is not complete.
