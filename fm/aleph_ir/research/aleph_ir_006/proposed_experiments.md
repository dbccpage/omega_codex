# Proposed experiments

AuthorityEffect: None.

Status: not launched. Stages S0–S4 are not launched. No ~100-declaration Ball was built. No normal-form contract was added. No cost was measured under the formula below.

These designs are for a later decision. They are not results.

## C0–C4 hierarchy

Provisional levels from the campaign assignment:

| Level | Compression |
|---|---|
| C0 | Shared expression subtrees |
| C1 | Normalized structural equivalence |
| C2 | Kernel-verified definitional equality |
| C3 | Proved equivalence, conditional equivalence, or transport |
| C4 | Shared generators, operations, laws, and normal forms |

The stored responses treat the 49.85% Ball figure as C0 storage. They do not treat it as C4. Whether the five levels are useful, incomplete, or the wrong cut is not settled. A later run would have to say which level it claims before it starts, and it would have to refuse a result at C0 or C2 as evidence for C4.

## Bounded Ball

Select about 100 declarations already in the report, fiber, quotient, reconstruction, and transformation-descent material. Do not use the 190,773 Math files.

Attempt `B = (G, Θ, C, R)` with `G` a shared generating structure, `Θ` typed parameters, `C` certificates, and `R` residual distinctions. Require `Decode(B, i) ≃ L_i` under one equivalence relation named before the run.

Then compute `Δ = Cost(L) - Cost(B)`. Cost includes generators, substitutions, adapters, certificates, and residuals, not only packed bytes.

If `Δ > 0`, record which level C0–C4 the saving belongs to. If `Δ ≤ 0`, record where the size went. If reconstruction fails, store the obstruction, including any pair with `N(x)=N(y)` and `q(x)≠q(y)`. A failed compression stays in the record.

The one-declaration `ballc` unpack in this campaign is not this experiment. The preserved 172-declaration Ball account is not this experiment.

## Normal-form discovery

Compare candidate structure with `omega_engine_normal_forms`, not with a new catalogue. The index at the pinned revision is `smplx.nf.contract.index.v0`. The contracts read for the packet were `nf.derivation.pdnf`, `nf.derivation.irnf`, and `nf.change.bqnf`. Six golden files sit under `omega_engine_normal_forms/_golden_nfs`.

For each candidate, name carrier, admitted operations, laws, equivalence, classification criterion, protected skeleton, erased structure, reconstruction conditions, transformation descent, composition conditions, obstruction class, residual distinctions, and verification obligations.

A candidate may instantiate a contract, refine one, relate two, show a missing hypothesis, show an unrecorded obstruction, or suggest a new contract. Do not open a contract for every detected pattern. `WeightProfile.lean` remains the packet's example of a name that is not an IRNF instance.

## Task-relative cost

`Cost(B) = S + λV + μR`, where `S` is description length, `V` is verification cost, `R` is reconstruction cost, and `λ` and `μ` are weights declared before the run. This campaign does not choose `λ` or `μ`.

A smaller `S` with a reconstruction that cannot be run is not useful compression. A vector of `(S, V, R)` may be kept if a single weighted sum hides a failed check. The formula is a proposal. It is not a theorem and not a measurement.
