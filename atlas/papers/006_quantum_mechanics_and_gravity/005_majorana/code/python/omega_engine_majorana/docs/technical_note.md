# Polynomial Algebraic Terminalization of Finite Majorana-Parity Verification Obstructions

This is not a claim to construct Majorana hardware. It is a polynomial-time finite algebraic terminalizer for declared parity/coherence verification carriers.

## license & COPYRIGHT

- SPDX-License-Identifier: Apache-2.0
- Copyright 2026 Jeremy H. Carroll

## Scope

The artifact operates only on declared finite carriers:

```text
C0 --D0--> C1 --D1--> C2
```

over `GF(2)`, with explicit matrices `D0`, `D1`, and residual vector `r in C1`. It checks `D1 * D0 = 0` before terminalization. No physical device claim, Majorana-zero-mode claim, or hardware replacement claim is made.

## Theorem

Given a finite cochain carrier over `GF(2)`:

```text
C0 --D0--> C1 --D1--> C2
```

with `D1 * D0 = 0`, and a residual `r in C1`, the terminalizer returns exactly one of:

```text
Exact
ClosedResidual
OpenObstruction
```

by the following finite algebraic decision:

```text
Exact           iff r is in im(D0)
ClosedResidual  iff r is not in im(D0) and D1*r = 0
OpenObstruction iff D1*r != 0
```

If `Exact`, it emits `alpha` such that `D0*alpha = r`.

If `ClosedResidual`, it emits a canonical normal form for the quotient class in `ker(D1) / im(D0)`.

If `OpenObstruction`, it emits the nonzero coherence witness `D1*r`.

The runtime is polynomial in the explicit finite matrix representation size by exact Gaussian elimination over `GF(2)`.

## Corrected GF(2) Example

Let:

```text
D0 = [[1],
      [1],
      [0]]

D1 = [[1, 1, 0]]
```

Then:

```text
D1 * D0 = 1 + 1 + 0 = 0 mod 2
```

So the carrier is a valid finite complex.

Three residuals exhibit the three terminal classes:

```text
r_exact  = [1, 1, 0]  -> Exact, alpha = [1], q1_norm = 0
r_closed = [0, 0, 1]  -> ClosedResidual, normal_form = [0, 0, 1], q1_norm = 1
r_open   = [1, 0, 0]  -> OpenObstruction, coherence_witness = [1], q1_norm = 1
```

Interpretation:

```text
Exact: the mismatch is locally generated, so the terminalizer emits certificate alpha.
ClosedResidual: the mismatch is coherent but not locally repairable.
OpenObstruction: the mismatch propagates into a higher coherence contradiction.
```

## Claim

Finite algebraic terminalization of declared parity/coherence carriers in polynomial time, with replayable certificates.

## Non-Claim

No physical Majorana generation, no hardware replacement, no room-temperature claim, no universal quantum speedup, and no claim that parity measurement alone distinguishes Majorana zero modes from trivial alternatives.

## Position

Majorana hardware protects parity physically.

Omega terminalizes finite parity obstruction algebraically.

This is not quantum hardware. This is the finite algebraic obstruction that hardware must ultimately respect.
