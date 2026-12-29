# DDC Python (own reimplementation)

AuthorityEffect: None. Independent Python implementation of Discrete
Deformation Calculus semantics, written from the ANA-080-DDC paper
(`paper.md`) and a review of the stale Rust `code/rust/wdp/ddc/`
(scheduled for deletion). Canonical alphabet owner in Rust remains
`omega_types::ddc_op::DdcOp`; this package mirrors its rules, it does
not replace that owner.

Proposed repo path: `code/python/ddc/` (new top-level Python home;
alternatively `atlas/papers/000_anomalon_cosmos/ANA-080-DDC/code/ddc/`
next to the paper — Jeremy's call).

Modules: `alphabet` (8 letters {E,R,C,I,Λ,D,M,T}, aliases, strict/legacy
dialects), `tape` (canonical validation: empty refused, P/CP
UnknownLetter, T absorbing, after M only C/Λ/T, M binds next letter
only; partial composition; refusal/intake vocabularies), `cochain`
(F2 segment d1∘d0=0, phi/gamma diagnostics, simplex segment, integer
triangle closure, Maurer–Cartan deformation admissibility), `ops`
(per-op laws as coded in Rust op_verification, residual-progress
guard), `rational` (exact residual grammar, JSON floats refused).
Exact int/Fraction only.

Run: `python3 -m unittest ddc.test_ddc` from `code/python/` (31 tests).

Fences: gamma := Hamming weight of d1(residual) is this package's
definition (Rust delegated gamma2 outside the reviewed directory);
witnesses are caller booleans unbound to artifacts; trace equivalence
undefined in paper and not implemented; candidate normal forms are
candidates, not theorems; E-law follows Rust code (before already
Exact), which contradicts the Rust header table and is stricter than
paper Law 7 (monotonicity).
