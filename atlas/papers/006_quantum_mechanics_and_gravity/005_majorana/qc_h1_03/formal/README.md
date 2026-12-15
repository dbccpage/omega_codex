# QC-H1-03 finite formal core

Node: QC-H1-03, "Disorder-ABS indistinguishability and correlated
quasiparticle poisoning device Terms (M-R6)", branch H1_MS_MAJORANA,
status in `../../../qc_limits_and_classical_solvers_dag.json`: OPEN. This directory records a finite formal
core for that node. AuthorityEffect: None. Nothing here closes the node.

## Files

- `QcH103.lean` — Lean 4 core/Init only, no imports, exact `Int`
  arithmetic, 29 theorems.
- `Audit.lean` — `#print axioms` for every theorem in `QcH103.lean`.
- `check_qc_h1_03.py` — exact-`Fraction` finite mirror, exhaustive over
  the declared instances and the admissible correlation band.
- `run_checks.sh` — forbidden-token scan, hype-word scan, Lean kernel
  check under 4.35.0, axiom audit, Python mirror.
- `RECEIPTS.md` — recorded run output and file hashes.

## Declared model

Two declared device states, `topoABS` and `disorderABS`, carry opposite
declared parity targets (`true` / `false`). The declared local
conductance bin takes the same value (1) on both. The declared
boundary-twist correlator sign takes opposite values (+1 / -1).

Two-island parity-flip weights, in sixteenths, indexed by an exact
integer correlation shift `t`: `w00 = 9+t`, `w01 = w10 = 3-t`,
`w11 = 1+t`. Marginal flip weight per island is 4/16 for every `t`.
`t = 0` is the independent case (9, 3, 3, 1); `t = 2` is the correlated
case (11, 1, 1, 3); `t = -1` is the anticorrelated endpoint
(8, 4, 4, 0). Weights are nonnegative exactly for `-1 ≤ t ≤ 3`.

## Claim ledger

Evidence classes: kernel-checked (Lean) and finite exhaustive
(Python mirror). No row carries an empirical evidence class.

| ID | Statement | Evidence | Holds on (Terms) | Boundary check |
|---|---|---|---|---|
| H103-1 | `no_decoder_of_collision`: a report colliding on two inputs with differing targets admits no decoder factoring through the report that recovers the target on both | kernel-checked, any types/functions | none beyond the two hypotheses | hypothesis fails when targets agree; statement is vacuous there |
| H103-2 | `no_local_decoder`, `no_threshold_decoder`: no decoder, and no threshold decoder at any threshold, factoring through the local bin recovers parity on both declared states | kernel-checked | ASSUMED local-bin collision; ASSUMED opposite parity labels | exhaustive decoder enumeration in the Python mirror |
| H103-3 | `twist_decoder_recovers`, `joint_decoder_recovers`, `twist_injective`: adjoining the twist sign, the parity target is recovered and the two states separate | kernel-checked | ASSUMED opposite twist signs | sign decoder checked on both states |
| H103-4 | `total_eq`, `marginalX_eq`, `marginalY_eq`, `marginals_constant`: total weight 16 and marginals 4/16 per island for every integer `t` | kernel-checked | declared weight family | Python mirror over `t` in [-5, 8] |
| H103-5 | `factorizes_iff`: cross-multiplied factorization `16*w11 = marginalX*marginalY` holds exactly at `t = 0`; every `t ≠ 0` has equal marginals and a non-factorizing joint | kernel-checked | declared weight family | `independent_case` at `t = 0`; `correlated_case` at `t = 2`; `anticorrelated_case` at `t = -1` |
| H103-6 | `bothFlip_excess`, `covarianceNumerator_eq`, `xorFlip_eq`: both-flip excess over the independent case is `t` sixteenths; scaled covariance numerator is `16*t`; xor-flip weight is `6-2t` sixteenths | kernel-checked | declared weight family | `t = 2`: both-flip 3/16 vs 1/16, xor-flip 2/16 vs 6/16 |
| H103-7 | `undercount_of_pos`, `no_undercount_of_nonpos`, `bothFlip_le_of_le`: positive `t` makes the independent-case both-flip weight an undercount; a declared bound `t ≤ T` bounds both-flip weight by `1+T` sixteenths | kernel-checked | declared weight family; `T` is a declared budget, not a device rate | sign split at `t = 0` |
| H103-8 | `admissible_iff`, `inadmissible_outside`: nonnegative weights exactly for `-1 ≤ t ≤ 3`; `t = 4` and `t = -2` are refused | kernel-checked | declared weight family | both endpoints admissible, both outside points refused |
| H103-9 | `no_marginal_decoder`, `joint_weights_decoder_recovers`: no decoder factoring through the marginal pair recovers the both-flip weight (collision between `t = 0` and `t = 2`); adjoining the joint weight tuple does | kernel-checked | declared weight family | exhaustive marginal-decoder enumeration in the Python mirror |

## Priced Terms

Used, each ASSUMED rather than derived here:

- Local conductance bin collision on the two declared states. The bin
  is a declared discretization; which binning a device report induces,
  and whether two physical states land in one bin, is empirical.
- Opposite parity labels and opposite twist-correlator signs on the
  two declared states. Whether a boundary-twist readout on a given
  device realizes that sign split is empirical.
- Symmetric two-island flip family with marginal flip weight 4/16 and
  correlation shift `t/16`. The symmetry, the marginal value, and the
  one-parameter shift form are declared choices.

Not used, each remaining a priced Term with status OPEN for this node:

- Nanowire/tetron Hamiltonian, disorder variance `sigma_V`, gap
  `Delta_0`, bath spectral density, quasiparticle rate `gamma_qp`,
  braid duration `tau_braid`. No value, bound, or threshold for
  `sigma_V / Delta_0` or `gamma_qp * tau_braid` is stated or derived;
  the `next_check` in `../../../qc_limits_and_classical_solvers_dag.json` is untouched by this core.
- Hilbert space, complex amplitudes, Born rule, tensor structure,
  Stone-type generators, continuum limits. None enters any statement;
  probabilities appear as exact rational weights over a declared
  finite family.
- Any mapping from `t` to a physical poisoning process. The budget
  form H103-7 bounds a declared weight by a declared budget; it does
  not bound a device error rate.

## What this does not establish

- That a disorder Andreev bound state and a topological state on any
  physical device share a local conductance report, at any binning.
- That a boundary-twist parity correlator on any physical device
  separates them, at any signal-to-noise level.
- That quasiparticle poisoning on any physical device is correlated
  across islands, with any sign or magnitude of `t`.
- Any threshold separating Andreev mimics from topological parity
  protection, and any consequence for QC-H1-GATE or hypothesis H1.
- Anything about chain-length scaling, logical error rates, or
  engineering viability. QC-H1-03 stays OPEN; this core records the
  finite obstruction shape that an empirical bridge would have to
  instantiate: report collision plus target separation blocks every
  decoder factoring through the colliding report, marginals can stay
  fixed while the joint moves off the factorizing value by an exact
  rational amount, and adjoining the separating report restores a
  decoder in the declared model.

## Checks

Run `bash run_checks.sh`. The standalone packet uses Lean 4.35.0; the repository `fm/lean/lean-toolchain` pins 4.33.0, so this receipt does not certify integration with that toolchain. Recorded original output: `RECEIPTS.md`.
