# CHSH norm-admission evidence

This directory accompanies DAG node `FQ-CHSH-NORM-ADMISSION-COMPARISON` and the [TFQ-2621 derivation note](../../dag/derivations/10_finite_qm_core/tfq_2621_chsh_norm_admission_comparison.md).

- `verify.py` replays everything below and writes `verification.json`.
- `verification.json` records the Lean compilation, the axiom report of each of the 100 theorems in `fm/lean/CHSHNormAdmission.lean`, the exact-arithmetic tests, the atlas check, a full DAG validation, and the sha256 of every input. Its `scope_passed` field covers this slice only; it does not mean the whole repository is validated.
- `checks/` holds exact finite checks that sit beside the Lean file:
  - `test_chsh_norm_characterizations.py` checks, mostly in exact rational arithmetic, plane and matrix instances of the identities the Lean theorems state in general (Apollonius, Frechet, Birkhoff-James, Schoenberg, Ficken, the spin factor, the information-causality quadratic bound, and others), plus a few classical inequalities with no Lean counterpart here (Clarkson, Hanner, the Grothendieck constant).
  - `test_chsh_norm_frontier_witnesses.py` holds exact examples around the same question (l1 descent, phase-blind interference, partial transpose, the Albert algebra, and others). Most have no Lean counterpart; they are tests of examples, not theorems.
  - `cm01` to `cm05` and `cm07` are countermodels: the l1 and l-infinity planes reach CHSH = 4; the l_p planes with p != 2 exceed 2*sqrt(2); six examples each break one requirement on the way to 2*sqrt(2); sqrt(2) is not in Q(i); and over Q(sqrt(2)) the Galois-conjugate rule sigma(c)^2 keeps Hadamard weight conservation and normalization yet gives different weights from c^2, so a fixed real embedding must be supplied. `test_chsh_norm_countermodels.py` runs them.

The norm, real linear carrier, contractive effects and unbiased binary readout are supplied. The parallelogram premise belongs only to the quadratic-bound branch. Reconstruction through Mathlib exposes its equivalence to inner-product geometry; it does not derive that premise from the earlier supplied assumptions. The classical positive global joint law is a separate comparison assumption.

What the added theorems do and do not show:

- `UpperParallelogram` (the inequality ||u+v||^2 + ||u-v||^2 <= 2(||u||^2 + ||v||^2)) already implies the parallelogram law, by substituting u+v and u-v. It is a weaker-looking form of the same premise, not an operational derivation of it.
- SO(2) two-mode reversibility asks that rotating a pair (u, v) never increases ||u||^2 + ||v||^2. That premise already measures the pair by a sum of squares, and its 45-degree case is the upper parallelogram inequality, so it gives the parallelogram law in every real normed space. It is supplied, not derived.
- Information causality enters as the quadratic condition E_I^2 + E_II^2 <= 1, with E_I = (E00 + E10)/2 and E_II = (E01 - E11)/2. The local box (1, 1, 1, 1) satisfies it, the PR box (1, 1, 1, -1) violates it, and every parallelogram geometry satisfies it. It gives CHSH <= 2*sqrt(2). It is not derived from an information measure.
- The Holder, Jordan, local-tomography, Hopf and Schur-complement results are the algebraic steps named in their docstrings (exponent arithmetic, dimension counts, a norm identity, a scalar step). They are not the full classical theorems that carry those names. The Cayley-Menger and Schur-product results are proved for points and vectors in the plane only; the Landau identity holds in every ring and its operator bound in every real inner-product space.
- The general theorems hold in every real normed space. The l1 and l-infinity failures are proved on the plane only.

Existing historical receipts and the Genesis-to-Hilbert gaps are not discharged or overwritten by this evidence.

## Reproduce

From the repository root, after `lake build CHSHAdmission` in `lean4/`:

```
python evidence/chsh_norm_admission/verify.py
```

The driver uses the toolchain named in `lean4/lean-toolchain` under `ELAN_HOME`; supply `--lean-bin PATH` if it is installed elsewhere. It recompiles the module, checks that exactly the 100 expected theorems report axioms and that those axioms are only `propext`, `Classical.choice` and `Quot.sound`, checks that the source has no `sorry`, `admit` or `axiom`, runs the exact Rust tests (`cargo test -p tfqm_chsh_norm_admission`) and the checks in `checks/`, checks atlas synchronization (`cargo test -p theory_of_finite_qm --test qm_atlas_loc`), validates the DAG, and writes a receipt bound to the source hashes. Commands and working directories in the receipt are relative to the repository.

The replay in the Rust crate `code/rust/src/chsh_norm_admission` (binary `chsh_norm_admission_replay`) uses only rational and quadratic-field arithmetic. In `checks/`, `cm03`, `cm04` and two characterization tests (Clarkson, Grothendieck) use floating point with a 1e-12 tolerance; none of their conclusions depends on a value within that tolerance of a boundary.
