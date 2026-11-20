# Projection Obstruction quick start

**Version:** v6.9.26, 2026-11-15.

| Question | First place to read |
| --- | --- |
| How soon must a product description lose correlations? | Theorem 5.1 and the two-qubit example in §6.1 |
| How far does the quadratic entropy approximation work? | The certified 1% interval in §6.4 |
| When can bond signs change the purity series? | The proof in §6.6.1 and the [square and hexagon](physical_review_a/manuscript.md) |
| How can every pair check pass while a larger measurement fails a product model? | Local Green / Global Red in §7.8 |

Open the [manuscript](../projection_obstruction.md) or its [PDF](../projection_obstruction.pdf).
Run these commands in the extracted package with Python 3.11 or newer.
For the complete standalone profile, first prepare the pinned Lean and
Mathlib dependencies and set `PROJECTION_MATHLIB`. [Lean setup](projection_formalization.md)

~~~sh
python -m pip install ".[jets]"
python verify_deposit.py --profile standalone
python -I -B code/signed_cut_purity.py
python -I -B code/republication/verify_evidence.py
~~~

The direct ring calculation uses only the Python standard library. Compare its
output with the [exact receipt](republication_evidence/signed_cut_receipt.json).
For the scope and fresh replay of the cycle-product proof, see the
[Lean guide](../lean4/README.md). For archive and sidecar verification, see
the [main README](../README.md).

## Finite certificate replay (v6.9.1)

Install the `jets` extra for the local-zero checker. In an explicitly opted-in repository integration (`PO000_NATIVE_INTEGRATION=1`),
set `OMEGA_SYMBOL_GAME_HOST` to a native host binary and make its Python host adapter importable.
The native host is not part of this package.
Run from the paper package:

```bash
python -m pytest -q code/tests/test_finite_certificates.py code/tests/test_local_persistent_zero.py
python code/replay.py --output /tmp/po000_current_replay.json
python code/verify_certificate.py /tmp/po000_current_replay.json
```

The three measurement records include an Ising five-cycle and a separable
correlated control. The two local-zero records include a commuting boundary
and a nonconstant local flow with an invariant polynomial. General theorem
dispositions are separate. A missing native host or SymPy produces an explicit
capability refusal; a verified record cannot be accepted without its checker.
See the [active dependency inventory](claim_dependencies.json) for proof scope.

## Conditional reconstruction (v6.9)

The former Appendix E (archived; now developed in the Finite QM companion) classifies three operational theories under its additional B1–B4
axioms: classical, complex quantum, and complex quantum with arbitrary
superselection sectors. Purification selects the complex quantum theory;
continuous reversible access between pure states is equivalent within this
base. This does not derive B1–B4 from finite distinctions or obstruction data.
The conclusion includes the Born pairing, standard tensor product, all effects,
and all quantum channels. Run the exact examples separately:

```bash
python -m pytest -q code/tests/test_quantum_selector.py
```

These are finite identity and counterexample checks, not a general theorem verifier.
The scoped [E.1 Lean build](../lean4/README.md) separately checks the
complexified identity package, faithful C*-image and positive cone. It does
not mechanize the block classification or operational selector.

## Finite onset certificates (v6.6)

With the SymPy extra installed, run `python -m pytest -q code/tests/test_polynomial_onset.py`
from the package root. The exact rational checker verifies model-specific lifted
annihilators and residual jets. Section 5.16 supplies the general written proof;
no new Lean build or growing-system cutoff is claimed.
