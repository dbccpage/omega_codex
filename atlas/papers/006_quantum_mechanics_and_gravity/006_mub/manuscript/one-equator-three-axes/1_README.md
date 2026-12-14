# Reviewing *One equator, three axes*

Noah Erlwein’s 33-page manuscript is dated 30 November 2026 and appears in the 1 December folder. This review follows the [Paper Ripper method](../../../../../../experiments/product_paper_ripper/README.md). It covers all 14 numbered results and two classification references that determine whether the complex floor spectrum is exhaustive. [Pinned manuscript and supplement](https://github.com/dbccpage/omega_codex/tree/db62c36ccd60012ff346a007d430b50f1bc080ac/experiments/noah_invariant_systems_mub/2_mub_invariant_systems_20261201)

**Read the [four-page review (PDF)](5_dissection.pdf) or the [Markdown edition](5_dissection.md).** The [claim graph](2_dag.json) gives each result’s mathematical terms, source anchor, proof dependencies, evidence and a circumstance that would reopen it. The bibliography check matched all 28 citation keys to unique entries in the compiled bibliography. The substantive external-source audit covered the two classification papers.

## What was checked

| Evidence | Performed check and scope |
| --- | --- |
| [Full replay](evidence/full-replay.txt) | Earlier execution of the author’s ten jobs with Python 3.12.14 and NumPy 2.3.5. All passed. The December directory, including its manifest and Git LFS object reference, has identical Git tree ID at the replay and review revisions. The supplied v1.3 ZIP also matched the verifier’s digest. |
| [Manifest replay](evidence/integrity.json) | Fresh check of the sizes and SHA-256 digests for all 28 payloads, including the hydrated family-minimum archive. |
| [Integer-only center](evidence/center-integer.json) | Fresh replay of the standalone center proof with integer matrix products for conditioning. It verified 18 inputs, the same exact correction bound as the guarded floating-point conditioning run and the same 36 equality rays. This tests a second path through the author’s code. |
| [Quartet Lean output](evidence/quartet-lean.txt) | Fresh check of the original v1.3 quartet file with this repository’s pinned Lean 4.33.0. The three positive results report no axiom dependencies. The repeated-axis control reports only `propext`. The deposit also documents its historical Lean 4.20.0 workflow. |
| [Review checks](8_checks.py) | Separate symbolic calculation of the three printed probabilities, their sum of squares, both wall-to-floor conversions and the attainable upper endpoint. The checks also compute both binomial powers, check the pair partition and margins, and reject three deliberately altered inputs. |

**Lean statements.** For each basis index $b$, the integer squared column length $L_b$ is positive. Its within-basis Gram entry is $L_b$ on the diagonal and zero off the diagonal. For all $b<d$ and all column pairs, six times the squared norm of the cross Gram entry equals $L_b L_d$. These are the finite identities used to normalize the quartet. The repeated-axis test gives squared norm 192 in place of 96 for one specific cross entry. The Lean run covers these four statements. The complex extrema and the quaternionic extension obstructions use the mathematical and computational arguments identified in the graph.

## Source and replay revisions

| Input | Identifier |
| --- | --- |
| Repository revision reviewed | `db62c36ccd60012ff346a007d430b50f1bc080ac` |
| Earlier full replay revision | `f9b51a1a06efa1282602730abdc34a83fe64ab8a` |
| December directory tree at both revisions | `987da4f9cf4c4f149e036b2dd514f77e207392d7` |
| SHA-256 of the reviewed PDF | `bcd7ce537bf3f9a515a0c80355c1628bd8941c46d54e1a4acbb8eca2dcf464ad` |
| SHA-256 of external v1.3 ZIP | `57fe9a425ce49ac5519b7f460a0dbfd533e40d50541ec15561bfc3e38d177e63` |
| SHA-256 of v1.3 quartet Lean source | `7c1206f17cd9dacd0b9201e29088397254a8436dda6972bb51705524e3193e5c` |

The claim graph also pins the individual TeX inputs, compiled bibliography, manifest, verification launcher and saved receipts. The two classification PDFs were inspected at these editions.

- Cárdenes Wuttig and Tindall, *Using topology to reveal all mutually unbiased bases in dimension six*. Theorem 3(3) and Supplemental Proposition S.7 connect the two-class statement to a finite cover. Inspected PDF SHA-256 `2937fd8fd16e4db5c9d93ad9e6889edb4a6b9dbdf3bb2a2e9f0ee7c3f4d5f69b`. [arXiv v1 PDF](https://arxiv.org/pdf/2611.06917v1)
- Jaswal, *Triplets of mutually unbiased bases in dimension six* (versioned Zenodo deposit). Lemmas 9.6–9.7 supply the family parametrization and equivalences. Theorems 1.2 and 9.8 give the exhaustive route subject to Appendix A.1, including the Krawczyk margin, exceptional integer and overflow hypotheses. Inspected PDF SHA-256 `3bf535cb3fbbdd18bd3ba7bcd9bf2b87ca9866e29850f0f24c9dd9eb38e51165`. [Versioned PDF](https://zenodo.org/records/23991331/files/jaswal-mub6-triplets.pdf)

## Running the checks

From the repository root, on an edition containing the December folder, run the following with Python 3.11 or newer, SymPy and SciPy. The review used SymPy 1.14.0 and SciPy 1.17.0. The three controls change a normalized probability profile, remove one candidate’s exclusion and set a strict cubic bound to its threshold. Each must be rejected.

```sh
paper=atlas/papers/006_quantum_mechanics_and_gravity/006_mub/2_mub_invariant_systems_20261201
case_dir=atlas/papers/006_quantum_mechanics_and_gravity/006_mub/manuscript/one-equator-three-axes
python -B "$case_dir/8_checks.py" --paper "$paper" --selftest
```

The same script accepts a December directory from another checkout. Omit `--paper` to rerun the receipt, arithmetic and sampling checks using this case folder alone.

For the author’s verifier, install NumPy and use Python 3.11+ with assertions enabled. If cloning from Git, hydrate the object first. A pointer-only clone reproduced the error `Size or SHA-256 mismatch for kits/family-minimum.zip` even for `verify.py center`. The required object is 184,784,045 bytes with SHA-256 `85d24b5de08aa4c99a109659e1104de1cebec942f87d9affc5815a2cc1fe26d8`. For the full replay, download the [v1.3 ZIP](https://doi.org/10.5281/zenodo.24637309) and set `V13_ZIP` to its path.

```sh
kit="$paper/One_equator_three_axes_verification"
git lfs pull --include="$kit/kits/family-minimum.zip"
python -B "$kit/verify.py" integrity
python -B "$kit/verify.py" full --v13 "$V13_ZIP" --receipt /tmp/noah-full.json
```

To reproduce the fresh center check alone, unpack the 28 MB standalone center ZIP into an empty scratch directory. It also works when the large family-minimum file is still a pointer.

```sh
scratch=$(mktemp -d)
unzip -q "$kit/proofs/T1-center-proof.zip" -d "$scratch"
(cd "$scratch" && OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=1 python -B replay.py --integer-only --receipt center.json)
```

To reproduce the Lean check, use the same v1.3 ZIP and this repository’s pinned Lean binary. Run from the repository root with Lean 4.33.0 selected.

```sh
quartet_dir=$(mktemp -d)
unzip -q "$V13_ZIP" proofs/QuaternionicMUB6.lean -d "$quartet_dir"
lean "$quartet_dir/proofs/QuaternionicMUB6.lean"
```
