# MUB paper change log and implementation plan

**AuthorityEffect:** None.

## 4 December 2026 · Derivation graph and source audit

Reviewed the graph against the Rust implementations, Lean declarations and receipts. The 42 dependency records now include an explicit local Fourier-landing route and a separate status for the complete kernel replay. A source check regenerates the Markdown reading edition from the JSON. The parity check matches 199 Lean modules and the registered Rust copies. The source reconstruction accounts for all 429 M5 paths and all 607 PIN paths with zero lost unique blobs. All ten JSONL streams have current locations under `notes/` and retain their distinct uses. The Rust graph replay reads the relocated seed receipts and reproduces the saved results. The license register records the separate canonical and standalone dependency terms. [Derivation graph](dag/derivations_dag.md) · [JSONL inventory](../notes/jsonl_inventory.md) · [Attribution and licenses](../attribution_and_licenses.md)

## 4 December 2026 · Quantitative Fourier-family witness

The full replay bound the 725 active geometric charts to the deposited label boxes. The exact overlap audit now returns a cross entry with a uniform gap greater than $1/40{,}000$. The two named tiles require two products even with free rejection of shared labels. The revised claim ledger records the supplied triple classification, the Pauli valuation and two-circulant countermodels, the dimension-ten numerical scope, and the scalar-versus-matrix boundary of the quaternionic Lean replay. The original region-pair PDF and frozen archives remain available in their original editions. [Indexed theorem](../manuscripts/forced-rays/local-replacement/fourier-witness.md) · [Pinned replay](../manuscripts/forced-rays/local-replacement/fourier-witness-replay.md)

## 4 December 2026 · Two-page forced-ray proof and reading edition

The [MUB manuscript](../manuscripts/forced-rays/README.md) owns Carroll's two-page proof, the eight-page ISP comparison, and the remaining [coverage tasks](../manuscripts/forced-rays/proof-tasks.md). MUB-26 records the four-seed phase box, including the regenerated seed 1912 graph. MUB-27 records the eight Fourier rays and their parity obstruction on Grassl's classification terms. The 24 saved outside graphs can be replayed locally. The two documentation routes lead to the same PDF and source files. [Seed replay](../verification/kits/seed-2312-fixed-cap/README.md) · [Fourier replay](../verification/kits/fourier-eight-rays/README.md)

## December 2026 · Reconstruction of the two source editions

The topical collection preserves both signed verification kits. The edition checker reconstructs all 607 entries at `c5735d7f` and all 429 entries of the M5 collection, including original link text and the hydrated family archive. The current links lead to their new locations. Original versions of edited sources remain available by their SHA-256. [Edition checker](../provenance/inventory/check_decomposition_bijection.py) · [Provenance ledger](../notes/monograph_disposition.jsonl)

## 1 December 2026 · First consolidated edition

The [paper](paper.md) brings the four research programs together. The [claim ledger](paper_claim_ledger.md) ties nine results to their terms, counterexamples and evidence. The [native Rust mathematics](../../code/rust/math/mub/README.md) belongs to the existing `omega_mub` library and executable. The [MUB Lean target](../../fm/lean/Math/MUB/README.md) brings new proofs, an existing TFQM proof and the deposited quartet into one build. All three native checks below can run locally with the repository, its pinned tools and a populated dependency cache.

### Sources and credit

| Program at [the integration revision](https://github.com/dbccpage/omega_codex/tree/a59dcac023119dac02f14177618e533d7f21563c/experiments/noah_invariant_systems_mub) | Git tree | Evidence used |
| --- | --- | --- |
| `0_mub_invariant_systems` | `6f9674b0da6d19a089c4f106ceeda92b053249b2` | The June certificates, isolated and center witnesses, verifier and dimension-ten report. |
| `1_mub_omega_extension` | `c1238b5211b19d2ba6053ff184a99f21392b8ef2` | Cycle, SDP and interval checks and the dimension-ten numerical and symmetry controls. The native package records which paths replay the arithmetic and which inspect a stored receipt. |
| `2_mub_invariant_systems_20261201` | `987da4f9cf4c4f149e036b2dd514f77e207392d7` | Erlwein's manuscript, its cited classifications, ten author verification jobs and the separate v1.3 input. The [earlier review](../manuscripts/one-equator-three-axes/1_README.md) pins the 28 payloads and the identical-tree full replay. |
| `manuscripts/mub6` | `2a745c855be57a1df732da5345c52181f55e5cd8` | Carroll's 220-file archive of proofs, controls and unresolved obligations. [Archive ledger](../manuscripts/mub6/mub6_claim_ledger.md) |

Manvir Jaswal explicitly identifies `dbccpage/theory_of_finite_quantum_mechanics`, 18 October 2026 and `SZOLLOSI_2CIRCULANT_PROOF.md` for his Proposition 9.12(b). Reference 8 gives commit `eb88d0892bd5501c7065a1dab39eede2b657f1ca`. The contemporary Omega archive preserves the argument for the 20 balanced assignments and both printed charges. Its source map also records the limits of an older generalization and a verifier that printed its final success line unconditionally. The direct citation and the surviving proof can be checked separately. The old October URL returned 404 during this review. [Acknowledgment, p. 58](https://zenodo.org/records/23991331/files/jaswal-mub6-triplets.pdf#page=58) · [Reference 8, p. 73](https://zenodo.org/records/23991331/files/jaswal-mub6-triplets.pdf#page=73) · [Preserved proof](../notes/theorem_two_circulant_parity_pairing.md) · [Historical source map](https://github.com/dbccpage/omega_codex/blob/a59dcac023119dac02f14177618e533d7f21563c/dag/derivations/integration/tfqm_pfprust_2026-11-11/units/mub_numbertheory-0.map.json#L246-L255)

Erlwein's original `proofs/QuaternionicMUB6.lean` now lives in the active MUB folder. Its bytes match the member of his v1.3 ZIP, SHA-256 `7c1206f17cd9dacd0b9201e29088397254a8436dda6972bb51705524e3193e5c`. The deposit licenses the verification code under Apache-2.0. Rust independently represents a quaternion as $a+bj$ over the twelfth cyclotomic field, while the author's Lean proof represents its four Hamilton coordinates over $\mathbb Z[\sqrt3]$. [Erlwein deposit](https://doi.org/10.5281/zenodo.24637309) · [Lean source](../../fm/lean/Math/MUB/QuaternionicMUB6.lean) · [Rust source](../../code/rust/math/mub/quaternionic_quartet.rs)

### Native verification

The reference checkout was `a59dcac023119dac02f14177618e533d7f21563c` with the additions in this edition. These commands run from the repository root.

```sh
cargo test --locked --offline --manifest-path code/rust/Cargo.toml -p omega_mub --lib -- agreement::tests two_circulant::tests quaternionic_quartet::tests
cargo run --locked --offline --manifest-path code/rust/Cargo.toml -p omega_mub --bin mub_invariant_systems -- two-circulant
cargo run --locked --offline --manifest-path code/rust/Cargo.toml -p omega_mub --bin mub_invariant_systems -- agreement-margin 6671528671451/39062500000000 1/40 1/1000
cargo run --locked --offline --manifest-path code/rust/Cargo.toml -p omega_mub --bin mub_invariant_systems -- quaternionic-quartet
lake build MUB
python -B atlas/papers/006_quantum_mechanics_and_gravity/006_mub/classification/8_checks.py --selftest
```

| Check | Result |
| --- | --- |
| Agreement | The exact positive gap is $8023514353/117187500000000$. Equality with the ceiling gives an inconclusive verdict. Negative calibration and a zero denominator are rejected. The mathematical floor is supplied to this check. |
| Laurent characters | All 80 exact coefficient cancellations hold. The missing-minus and even-charge controls break cancellation. The archived Lean result already proves a direct column pairing, parity of the lower exponent, and a count of 20 masks. The new Lean module reuses its phase exponents and checks the transpose as well. |
| Quaternionic quartet | The 144 within-basis Gram entries give squared lengths $1,24,24,24$ on the diagonals and zero off the diagonals. All 216 cross-basis norms satisfy $6\lVert g\rVert^2=L_bL_d$. Repeating an axis gives squared norm 192 in place of 96. |
| Kernel dependencies | Each of the three agreement theorems and both exponent-list theorems uses `propext`, `Classical.choice` and `Quot.sound`. For the archived pairing the dependencies vary by theorem. The three positive quartet identities report empty Lean `#print axioms` dependencies and its control uses `propext`. [Declarations and full breakdown](../../fm/lean/Math/MUB/README.md) |
| Paper Ripper | Jaswal's 1,565 record IDs form the required disjoint partition. All 2,775 original seed IDs and four restricted scopes match the topology deposit. Its Fourier receipt accounts for 383,829 shell cases. We recomputed 800 exact corner invariants across the two exceptional matrices, and rejected three damaged inputs. [Sources, checks and their limits](../classification/1_README.md) |

The atlas starting packet used a budget of 3,000 estimated tokens and the explicitly selected SQLite edition `6d86fff8b6aa9d15ca2b96e3e053e176bd86f3c8`. OWE-3527 and OWE-4822 are open recovered-source intakes sharing `recovered_claim_intake_2026_11_16`. A depth-two walk reaches the intake source OWE-3000. Their cards and the two original DAG entries were consulted at that edition. The quaternionic keyword search returned complex-basis intake cards. The quaternionic witness here comes from Erlwein's actual deposit. No atlas claim disposition changed. [Atlas operations](../../apps/codex_search/atlas/README.md) · [Pinned DAG at the first card](https://github.com/dbccpage/omega_codex/blob/6d86fff8b6aa9d15ca2b96e3e053e176bd86f3c8/dag/derivation_dag.json#L66627) · [Second card](https://github.com/dbccpage/omega_codex/blob/6d86fff8b6aa9d15ca2b96e3e053e176bd86f3c8/dag/derivation_dag.json#L99891)

## December job recovery plan as of 1 December

All ten jobs passed with Erlwein's verifier on the same December source tree. The middle column describes work already performed. The last column defines the outstanding **independent Rust/Lean recovery**. These rows can be used to decide whether a future native implementation has reached parity. [Full author replay](../manuscripts/one-equator-three-axes/evidence/full-replay.txt) · [Author's job-to-theorem map](https://github.com/dbccpage/omega_codex/blob/a59dcac023119dac02f14177618e533d7f21563c/experiments/noah_invariant_systems_mub/2_mub_invariant_systems_20261201/One_equator_three_axes_sources/checker-guide.tex)

| Job | Existing evidence | Next native acceptance check |
| --- | --- | --- |
| `published` | Native June $T_0$ Gram, kernel, complementary positivity and attaining vector. The quartet now has independent native Gram checks. | Add the December exact minimum row-ratio comparison across all 370 rows and match zero-based row 23 and its open bracket. |
| `boundary` | Author checked the boundary triple at $\alpha=1$, its all-state bound and 12 minimizers. Omega's 177-node quadrant calculation concerns a separate vector cell. | Read the actual boundary certificate, verify both cap and exterior estimates, and reproduce the 12 rays. |
| `center` | Native June exact stationary witness. The author's integer-only and guarded computations agree on the repaired bound and 36 rays. The new Rust census recomputes jet rank 132, kernel dimension 916, 36 rays, cubic rank 36 and quartic rank 90, and rejects a dropped class, a dropped ray and an altered coordinate. | The positive Gram blocks, their conditioning bound and the exact preimage of the agreement polynomial remain with Erlwein's certificate. |
| `minimum` | Author's radius, 190 vertex certificates, 2,518 strict exterior cells, and 88 local cells. | Verify their geometric union and the bound over every state, including the 12 equality rays at the endpoint. |
| `maximum` | Author's 787-square exterior cover with local comparison, and 24 minimizers at the tip. | Verify one qualifying trial state per exterior cell, the all-state bound at the tip, and the 24 equality neighborhoods. |
| `isolated` | Native sharp floor at $T_0$. Author's modular rank bounds and orbit argument give exactly 72 rays. | Recover all distinct orbit points and the two modular rank checks (1,104 and 1,470) together with the higher-degree propagation. |
| `fixed-pair` | Author's v1.4 pair and nonextension replay. The local quartet provides the four starting bases. | Check the displayed pair, the contraction and the exclusion of every third orthogonal common unbiased ray on those inputs. |
| `regular` | Author's 384 isolated rays, 32 circle labels, eight distinct circles and no triangle in their known union. | Check the isolating boxes and the all-phase circle relations, including mixed isolated/circle inner products. |
| `pairs` | The full run screened 73,536 unordered pairs, leaving 816 candidates, each covered by one of 624 quadratic or 192 cubic obstructions. | Reconstruct the candidate edge set and verify every bound against its physical threshold, preserving the $1/8$ strict test. |
| `circles` | Author's nonzero-minor conditions give generic pair obstructions and trace checks cover 96 specified label/phase pairs. | Verify each domain and its exceptional set. Extend the 96 points only where a new interval certificate proves a strictly positive margin. |

## Implementation sequence

1. **One source of evidence per claim.** Start with the archive ledger, its 220-file manifest and the Lean inventory. Walk the transitive imports and the existing Rust `native` and `campaign` callers for the claim being ported. Record its historical identifier, public source, digest, normalization, existing check and any missing input. A name match or a successful manifest comparison counts as discovery. An implementation must exercise the actual identity or certificate to count as recovered.
2. **Port the center next.** The jet rank, kernel dimension 916, 36-ray count and cubic/quartic locus ranks now have an independent Rust census and a Lean dimension count. The remaining piece is the corrected positive Gram: its dyadic blocks, the conditioning bound and the exact preimage of the agreement polynomial. Compare those against the author's inputs, and keep the altered-entry control.
3. **Move one dependency cone at a time.** Register active Lean proofs under the MUB target and keep import compatibility. Preserve historical deposits and the distinction between challenge statements and solutions. Native verifiers should reuse the repository's exact arithmetic, report scope and source hashes with the verdict, and reject missing evidence, incomplete coverage or a manifest tagged `NOT_A_CERTIFICATE`. Check each of the ten jobs above before describing the December program as recovered. Apply the same standard to the archive's open and conditional claims.
4. **Extend the mathematics on explicit terms.** The calibrated reading bound and the odd-charge consequence are available now. A further target is a nonzero closed interval on the quaternionic equal-sign curve $v=iu$. It needs outward-rounded bounds, both endpoints and a strict physical trace inequality on the whole interval. Another independent target is a single case in Jaswal's Appendix A.2 that the author flags as lacking a second computation. The dimension-ten global optimum is a separate open question.
5. **Give Anomalon a stable input.** Keep the library and its JSON-returning CLI usable without hosted inference. A transferable edition should include the paper, claim graph, versioned sources or public retrieval instructions, native commands and failure controls. A clean offline replay with the pinned toolchains and declared caches is the acceptance test for a standalone distribution. Source licenses and publication credit travel with the material.

For the wider proof landscape, the gororoba reading note describes the independent OpenAI nine-phase search, its 249,878 centers and the separate stage for two candidate bases. The BinaryVerse article gives a public introduction. The upstream comparator specifies the formal family bound of five and a Fourier identity. The external computer-assisted nonexistence of four bases and the exhaustive triplet classifications each need their own inputs. [Gororoba note, pinned edition](https://github.com/Oichkatzelesfrettschen/gororoba-quantum/blob/00f72508f590ef0de43cbb75ac17f52ac8173a47/docs/notes/papers/openai-2026-mub-dimension-six.md) · [BinaryVerse article](https://binaryverseai.com/zauner-mub-conjecture-openai-proof/) · [OpenAI formalization scope](https://github.com/openai/math/blob/7ef5c0cc5ca4b0e072b7a050fca09ab24bc6fa3a/lean/docs/266.md)

## 1 December 2026 · Pre-import system, source hunt and research handoff

The [system inventory](../provenance/system_inventory.md) dates the 151-file MUB Rust package to the parent of the Noah import and traces its Anomalon and TFQM predecessors. The Lean discovery register grew from 284 to 305 historical candidates, including the separately built Diţă proof. All 17 hashes in its Lean receipt match. Its twelve archived Rust center/neighborhood runs remain recorded against their historical sources. On this checkout the public six-part Rust invariant test passed, as did the engine adapter’s rejected-closure control. [Inventory](../../lean4/MUB/inventory.tsv) · [Diţă proof and receipts](../../dag/derivations/integration/dita_torus_replay/README.md)

OpenAI’s separate computer-assisted cardinality proof gives the value three under its documented terms. The upstream Lean comparator proves the Fourier result and the upper bound five. The new MUB-11 entry records the local sixth-root consequence of the upstream cube-fiber theorem. Its Lean kernel check passed and the Rust CLI returned three of 462 multisets. The first-moment-only counterexample is checked in both languages. [Upstream source guide](../../lean4/MUB/source_guide.md) · [Local theorem and `#print axioms` dependencies](../../fm/lean/Math/MUB/README.md)

The four active `MUB.*` modules moved from `lean4/MUB/` to `fm/lean/mub/MUB/` with their public module names and source bytes retained. The historical pairing remains an explicit Lake input. The [formal source map](../../fm/lean/Math/MUB/source_map.tsv) also locates the 305 historical candidates, including receipt-bound files, shared modules and sources from other toolchains. The [research prompt](../archive/prompts/grok_research_prompt.md) sets out the remaining per-module migration and credit decisions. The [Rust–DAG inventory](../provenance/inventory/README.md) records direct links, historical review mentions and missing mappings. The [source archive](../archive/README.md) preserves all 607 input paths across the four programs and tracks direct use in the manuscript and accompanying documents.

Verification used the integration source at `a59dcac023119dac02f14177618e533d7f21563c` plus the working changes identified by the source maps. The relevant tracked sources and DAG match the `c5735d7f` survey pin. `lake build MUB` completed all seven jobs using matching cached artifacts. A separate `lake env lean` consumer imported the four public modules from the reconfigured package and checked declarations from each. The Rust checks used `cargo test --locked --offline --manifest-path code/rust/Cargo.toml -p omega_mub --lib -- cube_fibers::tests` and the resulting test executable for `crate_tests::test_mub_crate_invariants` and `runtime_adapter::tests::hostile_exact_closure_fixture_routes_open_without_authority`. All three tests passed. The offline archive includes the hydrated 184,784,045-byte December family-minimum kit with the SHA-256 recorded in the author’s manifest.

## 1 December 2026 · Center jet rank and equality locus

This slice starts from `4478feefb` on `codex/mub-center-rank`. The census transcribes Noah Erlwein's witness member `input/mub6_t1_exact_attainment.py` inside `T1-center-proof.zip`, SHA-256 `fbf281b1994a55b5c7ac16380607c40d47080686c9d8b671671f6bc542b1e869`. Specialization follows his `check_double_point_rank.py` and `check_cubic_locus.py`. The positive Gram correction is not part of this check.

Commands run from the repository root:

```sh
cargo test --locked --offline --manifest-path code/rust/Cargo.toml -p omega_mub --lib -- center_locus::tests -- --test-threads=8
cargo run --locked --offline --manifest-path code/rust/Cargo.toml -p omega_mub --bin mub_invariant_systems -- center-locus
lake build MUB
```

| Check | Result |
| --- | --- |
| Focused Rust tests | 3 passed, 0 failed, 402 filtered out, finished in 0.65s. The clean report matches primes 1009 and 1033, 24th roots 169 and 135, radicals 401 and 375, minors 620 and 503, 36 rays, a 132-by-1,048 jet of rank 132, cubic rank 36 and quartic rank 90. Dropping the last clock class leaves 33 rays and 121 rows and withholds the kernel dimension. Altering the first coordinate moves the 1009 minor away from 620. Dropping one cubic point leaves 35 rays and cubic rank below 36. |
| `center-locus` | `accepted` is true and `kernel_dimension` is 916. Both prime records repeat the counts above. |
| `lake build MUB` | Completed successfully, 8 jobs, including `MUB.CenterLocus`. The three dimension identities report empty Lean `#print axioms` dependencies. `kernel_count_of_full_row_rank` depends on `propext` and `Quot.sound`. |

Rechecking Erlwein’s pinned archive member with `python3 code/rust/math/mub/check_center_witness.py` reproduced the radicand and all 96 rational coordinate coefficients. Five focused Rust tests passed. Adding 1 to the first eigenbasis coordinate gave signed minors 484 and 584. Adding 1009 × 1033 preserved the two clean modular reports. The exact coefficient comparison rejected both edits.

The remaining center work is Erlwein's corrected positive Gram: the dyadic blocks, the conditioning bound, and the exact preimage of the agreement polynomial. The 28,380,956-byte `face/condition.npz` is not ported. The all-state lower bound still uses that certificate. The corpus pin stays `c5735d7fd1d9e916c67e27203b0d4b987fafcd92`. The derivation graph was not regenerated.

## 1 December 2026 · Frame potential of one candidate quartet

This slice stays on `codex/mub-frame-potential`, branched from the center-locus commit. The census recomputes the native campaign's fixed ensemble: the identity basis, the Fourier basis, its quadratic chirp, and Tao's matrix. The native file stays in place. A positive defect on this ensemble is not a quartet census.

Commands run from the repository root:

```sh
cargo test --locked --offline --manifest-path code/rust/Cargo.toml -p omega_mub --lib -- frame_potential::tests -- --test-threads=8
cargo run --locked --offline --manifest-path code/rust/Cargo.toml -p omega_mub --bin mub_invariant_systems -- frame-potential
lake build MUB
python experiments/computation/code/check_live_manuscript.py
python -m unittest experiments.computation.code.tests.test_live_manuscript
```

| Check | Result |
| --- | --- |
| Focused Rust tests | 2 passed, 0 failed, 405 filtered out, finished in 0.85s. The clean report is total 45, ideal 36, defect 9, and Welch bound 192/7. A repeated Fourier basis, an altered identity entry, and a nonexistence reading are rejected. The native total on the same ensemble is 45. |
| `frame-potential` | `accepted` is true. `total` is 45, `ideal` is 36, `defect` is 9, `welch_bound` is 192/7, the bases are orthonormal, and `nonexistence_established` is false. |
| `lake build MUB` | Completed successfully, 9 jobs, including `MUB.FramePotential`. `ideal_order_two_potential`, `ensemble_defect`, and `candidate_exceeds_welch_bound` report empty Lean `#print axioms` dependencies. |
| Live computation manuscript | The checker reported 48 claim ids. `CMP-000` through `CMP-031` stay open. `CMP-G16` was the MUB row in that branch-local run. In the combined manuscript the node table keeps that ID and the frame-potential row is `CMP-G22`. The five live-manuscript tests passed. |

The computation monograph records this ensemble only after ledger row MUB-12. The row does not discharge `CMP-023`, `CMP-024`, or `CMP-025`. The corpus pin stays `c5735d7fd1d9e916c67e27203b0d4b987fafcd92`. The derivation graph was not regenerated.

## 3 December 2026 · Center, family and quaternionic certificate replay

The [Rust verifier guide](../../code/rust/math/mub/README.md) gives the inputs and commands for the native recovery of the December jobs. The isolated wall and equality ideal use the published v1.3 matrix. The center calculation checks exact first jets at 36 rays and the 916-dimensional image of the coefficient map. The family minimum uses the hydrated 184,784,045-byte kit. The quaternionic calculation extends the discrete phase checks on four equal-sign components to five closed intervals. The [formal library](../../fm/lean/Math/MUB/README.md) records the terms of the four new Lean modules. Global classification, other exceptional phases and unclassified quaternionic rays retain their separate obligations.

## 3 December 2026 · Monograph and source consolidation

The new chapters trace the June wall, finite controls, dimension-ten correction, December family extrema, quaternionic extension and archive frontiers. The [catalog](../notes/source-catalog.md) and [ZIP index](../notes/verification-kits.md) identify the underlying documents and replay inputs. The first two trees have identical import histories. Their 169 relative file pairs differ only by line endings in 69 cases. The surviving extension is the tie-breaker. The June dimension-ten packet and three further working copies resolve to the July packet. Historical byte digests remain in the pinned edition (`0613707588`). Additional `origin/main` consolidations added the Fourier–Diţă active-tile solver `mub_n6_cover` (`824fb75363`, `9ff16c291e`), the 40,922-interval full-circle `v = iu` compact cover (`9d68f8048f`), and the December exact-replay summary (`1e072d0066`).

## 3–4 December 2026 · Milestones M1–M5 Full Sovereign Recovery & Unified Monograph

### Milestone progression

- **Milestone M1 (`e672ab71fd`):** Atomic rename `experiments/noah_invariant_systems_mub -> atlas/papers/006_quantum_mechanics_and_gravity/006_mub` with full custody rebinding across Rust, Lean, Python, Markdown, and taxonomy files; `manuscripts/mub6/` preserved at Git tree `ee36f5008c21b1f50eb3fc2d7a56aa3de1791e47` and `fm/lean/Math/MUB/QuaternionicMUB6.lean` at SHA-256 `7c1206f17cd9dacd0b9201e29088397254a8436dda6972bb51705524e3193e5c`.
- **Milestone M2a (`76bde479d2`, merged in PR #848 `0388be04fd`):** Zero-float `omega_mub_math` recovery of `isolated_wall.rs`, `published_ratios.rs`, Target B1 `t1_center_gram.rs` (`T1-center-proof.zip`, Bareiss `[30,30,30,8,6,6]`, integer conditioning `sigma_916(A) > 1/32`, margin `> 61/64000`, `13.70s`), `isolated_locus.rs` (72-ray orbit + separate `Q` Macaulay-rank engine), and `family_bounds.rs` (`boundary.zip` `13.45s`, `family-maximum.zip` `6.62s`, hydrated 184.78 MB `family-minimum.zip` `46.56s` @ `35.3 MB` RSS), plus 3 core-only Lean modules (`IsolatedWall`, `CenterGramBridge`, `IsolatedLocus`, 78 public thms).
- **Milestone M2b (`3e315d2c06`, merged in PR #848 `0388be04fd`):** Zero-float `quaternionic_obstructions/` recovery (`fixed_pair`, `regular`, `pairs`, `circles`) and **Target B2** certified closed Cayley intervals on all 4 equal-sign components of $v = iu$ (`[-1/10^6, +1/10^6]` with `36/36` Rust↔Lean parity, 5-subinterval `[-1/200000, +1/200000]`, conservative `[-1/50000000, +1/50000000]`), plus `MUB.QuaternionicObstructions` (47 public thms). External PR #848 review confirmed zero mathematical defects and established the explicit conditional Lean boundaries and `isolated_locus` orbit/rank separation retained throughout this monograph.
- **Milestone M3 (`d7ea41a2d7` PR #881 & `64dd1fad55`/`221b5a8014` PR #892):** Closed P1 Windows portability in `archive_io.rs` (`read_exact_at_loop`, `#[cfg(windows)]` `seek_read`, Linux-gated `VmHWM`); delivered F11 fresh `DitaTorus` replay receipt (`replay.omega-mub.2026-12-03.json`, `68/68` SHA-256s, `12/12` covers, `min_gap_ticks >= 25,458,170`), F12 `MUB.DimensionTenStabilizer` (83 public thms) & `d10-summary`, F13 `MUB.TwoCirculant` odd-dilation + `jaswal_appendix_a2.rs`, F14 `exceptional_corners.rs` + `MUB.ExceptionalCorners`, F15 `openai_bridge.rs` + `MUB.OpenAIFiniteBridge` (46 public thms, including `W2-1` hardening), 11 new `mub_invariant_systems` CLI subcommands with two-block `isolated-locus` honesty split, 8-suite `runtime_adapter.rs` strict `Visitor`, and relocation of isolated Mathlib sub-package `fm/lean/Math/MUB/MUBN6Full/` (`v4.34.1`).
- **Milestone M4 (`0606126a6e` PR #900 + `d8e922628b` PR #903):** Migrated 7 new core-only Lean `v4.33.0` companion modules (`PrimePowerOddChar`, `WeylHeisenbergD6` [§2 Apache-2.0 §4(b) Erlwein derivative + `fm/lean/licenses/invariant-systems/LICENSE`], `SmallDimensionMUB`, `TaoLaurentRing`, `TensorComposition`, `FiniteCornerReduction`, `CombinatorialGluing`) + `ExceptionalCorners` §5 `OWE-4825` (including PR #903’s phase-representative modulo-24 equivalence proof and shared mutated-vector replay check), expanding active core-only `MUB.*` roots from `13 -> 20` (`538` public theorems across `38` audited core-only modules with `0` custom or unsound `#print axioms` dependencies), completed 100% disjoint 305-file historical Lean estate accounting, and added 10 zero-float cross-verification tests for `engine_quantum_physics::mub` (`representations/mub`) respecting `mub_domain_ownership.rs`.
- **Milestone M5 (4 December 2026):** Authored the unified 7-part monograph ([`paper/paper.md`](paper.md), preserving `#13-running-the-program` and `#exact-replays-added-on-3-december`), upgraded [`paper/paper_claim_ledger.md`](paper_claim_ledger.md) to 25 full 5-field claims (`MUB-01`–`MUB-25`) with explicit `countermodel:` / `obstructs:` entries and PR #848 boundaries, created the post-#903 program DAG ([`MUB_DERIVATIONS_DAG.md`](dag/derivations_dag.md) + [`paper/dag/mub_derivations_dag.json`](dag/mub_derivations_dag.json)), verbatim [`ATTRIBUTION_AND_LICENSES.md`](../attribution_and_licenses.md) register, and 429-entry [`monograph_disposition.jsonl`](../notes/monograph_disposition.jsonl) ledger, updated [`README.md`](../README.md), [`provenance/system_inventory.md`](../provenance/system_inventory.md), [`notes/source-catalog.md`](../notes/source-catalog.md), and [`notes/verification-kits.md`](../notes/verification-kits.md), and refreshed [`archive/source_manifest.tsv`](../archive/source_manifest.tsv), [`provenance/inventory/rust.tsv`](../provenance/inventory/rust.tsv), and language maps against `main`.

### December job recovery status as of 4 December 2026 (10 / 10 Natively Recovered in Zero-Float Rust)

| Job | Status | Native Zero-Float Rust & Core-Only Lean Verification |
| --- | --- | --- |
| `published` | **RECOVERED** | `isolated_wall.rs` + `published_ratios.rs` (370-row `F4Int` check, row 23 bracket) + `quaternionic_quartet.rs` + `MUB.IsolatedWall` (40 thms, conditional boundary) + `MUB.QuaternionicMUB6` (external v1.3 ZIP fail-closed when absent). |
| `boundary` | **RECOVERED** | `family_bounds.rs` (`boundary.zip`, `13.45s`: 55/55 digits $E_-$, 9-block exterior, 16-dim audit, 12 rays). |
| `center` | **RECOVERED (Target B1)** | `t1_center_gram.rs` (`T1-center-proof.zip`, `13.70s`: Bareiss `[30,30,30,8,6,6]` 6/6 `minors_sha256`, integer conditioning `sigma_916(A) > 1/32`, margin `> 61/64000`) + `center_locus.rs` (`132 × 1048`, kernel `916`, 36 rays) + `MUB.CenterLocus` + `MUB.CenterGramBridge` (20 thms, conditional boundary). |
| `minimum` | **RECOVERED** | `family_bounds.rs` (hydrated 184.78 MB `family-minimum.zip`, `46.56s` @ `35.3 MB` RSS: 190 disk cards, 117 integer Newton+Rouché cells, 16 near-exterior, 3,129 vertices, 2,518 outer cells, 88 terminal open cells, 12 rays, LFS guard). |
| `maximum` | **RECOVERED** | `family_bounds.rs` (`family-maximum.zip`, `6.62s`: 787 squares, 21 boxes, Hessian `> 122/100`, 24 rays, 37-digit $E_+$). |
| `isolated` | **RECOVERED** | `isolated_locus.rs` (72-ray orbit + split-prime `241`/`1201` digests in `orbit_and_kit_archive`, plus separate `Q` Macaulay-rank engine `1104/734/1470` in `independent_macaulay_rank_engine`) + `MUB.IsolatedLocus` (18 thms, conditional boundary). |
| `fixed-pair` | **RECOVERED** | `quaternionic_obstructions/fixed_pair.rs` (`fixed-pair-v1.4.zip`, `S = 10^24` & `d = 2^100` audits, no third ray). |
| `regular` | **RECOVERED** | `quaternionic_obstructions/regular.rs` (`quaternionic-regular.zip`, 384 Bareiss Krawczyk boxes, 8 circles, `589,824` mixed samples). |
| `pairs` | **RECOVERED** | `quaternionic_obstructions/pairs.rs` (`quaternionic-pairs.zip` + `cross-checks/`, 816 edges = 624 quad + 192 cubic + 192 sign-flip, 0 uncovered). |
| `circles` | **RECOVERED & EXTENDED (Target B2)** | `quaternionic_obstructions/circles.rs` (mod `241`, symbolic Gram, 96 discrete phases + canonical/5-interval/conservative Target B2 closed intervals) + `circles_compact_cover.rs` (40,922-interval full-circle `East`/`West` cover) + `MUB.QuaternionicObstructions` (47 thms, conditional boundary). |

