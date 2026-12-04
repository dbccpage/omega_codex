# LGGR / PFP / CW integration: plan for waves C and D (draft for approval)

Drafted 2026-11-11 against omega_codex main `76df7a9` (438 nodes, max DER-195, max OWE-61; open PR #46 holds OWE-62..63). Inputs: `PLAN.md` sections 2 to 4, `WAVEB_REPORT.md` section 8, the 63 unit maps and verifier files in `units/`, and the current DAG and `lean4/` tree on main. Nothing is built yet.

Spec files (same shape as `waveB.json`, verifier corrections applied, legacy sources prefixed with repo and pin):
- `waveC.json`: 23 slices, 44 unit slices, 105 legacy results.
- `waveD.json`: 5 slices, 80 unit slices, 463 legacy results.

**DAG ids.** DER-196 is taken by the involution thread's sign-character slice. Agreed with the TFQM + PFP Rust thread: this work takes DER-197..DER-249 and OWE-64..OWE-79; that thread takes DER-250..DER-329 and OWE-80..OWE-109. Builders still use placeholders (NEW-C01 ...) and assign real ids from main at merge time, inside the block. Wave C needs about 23 DER ids (53 are available); wave D needs none.

## 1. What changed since PLAN.md was written

The plan was written against main `2362584`. Waves 3 and 4, the computation wave, finite-to-continuum, three-action and the holonomy bridge have merged since. Checking every wave C candidate against main found these already covered:

| Plan item | Now covered by | Effect |
|---|---|---|
| WAVEB_REPORT 8.1: spanning-forest root paths on every edge list | DER-192 `Computation.TagColouring` (`forestRP`, `rootPaths_exist`, `oneBit_iff_even_closed`) | Dropped. Wave C cites it. |
| "Frustration index (on B06)", PFP-45#0 | DER-192 (`frustration`, `frustration_le`, `frustration_attained`, `frustration_le_all` for any signing; K3 = 1, K4 = 2 decided) | Dropped. The packing lower bound (K4 packing 1) is the only residue; listed as later work. |
| CW-05#4 phase-loss collision under scaled Hadamard | DER-173 `RelativePhaseWitness.weights_do_not_determine_mix` on the same pair (1,1), (1,-1) | Dropped as a duplicate. |
| PFP-55#0 twisted transport `D1(D0 s) = (T02 - T12 T01) s0` | DER-120 `CurvatureCochain.triple_d1_d0_eq_curvature` and `_vanishes_iff_flat` | Core identity dropped; the spine and Z[i] current fixtures are later work. |
| Mermin-Peres / GHZ (DER-116), Mermin p* (DER-164) | already merged | Not redone (agreed with the TFQM thread). |

Partial overlaps that the builder must check before writing (each named in the slice's `dedupe` field): NaturalSectionHolonomy walks (DER-132) for C02, DER-184 BinaryCoding for C13, DER-192 forest and DER-64 for C18, DER-164 lemmas for C05.

## 2. Wave C: 20 slices plus 3 stretch slices

| id | slice | priority | depends | target |
|---|---|---|---|---|
| C01 | Group-record plaquette holonomy, Q8/S3 torus seam flat iff ab = ba, S3 sign-blind and product-order countermodels | high | none | ProjectionObstruction/Curvature/GroupPlaquetteHolonomy.lean |
| C02 | Nonabelian walk transport covariance | high | DER-132 (if it fits) | WitnessedDifference/WalkTransportCovariance.lean |
| C03 | Discrete Hodge split: orthogonality, filled triangle 3·id, two-hole b1 = 2 | high | none | WitnessedDifference/DiscreteHodgeSplit.lean |
| C04 | CHSH repair floor \|S\| - 2 ≤ 8·TV | high | none | WitnessedDifference/ChshRepairFloor.lean |
| C05 | Contextual fraction in certificate form, CF ≤ (m-1)N; CF ≤ 7 N_min tables | high | DER-164, DER-150 | WitnessedDifference/ContextualFractionCertificates.lean |
| C06 | Inequality-form LP certificates: weak duality, Farkas, left-null, ray | high | none | ProjectionObstruction/DualWitness/LinearCertificates.lean |
| C07 | Flow-cut, assignment potentials, Hall violator | medium | C06 | ProjectionObstruction/DualWitness/CombinatorialCertificates.lean |
| C08 | General mod-m torsion certificate, RP² instance | high | TFQ-0549 | WitnessedDifference/TorsionPairingCertificate.lean |
| C09 | Z2 toric code on small CW surfaces (torus, RP², Klein bottle) | medium | C08 | WitnessedDifference/ToricCodeSmallSurfaces.lean |
| C10 | Coherent non-trivial Z/2 associator | high | none | WitnessedDifference/Z2Associator.lean |
| C11 | Forward-difference certificates over Omega's Q | medium | none | WitnessedDifference/ForwardDifferenceCertificates.lean |
| C12 | Prefix vs endpoint admissibility for signed histories | high | none | WitnessedDifference/PrefixEndpointAdmissibility.lean |
| C13 | Side-record minimum 2^b ≥ max fibre multiplicity; code-count minimum | high | pigeonhole_inj_le, DER-184 | fm/lean/Math/InformationTheory/SideRecordMinimum.lean (root lean_lib) |
| C14 | Separated words force a DFA state lower bound (4 and 8 fixtures) | high | none | Computation/SeparatedWordsStateBound.lean |
| C15 | Sorting-network obstructions, n = 4 minimum 5, zero-one principle | medium | none | Computation/SortingNetworkObstructions.lean |
| C16 | Minkowski repair identities over Q | medium | none | WitnessedDifference/MinkowskiRepair.lean |
| C17 | Exact adjoint probing: Gram kernel, sign-cube recovery | medium | none | WitnessedDifference/AdjointProbing.lean |
| C18 | Detector carrier collapse: forest exactness, in-star, digon, K4 basis dependence | high | DER-192/DER-64 if usable | WitnessedDifference/DetectorCarrierCollapse.lean |
| C19 | Zero obstruction without proposal fidelity | high | none | WitnessedDifference/ZeroObstructionWithoutFidelity.lean |
| C20 | Complementary slackness forced sign for L1 dual witnesses | medium | none | WitnessedDifference/ForcedSignSlackness.lean |
| C21 | Stretch: hollow-sphere dualities on ∂Δ⁴, ∂Δ⁵, two-cavity flux | stretch | HigherSimplicialCohomology | WitnessedDifference/HollowSphereDualities.lean |
| C22 | Stretch: rational forms of the B01/B10 Int minima | stretch | DER-150, DER-159, DER-164 | WitnessedDifference/RationalRepairMinima.lean |
| C23 | Stretch: decoder minimax = half the maximal fibre width | stretch | DER-153 | WitnessedDifference/DecoderMinimax.lean |

C08, C22 and C23 come from WAVEB_REPORT section 8 and have no unit slice; their sources are the merged Omega modules named in `waveC.json`.

## 3. Wave D: ledgers and operational checks (no DAG nodes)

| id | slice | files |
|---|---|---|
| D01 | Three dated ledgers (LGGR, CW, PFP) from 61 ledger unit slices; PFP rows tagged historical/performed where not rerun at 8050c66 | research/integration/legacy_2026-11-10/ledgers/{LGGR,CW,PFP}_LEDGER.md |
| D02 | One reporting-rules file | research/integration/legacy_2026-11-10/reporting_rules.md |
| D03 | One MSS evidence ledger in place of three; no attachment to DER-73 | ledgers/MSS_EVIDENCE_LEDGER.md |
| D04 | Operational checks: claim scope vs receipt, environment-wide axiom census, gate mutation controls, mutation census and probe battery | 4 scripts in scripts/ with tests |
| D05 | Seven exact Python checks with refusal controls, each attached to one existing node's `python_checks` | 7 scripts in scripts/ with tests |

Wave D ships as its own PR after wave C, or in parallel, since it touches no Lean registry. Ledger rows written by workers get a full second reading (wave 4 error rate was 8 to 15 percent).

## 4. Not planned (low value, or later)

Planar coloured operad (PFP-06#1, 07#4, 08#0, 10#1), cut census 2^(n-2) (PFP-18#3, 20#2), Ramsey and van der Waerden thresholds (PFP-48#3), five-qubit code distance (PFP-45#4), frustration packing bound residue (PFP-45#0), twisted-transport fixtures (PFP-55#0), RUP checker (PFP-48#2), equational countermodels (PFP-49#2), tensor contraction cost (PFP-47#1), U(1) anomaly below n = 5 (PFP-47#2), local complementation (PFP-46#2), F2 spectral sequence example (PFP-45#2), Gaussian-integer quantum countermodels (PFP-27#3), DPO conditions (PFP-56#3), reserve sign bit (CW-05#3), finite arrival (PFP-27#4), K_{2,3} floor (PFP-11#1), Γ2 ≤ 2Φ1 (PFP-09#2), and about 25 more medium or low slices listed in `units/`. These can form a wave E if wanted. Items that need a real-number layer stay out (WAVEB_REPORT 8.7).

## 5. Open questions for Jeremy

1. Approve wave C as listed (20 slices, stretch C21 to C23 only if time allows), and wave D.
2. Who runs it: this thread (Opus lead, Opus workers for full reads, local CI in the cloud), or a Fable 5.2 run from `fable_prompts/FABLE_waveCD_prompt.md`.
3. CI time: wave B's mutation step took 7m19s locally and the `primitive-difference` job is near 34 minutes before wave C. Twenty more mutation tests add an estimated 8 to 10 minutes, still inside the 90-minute limit.
