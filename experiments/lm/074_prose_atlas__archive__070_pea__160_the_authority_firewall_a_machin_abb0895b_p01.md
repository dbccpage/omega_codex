# prose bundle for atlas/archive/070_pea/160_the_authority_firewall_a_machine_checked_separation_of_evidence_from_authority_in_finite_systems

Part 1. Unique sources: 20.

## `atlas/archive/070_pea/160_the_authority_firewall_a_machine_checked_separation_of_evidence_from_authority_in_finite_systems/authority_firewall_claim_ledger.md`

- original: `atlas/archive/070_pea/160_the_authority_firewall_a_machine_checked_separation_of_evidence_from_authority_in_finite_systems/authority_firewall_claim_ledger.md`
- sha256: `70eee062b5f5440acdbf463e986b7b3e991dcdc9ea3e1f58a453d01e11b92f9f`
- words: 1853

```markdown
Paper 027 Claim Ledger
======================

**Paper Key:** `001_finite_obstruction_calculus/027_the_authority_firewall_a_machine_checked_separation_of_evidence_from_authority_in_finite_systems`  
**Retired Paper Identity:** `AF-001`  <!-- Retired 2026-08-18. Historical AF/PL identifiers remain as stable tracking codes. -->

Paper: `authority_firewall_monograph.md`

Date: 2026-10-23  
Public status: prepared edition 2.1.1 (2026-10-23); no new public deposit is asserted.

Source spine used for status: the frozen v002 canonical spine. **Path correction (2026-07-17):** the path previously recorded here, `omega_engine/research/omega_engine_theory/math_spines_v002`, **does not resolve**; neither does `omega_engine/research/archive/math_spines_v002/`. The cited document survives at `omega_engine/.omega_engine_official_archive/canonical_omega_math_spine.md` (4797 lines), with the v002 set frozen in `omega_engine/.omega_engine_official_archive/math_spines_v002.zip`. Per CLAUDE.md the canonical math system is now the **encyclopedia** (`omega_engine/research/encyclopedia/`); the spine citations below are therefore citations into a **superseded, archived** source and are retained only as historical provenance for statuses set at authoring time. Re-anchoring this paper's canonical citations to encyclopedia entries is **PL-024-9**.

Allowed claim tags: `[DEFINITION]`, `[VERIFIED]`, `[PROVEN, CONDITIONAL + H1...Hn]`, `[STANDARD + citation]`, `[MECHANIZED]`, `[MECHANIZED-PARTIAL]`, `[WORKED EXAMPLE]`, `[IMPLEMENTATION CONTRACT]`, `[SCOPE FENCE]`, `[CONJECTURE]`, `[INTERPRETIVE]`, `[OPEN]`, `[OBSTRUCTION]`, `[REFUSED]`, `[FRAMEWORK]`, `[POLICY RULE]`, `[DECLARED AXIOM]`.

**Canonical citation audit (2026-07-17), spot-checked against the archived spine:**

| Paper cites | Verdict |
|---|---|
| L932 — firewall invariant | **accurate**; also confirms `IsAuth` is canonically the **seven-guard** predicate (see AF-20) |
| L1560 — §II.2 Authority Σ-gate | **accurate** (`\mathsf{Authority}_S(x)`) |
| L1714-1716 — C4 irreducibility | **accurate**; supports AF-09 verbatim in substance |
| L3498-3499 — H3 | **WRONG — corrected in this pass.** Those lines are QM qubit proof obligations (PO-D14/PO-D19). Theorem V.2 and its three bullets are at **L3478-3492** (bullets L3482-3484). Both occurrences in the paper (§3.7, §5.2.1) repointed. |

Load-Bearing Claims
-------------------

| ID | Claim | Tag | Basis | Remaining action |
|---|---|---|---|---|
| AF-01 | For every residual outcome `r`, `not IsAuth (residualTerminal r)` — where `IsAuth` is **authority-summand membership**, NOT Def 2.2's seven-guard `IsAuth_S` (see AF-20). | `[PROVED]` | Lean `residual_not_auth` in [ResidualNonCreation](lean4/ResidualNonCreation.lean). | Python `test_pointwise_separation_theorem` calls `residual_not_auth`. |
| AF-02 | The dependent authority extractor `(forall r, IsAuth (residualTerminal r)) -> False` is empty when the residual layer is inhabited. | `[PROVED]` | Lean kernel `nat_residual_auth_empty` (L80-82); **H-inhab**: at least one residual outcome exists. Discharged concretely in-file by `authExtractor_empty` (L93-95) via `residualWitness`, which is unconditional. | Pytest `test_af02_witness_blocks_total_auth_extractor` calls `residual_not_auth` and `is_auth` on the residual witness `q42`. |
| AF-03 | No `FormalStructure -> AuthorityTerminal` exists under the declared no-terminalizer-evidence hypothesis **H-noEv**. | `[NEGATIVE BOUNDARY]` | The cited `AuthorityNonPromotion` is not in this deposit. The stated hypothesis is vacuous, so this row is not a proved firewall. Lean kernel `AuthorityNonPromotion` (**path corrected**), `no_formal_to_authority_when_no_terminalizer` (L77-82). **H-noEv := `TerminalizerEvidence -> False` is UNSATISFIABLE**: `TerminalizerEvidence` is the raw record `{packetId : String, terminalizerId : String, replayable : Bool}`, freely inhabited by `⟨"", "", false⟩`. The lemma is therefore vacuously true and carries **no firewall force**. The kernel's own header concedes the record is "raw and easily inhabited". The file's `VerifiedTerminalizerEvidence` lane is **also** vacuous (its `Prop`-valued fields are inhabitable by `True`). | **Downgraded in substance this pass** (tag unchanged; the vacuity is now disclosed rather than the status inflated). Do NOT cite as a "Descent Authority Lane firewall". Retain only as a type-design statement. Non-vacuous restatement = **PL-024-6**. |
| AF-04 | Obstruction Evidence Lane terminals are separated at the checked **exact-repair boundary only** (`exactRepair` vs each of `stabilizedSurvivor`, `openObstruction`, `refusal`); the remaining pairs are **not** proven. | `[NEGATIVE BOUNDARY]` | `TerminalDisjointness` is not in this deposit, so the exact-repair separation is not a proved row here. Lean kernel `TerminalDisjointness` (**path corrected**), `terminal_disjoint_*` (L14-16). Companion `classify_unique` (L18-20) is the **trivial** single-valuedness of a function (`rfl` + `symm`), not substantive classification uniqueness. | Re-verified axiom-free at HEAD 2026-07-17. Do not describe `classify_unique` as classification uniqueness. `refusal`/NoRule is a **routing** terminal, not a fourth cohomology class — the cohomological part is three-way. |
| AF-05 | The compression theorem imports a five-primitive tower spine. | `[NEGATIVE BOUNDARY]` | Imported canonical spine dependency; not re-proven in Paper 024. | Cite the versioned canonical spine and keep the dependency explicit. |
| AF-06 | `Nat(Omega_LambdaOmega, Auth) = empty` follows from the Lean pointwise theorem plus H3 and the dependent-family-to-natural-transformation bridge. | `[NEGATIVE BOUNDARY]` | Math spine `firewall_separation_attack.md` reports pointwise witness proven and categorical form conditional on H3/bridge. | PL-024-1. |
| AF-07 | Four separately declared encodings (with no verified common adapter) factor through one Section II.2 Authority Sigma-gate. | `[OPEN]` | Current paper states per-type separation; federation is not mechanized. The two string/string/bool records and two singletons are separately declared types without a common adapter. | PL-024-2. |
| AF-08 | MAJOR-3 lossy chi coherence is bounded and orthogonal to the authority firewall. | `[OPEN]` | Math spine identifies missing comparison-cell well-definedness, pentagon, unit triangles, and naturality. | PL-024-3. |
| AF-09 | C4 replay/verifier soundness is the irreducible external trust root. | `[OPEN]` | Spine status says C4 cannot be derived from finite replay determinism plus totality; it can only be audited and shrunk. **Citation verified 2026-07-17** against archived spine L1714-1716, which states exactly this and adds the engineering directive to shrink C4 to a small audited replay-checker kernel. | PL-024-5. |

Authority-Scope and Mechanization-Scope Claims (added 2026-07-17, Finite Obstruction Calculus/Layered Authority Framework pass)
---------------------------------------------------------------------------------

| ID | Claim | Tag | Basis | Remaining action |
|---|---|---|---|---|
| AF-20 | Definition 2.2's seven operational guards ($\mathsf{IsAuth}_S$) and the structural authority predicate `IsAuth` are mechanized; `is_auth_s_factors_through_is_auth` shows that operational authority factors through coproduct summand authority. | `[PROVED]` | Lean `is_auth_s_factors_through_is_auth` in [ResidualNonCreation](lean4/ResidualNonCreation.lean). | Python `test_seven_guards_predicate` calls `IsAuthGuards.all_guards_met`. |
| AF-21 | Authority scoping: **ContractAuthority** and **VerifierScopedAuthority** are in scope; **SemanticAuthority is NOT AVAILABLE** — no semantic adapter is declared in this paper. | `[SCOPE FENCE]` | Layered Authority Framework doctrine: SemanticAuthority requires a declared semantic adapter. §2.5 of the paper. The self-authorization failure mode of §1.1 is precisely the unlicensed slide from VerifierScoped to Semantic. | Keep §2.5 attached to any reuse of the firewall. Never read a green verifier as a true claim. |
| AF-22 | Authority-bearing use requires `SpecificationIdentity`, `DetectorAdequacy`, `ExhaustionWitness`, `EvidenceCeiling`, `ReplayWitness`, `Terminalizer`, `IsAuth`. This paper supplies a coproduct model, Boolean guard predicates and a conditional cochain bridge. Boolean flags do not construct an actual replay or search-exhaustion witness. It supplies **no operational certificate** for specification identity, detector adequacy, exhaustion, evidence ceiling or replay soundness. | `[OPEN]` | Paper §4 demonstrates two stages. Pre-adversarial review: the guards **passed** on asserted inputs (`search_exhaustive = True` hardcoded) while the answer was wrong — a fully replayable but **inadequate** detector. Post-adversarial review: after correcting inputs to reflect unverified search exhaustion, the authority route refused promotion. Replay caught nothing; out-of-band review did. | **PL-024-8**. Detector adequacy is prior to, and not implied by, replayability. |
| AF-23 | Lean path resolution: historical paths cited in earlier drafts are replaced by the self-contained bundled proof file at [ResidualNonCreation](lean4/ResidualNonCreation.lean). | `[IMPLEMENTATION CONTRACT]` | Bundled self-contained within deposit at [ResidualNonCreation](lean4/ResidualNonCreation.lean) under `OmegaCore.ResidualClosureLayer`. Verified axiom-free. | Self-contained in deposit; verifiable via [ResidualNonCreation](lean4/ResidualNonCreation.lean). |
| AF-24 | The two "attached" audit companions are **not attached**. | `[OPEN]` | `final_synthesis.md` exists at `omega_engine/research/omega_sweeper/04_model_runs/run_024_authority_firewall/final_synthesis.md` (link repointed). `001_review_verdict.md` is **absent from disk and from the restore source `449500d31`**; deleted by unrelated commit `fabfd650c` (2026-06-15 `.planning` cleanup); recoverable from `a6cf93ff0`. | Restoring `001_review_verdict.md` is outside this pass's write boundary — **human action required**. |

Empirical and Interpretive Claims
---------------------------------

| ID | Claim | Tag | Basis | Remaining action |
|---|---|---|---|---|
| AF-10 | Kaggle Clause 4 is refuted: the supposed independent evaluator delegates to the same enumerator. | `[OPEN]` | Internal audit claim in the paper; artifact not yet attached. | PL-024-4. |
| AF-11 | Kaggle Clause 1 is refuted: Pareto-complete enumeration finds 233 in-bound missing truth tables, 213 shift-realizable. | `[OPEN]` | Internal audit claim in the paper; artifact not yet attached. | PL-024-4. |
| AF-12 | Query determinacy is not correctness. | `[INTERPRETIVE]` | Operational interpretation of determinate-but-wrong failure mode. | Keep examples attached if promoted. |
| AF-13 | The firewall blocks self-authorization in practice. | `[INTERPRETIVE]` | Derived from zero authority promotion in audited Kaggle conditions; artifact-dependent. | Keep scoped to demonstrated cases. |
| AF-14 | Autonomous AI verification pipelines need structural separation, not only policy. | `[INTERPRETIVE]` | Implication drawn from the theorem and failure mode. | Avoid broad safety claims. |

Standard Background and Citations
---------------------------------

| ID | Claim | Tag | Citation status |
|---|---|---|---|
| AF-15 | Proof-carrying code is a nearest neighbor for machine-checkable evidence. | `[STANDARD + citation]` | Necula 1997. |
| AF-16 | Certified compilation is a nearest neighbor for semantic preservation proofs. | `[STANDARD + citation]` | CompCert, CakeML. |
| AF-17 | Byzantine fault tolerance is a nearest neighbor for distributed trust under faulty participants. | `[STANDARD + citation]` | Lamport 1982; Castro and Liskov 1999. |
| AF-18 | Self-verification limits are a nearest neighbor for verifier bootstrapping. | `[STANDARD + citation]` | Godel/Lob; tiling agents / Vingean reflection references. |
| AF-19 | AI alignment verification proposals are a nearest neighbor for delegated/amplified checking. | `[STANDARD + citation]` | Christiano et al. 2018; Irving et al. 2018. |

Definition Audit
----------------

These are definitions, not theorem claims:

| Item | Location | Note |
|---|---|---|
| Five primitives: Difference, Repair, Quotient, Closure, Authority | Paper 027, Definition 2.1 | Definitions imported from the tower vocabulary. Repair quotient $Q^1 = C^1 / \operatorname{im} d^0$ distinguished from first cohomology $H^1 = \ker d^1 / \operatorname{im} d^0$. |
| Authority Sigma-record and seven guards | Paper 024, Definition 2.2 | A well-formed record definition; realization soundness remains C4-scoped. |
| `IsAuth` | Paper 024, Section 3.1 | Predicate defining membership in the authority summand. |
| `residualTerminal` | Paper 024, Section 3.1 | Function mapping residual outcomes into the residual summand. |
| `authority_only_via_evidence` | Paper 024, Section 3.4 | Lean-proven record unpacking; useful but not independently load-bearing. |

Proof Ledger Cross-References
-----------------------------

| Proof ID | Needed for |
|---|---|
| PL-024-1 | **Typed component bridge relating diagnostic cochain complex to authority route.** Mechanized in [ResidualNonCreation](lean4/ResidualNonCreation.lean) (`bridge_mutual_exclusion`, `bridge_diagnostic_carries_no_authority`, `obstruction_cannot_pass_truthful_guards`, `cochain_bridge_obstruction_disjoint`, `cochain_bridge_obstruction_not_auth_s`). |
| PL-024-2 | Four-authority-type federation through a single Section II.2 Authority Sigma-gate. |
| PL-024-3 | MAJOR-3 lossy chi coherence and naturality. |
| PL-024-4 | Public reproducibility artifacts for Kaggle CC1 claims. |
| PL-024-5 | C4 replay-checker kernel audit contract. |
| PL-024-6 | **Non-vacuous Descent Authority Lane lane.** Replace `TerminalizerEvidence` (freely inhabited `String × String × Bool`) with a terminalizer-evidence type whose inhabitation is itself gated by verified replay/descent, so that `no_formal_to_authority_when_no_terminalizer` stops being vacuously true. Applies equally to `VerifiedTerminalizerEvidence`, whose `Prop`-valued fields are inhabitable by `True`. (AF-03) |
| PL-024-7 | **Mechanize `IsAuth_S`'s seven guards and guard factorization theorem.** [RESOLVED / MECHANIZED in [ResidualNonCreation](lean4/ResidualNonCreation.lean)]. |
| PL-024-8 | **`SpecificationIdentity`, `DetectorAdequacy`, `EvidenceCeiling`** for authority-bearing use. Detector adequacy must name protected distinctions, adversarial cases, and blind spots; §4 shows replayability alone does not supply it. (AF-22) |
| PL-024-9 | **Re-anchor canonical citations** from the superseded archived spine (`.omega_engine_official_archive/canonical_omega_math_spine.md`) to encyclopedia entries, per CLAUDE.md's canonical-source ruling. |

## Named regression entry points

These checks exercise the bundled finite models; they do not close the ledger's OPEN or external obligations.

- `code/tests/test_authority_firewall.py::test_pointwise_separation_theorem`
- `code/tests/test_authority_firewall.py::test_seven_guards_predicate`
- `code/tests/test_authority_firewall.py::test_auth_evidence_validation_and_unreplayable_rejection`

```

## `atlas/archive/070_pea/160_the_authority_firewall_a_machine_checked_separation_of_evidence_from_authority_in_finite_systems/authority_firewall_math_spine.json`

- original: `atlas/archive/070_pea/160_the_authority_firewall_a_machine_checked_separation_of_evidence_from_authority_in_finite_systems/authority_firewall_math_spine.json`
- sha256: `efc7cf2352e1b17051fee16c69cfeec76bcfd1fbca5de94ea1768922dbc19b79`
- words: 1

```json
{"manuscript":"authority_firewall_monograph.md","occurrences":[{"ast_path":"/blocks/1/c/20","equation_key":"E0001","math_type":"InlineMath"},{"ast_path":"/blocks/1/c/79","equation_key":"E0002","math_type":"InlineMath"},{"ast_path":"/blocks/2/c/236","equation_key":"E0003","math_type":"InlineMath"},{"ast_path":"/blocks/14/c/105","equation_key":"E0004","math_type":"InlineMath"},{"ast_path":"/blocks/14/c/124","equation_key":"E0005","math_type":"InlineMath"},{"ast_path":"/blocks/17/c/0/0/c/30","equation_key":"E0006","math_type":"InlineMath"},{"ast_path":"/blocks/17/c/2/0/c/8","equation_key":"E0007","math_type":"InlineMath"},{"ast_path":"/blocks/17/c/2/0/c/23","equation_key":"E0008","math_type":"InlineMath"},{"ast_path":"/blocks/17/c/3/0/c/10","equation_key":"E0009","math_type":"InlineMath"},{"ast_path":"/blocks/25/c/4","equation_key":"E0010","math_type":"InlineMath"},{"ast_path":"/blocks/25/c/20","equation_key":"E0011","math_type":"InlineMath"},{"ast_path":"/blocks/26/c/1/0/0/c/2","equation_key":"E0012","math_type":"InlineMath"},{"ast_path":"/blocks/26/c/1/0/0/c/47","equation_key":"E0013","math_type":"InlineMath"},{"ast_path":"/blocks/26/c/1/1/0/c/2","equation_key":"E0014","math_type":"InlineMath"},{"ast_path":"/blocks/26/c/1/1/0/c/17","equation_key":"E0015","math_type":"InlineMath"},{"ast_path":"/blocks/26/c/1/2/0/c/2","equation_key":"E0016","math_type":"InlineMath"},{"ast_path":"/blocks/26/c/1/2/0/c/15","equation_key":"E0017","math_type":"InlineMath"},{"ast_path":"/blocks/26/c/1/2/0/c/57","equation_key":"E0018","math_type":"InlineMath"},{"ast_path":"/blocks/26/c/1/2/0/c/72","equation_key":"E0019","math_type":"InlineMath"},{"ast_path":"/blocks/26/c/1/3/0/c/2","equation_key":"E0018","math_type":"InlineMath"},{"ast_path":"/blocks/26/c/1/3/0/c/15","equation_key":"E0020","math_type":"InlineMath"},{"ast_path":"/blocks/26/c/1/3/0/c/19","equation_key":"E0021","math_type":"InlineMath"},{"ast_path":"/blocks/26/c/1/3/0/c/63","equation_key":"E0019","math_type":"InlineMath"},{"ast_path":"/blocks/26/c/1/4/0/c/2","equation_key":"E0022","math_type":"InlineMath"},{"ast_path":"/blocks/27/c/68","equation_key":"E0006","math_type":"InlineMath"},{"ast_path":"/blocks/30/c/0/0/c/3","equation_key":"E0023","math_type":"InlineMath"},{"ast_path":"/blocks/30/c/0/0/c/18","equation_key":"E0012","math_type":"InlineMath"},{"ast_path":"/blocks/30/c/0/0/c/28","equation_key":"E0024","math_type":"InlineMath"},{"ast_path":"/blocks/30/c/0/0/c/37","equation_key":"E0006","math_type":"InlineMath"},{"ast_path":"/blocks/30/c/1/0/c/3","equation_key":"E0025","math_type":"InlineMath"},{"ast_path":"/blocks/30/c/2/0/c/3","equation_key":"E0026","math_type":"InlineMath"},{"ast_path":"/blocks/31/c/25","equation_key":"E0017","math_type":"InlineMath"},{"ast_path":"/blocks/34/c/0/0/c/3","equation_key":"E0027","math_type":"InlineMath"},{"ast_path":"/blocks/34/c/1/0/c/3","equation_key":"E0028","math_type":"InlineMath"},{"ast_path":"/blocks/35/c/7","equation_key":"E0007","math_type":"InlineMath"},{"ast_path":"/blocks/35/c/46","equation_key":"E0008","math_type":"InlineMath"},{"ast_path":"/blocks/35/c/70","equation_key":"E0029","math_type":"InlineMath"},{"ast_path":"/blocks/40/c/8","equation_key":"E0030","math_type":"InlineMath"},{"ast_path":"/blocks/40/c/14","equation_key":"E0031","math_type":"InlineMath"},{"ast_path":"/blocks/41/c/0","equation_key":"E0032","math_type":"DisplayMath"},{"ast_path":"/blocks/42/c/2","equation_key":"E0033","math_type":"InlineMath"},{"ast_path":"/blocks/42/c/43","equation_key":"E0034","math_type":"InlineMath"},{"ast_path":"/blocks/42/c/53","equation_key":"E0035","math_type":"InlineMath"},{"ast_path":"/blocks/42/c/97","equation_key":"E0036","math_type":"InlineMath"},{"ast_path":"/blocks/43/c/0/c/0/c/6","equation_key":"E0033","math_type":"InlineMath"},{"ast_path":"/blocks/43/c/0/c/45","equation_key":"E0033","math_type":"InlineMath"},{"ast_path":"/blocks/43/c/0/c/77","equation_key":"E0033","math_type":"InlineMath"},{"ast_path":"/blocks/43/c/0/c/122","equation_key":"E0037","math_type":"InlineMath"},{"ast_path":"/blocks/43/c/0/c/126","equation_key":"E0038","math_type":"InlineMath"},{"ast_path":"/blocks/46/c/12","equation_key":"E0017","math_type":"InlineMath"},{"ast_path":"/blocks/46/c/15","equation_key":"E0009","math_type":"InlineMath"},{"ast_path":"/blocks/47/c/2/10","equation_key":"E0039","math_type":"InlineMath"},{"ast_path":"/blocks/48/c/38","equation_key":"E0039","math_type":"InlineMath"},{"ast_path":"/blocks/49/c/4/0/3/0/1/2/4/0/c/8","equation_key":"E0029","math_type":"InlineMath"},{"ast_path":"/blocks/54/c/12","equation_key":"E0040","math_type":"InlineMath"},{"ast_path":"/blocks/54/c/17","equation_key":"E0029","math_type":"InlineMath"},{"ast_path":"/blocks/54/c/37","equation_key":"E0008","math_type":"InlineMath"},{"ast_path":"/blocks/55/c/0/0/c/0","equation_key":"E0041","math_type":"InlineMath"},{"ast_path":"/blocks/55/c/1/0/c/0","equation_key":"E0042","math_type":"InlineMath"},{"ast_path":"/blocks/56/c/10","equation_key":"E0043","math_type":"InlineMath"},{"ast_path":"/blocks/57/c/0","equation_key":"E0044","math_type":"DisplayMath"},{"ast_path":"/blocks/58/c/34","equation_key":"E0045","math_type":"InlineMath"},{"ast_path":"/blocks/58/c/42","equation_key":"E0046","math_type":"InlineMath"},{"ast_path":"/blocks/59/c/109","equation_key":"E0047","math_type":"InlineMath"},{"ast_path":"/blocks/62/c/8","equation_key":"E0048","math_type":"InlineMath"},{"ast_path":"/blocks/62/c/18","equation_key":"E0049","math_type":"InlineMath"},{"ast_path":"/blocks/62/c/24","equation_key":"E0050","math_type":"InlineMath"},{"ast_path":"/blocks/62/c/29","equation_key":"E0051","math_type":"InlineMath"},{"ast_path":"/blocks/62/c/39","equation_key":"E0052","math_type":"InlineMath"},{"ast_path":"/blocks/62/c/48","equation_key":"E0053","math_type":"InlineMath"},{"ast_path":"/blocks/62/c/69","equation_key":"E0054","math_type":"InlineMath"},{"ast_path":"/blocks/63/c/22","equation_key":"E0055","math_type":"InlineMath"},{"ast_path":"/blocks/63/c/46","equation_key":"E0056","math_type":"InlineMath"},{"ast_path":"/blocks/64/c/0","equation_key":"E0057","math_type":"DisplayMath"},{"ast_path":"/blocks/65/c/26","equation_key":"E0055","math_type":"InlineMath"},{"ast_path":"/blocks/71/c/4/0/3/0/1/1/4/0/c/0","equation_key":"E0029","math_type":"InlineMath"},{"ast_path":"/blocks/71/c/4/0/3/1/1/1/4/0/c/0","equation_key":"E0008","math_type":"InlineMath"},{"ast_path":"/blocks/71/c/4/0/3/2/1/1/4/0/c/0","equation_key":"E0045","math_type":"InlineMath"},{"ast_path":"/blocks/71/c/4/0/3/3/1/1/4/0/c/0","equation_key":"E0058","math_type":"InlineMath"},{"ast_path":"/blocks/71/c/4/0/3/3/1/2/4/0/c/6","equation_key":"E0059","math_type":"InlineMath"},{"ast_path":"/blocks/71/c/4/0/3/4/1/1/4/0/c/0","equation_key":"E0051","math_type":"InlineMath"},{"ast_path":"/blocks/71/c/4/0/3/7/1/2/4/0/c/8","equation_key":"E0036","math_type":"InlineMath"},{"ast_path":"/blocks/84/c/169","equation_key":"E0029","math_type":"InlineMath"},{"ast_path":"/blocks/87/c/30","equation_key":"E0056","math_type":"InlineMath"},{"ast_path":"/blocks/88/c/6","equation_key":"E0003","math_type":"InlineMath"},{"ast_path":"/blocks/88/c/53","equation_key":"E0060","math_type":"InlineMath"},{"ast_path":"/blocks/88/c/61","equation_key":"E0061","math_type":"InlineMath"},{"ast_path":"/blocks/88/c/100","equation_key":"E0062","math_type":"InlineMath"},{"ast_path":"/blocks/88/c/128","equation_key":"E0063","math_type":"InlineMath"},{"ast_path":"/blocks/88/c/140","equation_key":"E0064","math_type":"InlineMath"},{"ast_path":"/blocks/92/c/1/0/0/c/0/c/9","equation_key":"E0033","math_type":"InlineMath"},{"ast_path":"/blocks/92/c/1/1/0/c/37","equation_key":"E0033","math_type":"InlineMath"},{"ast_path":"/blocks/92/c/1/1/0/c/47","equation_key":"E0065","math_type":"InlineMath"},{"ast_path":"/blocks/92/c/1/2/0/c/14","equation_key":"E0066","math_type":"InlineMath"},{"ast_path":"/blocks/92/c/1/2/0/c/24","equation_key":"E0067","math_type":"InlineMath"},{"ast_path":"/blocks/92/c/1/2/0/c/44","equation_key":"E0068","math_type":"InlineMath"},{"ast_path":"/blocks/92/c/1/2/0/c/57","equation_key":"E0069","math_type":"InlineMath"},{"ast_path":"/blocks/92/c/1/2/0/c/76","equation_key":"E0038","math_type":"InlineMath"},{"ast_path":"/blocks/92/c/1/2/0/c/81","equation_key":"E0070","math_type":"InlineMath"},{"ast_path":"/blocks/92/c/1/3/1/c/0/0/c/10","equation_key":"E0071","math_type":"InlineMath"},{"ast_path":"/blocks/92/c/1/3/1/c/0/0/c/14","equation_key":"E0072","math_type":"InlineMath"},{"ast_path":"/blocks/92/c/1/3/1/c/0/0/c/26","equation_key":"E0073","math_type":"InlineMath"},{"ast_path":"/blocks/92/c/1/3/1/c/0/0/c/30","equation_key":"E0074","math_type":"InlineMath"},{"ast_path":"/blocks/92/c/1/3/1/c/1/0/c/16","equation_key":"E0065","math_type":"InlineMath"},{"ast_path":"/blocks/92/c/1/3/1/c/1/0/c/20","equation_key":"E0033","math_type":"InlineMath"},{"ast_path":"/blocks/92/c/1/3/1/c/3/0/c/30","equation_key":"E0033","math_type":"InlineMath"},{"ast_path":"/blocks/96/c/102","equation_key":"E0075","math_type":"InlineMath"},{"ast_path":"/blocks/96/c/107","equation_key":"E0076","math_type":"InlineMath"},{"ast_path":"/blocks/119/c/4/0/3/0/1/0/4/0/c/4","equation_key":"E0044","math_type":"InlineMath"},{"ast_path":"/blocks/119/c/4/0/3/1/1/0/4/0/c/4","equation_key":"E0077","math_type":"InlineMath"},{"ast_path":"/blocks/123/c/0/c/6","equation_key":"E0003","math_type":"InlineMath"},{"ast_path":"/blocks/124/c/68","equation_key":"E0060","math_type":"InlineMath"},{"ast_path":"/blocks/124/c/76","equation_key":"E0061","math_type":"InlineMath"},{"ast_path":"/blocks/124/c/127/c/1/2","equation_key":"E0078","math_type":"InlineMath"},{"ast_path":"/blocks/124/c/158","equation_key":"E0079","math_type":"InlineMath"},{"ast_path":"/blocks/124/c/204","equation_key":"E0079","math_type":"InlineMath"},{"ast_path":"/blocks/124/c/231","equation_key":"E0079","math_type":"InlineMath"},{"ast_path":"/blocks/124/c/272","equation_key":"E0060","math_type":"InlineMath"},{"ast_path":"/blocks/124/c/277","equation_key":"E0061","math_type":"InlineMath"},{"ast_path":"/blocks/128/c/118","equation_key":"E0080","math_type":"InlineMath"},{"ast_path":"/blocks/129/c/0/c/8","equation_key":"E0081","math_type":"InlineMath"},{"ast_path":"/blocks/130/c/12","equation_key":"E0082","math_type":"InlineMath"},{"ast_path":"/blocks/131/c/0/0/c/8","equation_key":"E0083","math_type":"InlineMath"},{"ast_path":"/blocks/131/c/1/0/c/8","equation_key":"E0081","math_type":"InlineMath"},{"ast_path":"/blocks/132/c/20/c/1/6","equation_key":"E0084","math_type":"InlineMath"},{"ast_path":"/blocks/132/c/66","equation_key":"E0082","math_type":"InlineMath"},{"ast_path":"/blocks/132/c/88","equation_key":"E0039","math_type":"InlineMath"},{"ast_path":"/blocks/135/c/16","equation_key":"E0022","math_type":"InlineMath"},{"ast_path":"/blocks/135/c/92","equation_key":"E0085","math_type":"InlineMath"},{"ast_path":"/blocks/153/c/1/0/0/c/17","equation_key":"E0046","math_type":"InlineMath"},{"ast_path":"/blocks/160/c/4/0/3/0/1/0/4/0/c/0","equation_key":"E0012","math_type":"InlineMath"},{"ast_path":"/blocks/160/c/4/0/3/1/1/0/4/0/c/0","equation_key":"E0014","math_type":"InlineMath"},{"ast_path":"/blocks/160/c/4/0/3/2/1/0/4/0/c/0","equation_key":"E0086","math_type":"InlineMath"},{"ast_path":"/blocks/160/c/4/0/3/3/1/0/4/0/c/0","equation_key":"E0087","math_type":"InlineMath"},{"ast_path":"/blocks/160/c/4/0/3/4/1/0/4/0/c/0","equation_key":"E0018","math_type":"InlineMath"},{"ast_path":"/blocks/160/c/4/0/3/5/1/0/4/0/c/0","equation_key":"E0022","math_type":"InlineMath"},{"ast_path":"/blocks/160/c/4/0/3/6/1/0/4/0/c/0","equation_key":"E0045","math_type":"InlineMath"},{"ast_path":"/blocks/160/c/4/0/3/6/1/1/4/0/c/6","equation_key":"E0088","math_type":"InlineMath"},{"ast_path":"/blocks/160/c/4/0/3/7/1/0/4/0/c/0","equation_key":"E0058","math_type":"InlineMath"},{"ast_path":"/blocks/160/c/4/0/3/7/1/1/4/0/c/4","equation_key":"E0089","math_type":"InlineMath"},{"ast_path":"/blocks/160/c/4/0/3/8/1/0/4/0/c/0","equation_key":"E0051","math_type":"InlineMath"},{"ast_path":"/blocks/160/c/4/0/3/8/1/1/4/0/c/0","equation_key":"E0052","math_type":"InlineMath"},{"ast_path":"/blocks/160/c/4/0/3/9/1/0/4/0/c/0","equation_key":"E0090","math_type":"InlineMath"},{"ast_path":"/blocks/160/c/4/0/3/9/1/1/4/0/c/8","equation_key":"E0091","math_type":"InlineMath"},{"ast_path":"/blocks/160/c/4/0/3/10/1/0/4/0/c/0","equation_key":"E0007","math_type":"InlineMath"},{"ast_path":"/blocks/160/c/4/0/3/11/1/0/4/0/c/0","equation_key":"E0039","math_type":"InlineMath"},{"ast_path":"/blocks/160/c/4/0/3/11/1/1/4/0/c/6","equation_key":"E0080","math_type":"InlineMath"},{"ast_path":"/blocks/160/c/4/0/3/12/1/0/4/0/c/0","equation_key":"E0009","math_type":"InlineMath"},{"ast_path":"/blocks/163/c/4/0/3/3/1/0/4/0/c/4","equation_key":"E0044","math_type":"InlineMath"},{"ast_path":"/blocks/163/c/4/0/3/17/1/0/4/0/c/2","equation_key":"E0092","math_type":"InlineMath"},{"ast_path":"/blocks/176/c/90","equation_key":"E0093","math_type":"InlineMath"},{"ast_path":"/blocks/176/c/93","equation_key":"E0094","math_type":"InlineMath"},{"ast_path":"/blocks/176/c/96","equation_key":"E0095","math_type":"InlineMath"},{"ast_path":"/blocks/176/c/125","equation_key":"E0096","math_type":"InlineMath"},{"ast_path":"/blocks/176/c/130","equation_key":"E0097","math_type":"InlineMath"},{"ast_path":"/blocks/176/c/135","equation_key":"E0098","math_type":"InlineMath"},{"ast_path":"/blocks/176/c/138","equation_key":"E0099","math_type":"InlineMath"},{"ast_path":"/blocks/176/c/168","equation_key":"E0012","math_type":"InlineMath"},{"ast_path":"/blocks/176/c/172","equation_key":"E0100","math_type":"InlineMath"},{"ast_path":"/blocks/176/c/180","equation_key":"E0101","math_type":"InlineMath"},{"ast_path":"/blocks/176/c/198","equation_key":"E0102","math_type":"InlineMath"},{"ast_path":"/blocks/176/c/221","equation_key":"E0040","math_type":"InlineMath"},{"ast_path":"/blocks/176/c/277","equation_key":"E0033","math_type":"InlineMath"},{"ast_path":"/blocks/176/c/300","equation_key":"E0060","math_type":"InlineMath"},{"ast_path":"/blocks/176/c/307","equation_key":"E0061","math_type":"InlineMath"},{"ast_path":"/blocks/176/c/392","equation_key":"E0009","math_type":"InlineMath"},{"ast_path":"/blocks/176/c/420","equation_key":"E0103","math_type":"InlineMath"},{"ast_path":"/blocks/176/c/589","equation_key":"E0033","math_type":"InlineMath"},{"ast_path":"/blocks/176/c/629","equation_key":"E0033","math_type":"InlineMath"},{"ast_path":"/blocks/176/c/683","equation_key":"E0028","math_type":"InlineMath"},{"ast_path":"/blocks/176/c/712","equation_key":"E0081","math_type":"InlineMath"},{"ast_path":"/blocks/182/c/2/0/c/14","equation_key":"E0003","math_type":"InlineMath"},{"ast_path":"/blocks/182/c/5/0/c/6","equation_key":"E0033","math_type":"InlineMath"},{"ast_path":"/blocks/186/c/180","equation_key":"E0006","math_type":"InlineMath"},{"ast_path":"/blocks/186/c/188","equation_key":"E0104","math_type":"InlineMath"},{"ast_path":"/blocks/186/c/197","equation_key":"E0046","math_type":"InlineMath"}],"paper_id":"87b0df9c-742a-4f79-a88b-41125039a741","schema":"omega.math-spine.v1","truth_status":"not_assessed_by_conversion"}

```

## `atlas/archive/070_pea/160_the_authority_firewall_a_machine_checked_separation_of_evidence_from_authority_in_finite_systems/authority_firewall_math_spine.md`

- original: `atlas/archive/070_pea/160_the_authority_firewall_a_machine_checked_separation_of_evidence_from_authority_in_finite_systems/authority_firewall_math_spine.md`
- sha256: `4793bca876a41b42fe26aa5e563da48d7cc157ea5e0acdf329bd13249f705350`
- words: 893

```markdown
# Canonical math spine

The Authority Firewall: A Machine-Checked Separation of Evidence from Authority in Finite Systems

Each entry is an expression, not a standalone truth assertion. Domains, assumptions, and quantified statements belong to its linked manuscript context and claim ledger. The build requires every occurrence to agree with this spine before conversion. Equation IDs persist when an entry is edited; content hashes and edition bindings change.

Formalization status: not inferred from LaTeX. Existing Lean results cover only the statements identified in the manuscript and claim ledger. No generated proof is asserted.

## E0001 {#ca7c107c-e3d0-587c-933f-60efb5cc8ded}

$$
\mathbb{T}=\mathbb{T}_{\mathsf{auth}}\oplus(\mathbb{T}_{\mathrm{res}}+\mathbb{F}_{\mathrm{res}})
$$

## E0002 {#6f4fd89d-94bb-5be7-a61f-76405704c7c4}

$$
\operatorname{im}(\operatorname{inl}) \cap \operatorname{im}(\operatorname{inr}) = \varnothing
$$

## E0003 {#3b4b1a9f-0c2e-566e-950a-b3109412879f}

$$
\operatorname{Nat}(\Omega_{\Lambda\Omega}, \mathsf{Auth}) = \varnothing
$$

## E0004 {#20f5cd8c-8927-57b0-86be-15827baa170c}

$$
\operatorname{inr}(r)
$$

## E0005 {#313bd817-a41e-5da9-bebc-97070a75d301}

$$
\operatorname{inl}(a)
$$

## E0006 {#bfa12a0f-3828-5a8c-9295-ee8bf7e348eb}

$$
Q^1
$$

## E0007 {#b6d854f8-2fca-5c88-9b3e-24c7d5d66789}

$$
\Omega_{\Lambda\Omega}
$$

## E0008 {#81957d99-c7df-56b2-924d-b1bf887bfdee}

$$
\mathbb{T}_{\mathrm{res}} + \mathbb{F}_{\mathrm{res}}
$$

## E0009 {#fe7f3e10-fb93-5f97-bfff-4f65c1774eab}

$$
[q] \in Q^1 \not\Rightarrow \mathsf{Auth}
$$

## E0010 {#5c13b503-e9e7-5793-8087-bb9f56bce3c6}

$$
(X, \partial)
$$

## E0011 {#678d57fb-1484-50cd-94e5-4887dc7def1a}

$$
\partial
$$

## E0012 {#0b3fae60-23f3-53db-bfc6-03041bbee92a}

$$
C^1
$$

## E0013 {#313da1e0-f0b9-5b44-a51d-9b6c90ad3d20}

$$
\delta_b := \text{direct}_b - \text{pasted}_b
$$

## E0014 {#e2cc2c10-6007-52b9-bc5a-dda57acc4f4b}

$$
d^0
$$

## E0015 {#89a034ef-4390-55e4-86af-67f21351e6aa}

$$
\text{im}(d^0)
$$

## E0016 {#62aa936e-b071-580e-9879-af6b98a5b7c7}

$$
Q^1 := C^1 / \text{im}(d^0)
$$

## E0017 {#825d6924-af25-5af5-aa42-32a194c68a1a}

$$
[q] \in Q^1
$$

## E0018 {#7e86208b-5d13-5203-be7a-647528b73829}

$$
d^1
$$

## E0019 {#92cf4c9c-fb5f-5fd0-bcf4-6f2231770bb5}

$$
H^1 = \ker d^1 / \text{im}\,d^0
$$

## E0020 {#f3b6796f-3ca0-53b0-9a0f-5eca2a9d41e2}

$$
c
$$

## E0021 {#070471c0-1c67-568b-b20d-ddba303981be}

$$
d^1 c = 0
$$

## E0022 {#e4097e2f-b599-5cef-a163-d49b442f1dd1}

$$
\Pi^\sharp
$$

## E0023 {#94210f5a-f348-5973-9501-fde75d29c973}

$$
\Omega_\partial
$$

## E0024 {#e6dc7075-d31b-5474-8d51-05b5610f272f}

$$
\text{im}\,d^0
$$

## E0025 {#568a1f60-0628-553f-b1eb-0e1f262ed58b}

$$
\Omega_\chi
$$

## E0026 {#b774bbcc-28e6-585e-8b74-e2dfd84a0ea0}

$$
\Omega_O
$$

## E0027 {#6818b91d-2b12-506c-a907-35835518d20e}

$$
\Omega_A
$$

## E0028 {#6de053f9-2719-51e8-95cd-63d1d9ec3ad7}

$$
\Omega_\kappa
$$

## E0029 {#8f81fac6-472b-5d96-8b2b-dc366c841fa7}

$$
\mathbb{T}_{\mathsf{auth}}
$$

## E0030 {#a8b4bd43-9c23-5174-9fa8-8a11591bdc9d}

$$
S
$$

## E0031 {#5f99b3b8-6a0d-52b4-ac12-5b3df616f038}

$$
x
$$

## E0032 {#0828d550-cfc8-5299-8460-c0606e2c7b71}

$$
\mathsf{Authority}_S(x) := \Sigma(t : \mathbb{T}_{\mathsf{auth}})(\Pi^\sharp_S(x) = \mathsf{inl}(t) \wedge \mathsf{IsAuth}_S(t))
$$

## E0033 {#ea2d75cd-1e31-516d-b581-bfe98449a248}

$$
\mathsf{IsAuth}_S
$$

## E0034 {#b1864650-e2ff-5012-ac45-34e0a79bbab1}

$$
\kappa = 0
$$

## E0035 {#1667e5bf-56fd-5342-8b19-fa489adb35d4}

$$
\delta = 0
$$

## E0036 {#f4b8b00f-47e0-56e8-8c76-69d3ab87024e}

$$
\mathsf{IsAuth}
$$

## E0037 {#08b51fb8-2a46-56cf-ac08-d8cc2b0cdd81}

$$
[c] \neq 0
$$

## E0038 {#bfdcd123-4797-5f86-b435-7d756c1eb44a}

$$
Q^1 = C^1 / \operatorname{im} d^0
$$

## E0039 {#2e51cfd5-5922-546d-80b3-61216d1b702f}

$$
\mathsf{Auth}
$$

## E0040 {#848718cb-be87-521f-99a3-de37b5f475f7}

$$
\mathbb{T} = \mathbb{T}_{\mathsf{auth}} \oplus (\mathbb{T}_{\mathrm{res}} + \mathbb{F}_{\mathrm{res}})
$$

## E0041 {#c0d04643-f7e8-5c09-ac63-98ffc610f5d9}

$$
\mathsf{IsAuth}(t) :\equiv \exists\, e : \mathbb{T}_{\mathsf{auth}},\ t = \mathsf{inl}\,e
$$

## E0042 {#74cb3f22-e9c6-58bd-bbb6-ce8f00cb2a3c}

$$
\mathrm{residualTerminal}(r) := \mathsf{inr}\,r
$$

## E0043 {#b17ab58f-ce35-5e02-a0f7-31986542be2f}

$$
r
$$

## E0044 {#229ed1cc-e9de-5f5d-9779-1b99168e2452}

$$
\neg\,\mathsf{IsAuth}(\mathrm{residualTerminal}(r))
$$

## E0045 {#11faa48c-e044-5014-b497-d9d156532549}

$$
\mathbb{T}
$$

## E0046 {#20f782bc-dd7a-5e6f-a7df-2971539ec128}

$$
\operatorname{im}(\mathsf{inl}) \cap \operatorname{im}(\mathsf{inr}) = \varnothing
$$

## E0047 {#b09cf7c8-b4ca-510f-9a35-18aed57c5eec}

$$
\Omega_{\Lambda\Omega}\Rightarrow\mathsf{Auth}
$$

## E0048 {#d1b1040d-abfe-5f78-991f-39b91c25f3ea}

$$
\mathsf{IsAuth}(\mathrm{residualTerminal}(r))
$$

## E0049 {#7629264b-0c32-51d4-a46c-ca46afaa5297}

$$
e : \mathbb{T}_{\mathsf{auth}}
$$

## E0050 {#be49f9fa-3e2b-54cf-86cd-bd1643ff6228}

$$
\mathrm{residualTerminal}(r) = \mathsf{inl}\,e
$$

## E0051 {#09bfbcca-e0e6-5146-a794-fe3905250cbc}

$$
\mathrm{residualTerminal}(r)
$$

## E0052 {#5ef18873-c6d6-591a-80dd-31f268ef1802}

$$
\mathsf{inr}\,r
$$

## E0053 {#affe6dbd-f1ed-57fa-bbec-4658b73afd44}

$$
\mathsf{inr}\,r = \mathsf{inl}\,e
$$

## E0054 {#928762d7-abc6-5b8c-927c-2888d732f8c9}

$$
\square
$$

## E0055 {#75cd6bda-d11c-5d18-b2b5-5a5638bc9864}

$$
r_0
$$

## E0056 {#c0401f2f-d9fa-5017-aa78-3e00f901db01}

$$
\prod_r \mathsf{IsAuth}(\mathrm{residualTerminal}(r))
$$

## E0057 {#aea1c881-e9a1-5094-ac04-f272bb707a76}

$$
\exists\, r_0 : \mathsf{ResidualOutcome} \implies \Big(\forall\, r,\ \mathsf{IsAuth}(\mathrm{residualTerminal}(r))\Big) \to \mathsf{False}
$$

## E0058 {#c6143bc4-cec3-5c22-8234-89a724c71c4b}

$$
\mathsf{IsAuth}(t)
$$

## E0059 {#2f0f8c98-42af-5a70-83be-51c988f1ec40}

$$
t
$$

## E0060 {#fde58fa7-8d27-5efe-9320-56ddb58df634}

$$
D
$$

## E0061 {#281d71a3-ed8a-5536-9dea-5cab525a043a}

$$
V
$$

## E0062 {#afc1ed2f-b31b-5103-8259-8110bdb5f00f}

$$
U : \operatorname{Nat}(\Omega_{\Lambda\Omega}, \mathsf{Auth}) \to \prod_r \mathsf{IsAuth}(\mathrm{residualTerminal}(r))
$$

## E0063 {#a6f72dcc-4d0d-5a72-bb34-0b02bd6e39af}

$$
\operatorname{Nat}(\Omega_{\Lambda\Omega}, \mathsf{Auth})
$$

## E0064 {#bd2f5bf2-dc63-583b-a012-37f06bb68015}

$$
\varnothing
$$

## E0065 {#c877ffa8-4e3c-5232-bd7a-d9672a764ca2}

$$
\mathsf{IsGuardedAuth}
$$

## E0066 {#6eb4b2c3-54d6-5fa9-8a20-3daa23f55eac}

$$
C^0 := V \to \mathbb{Z}
$$

## E0067 {#6c05d2f2-8515-5d68-afe6-acb599e7be98}

$$
C^1 := E \to \mathbb{Z}
$$

## E0068 {#d6422d39-cdf6-583b-b90f-bff65d2307e8}

$$
d^0 s(e) := s(\mathrm{tgt}(e)) - s(\mathrm{src}(e))
$$

## E0069 {#8bf08793-b1ca-5c9a-94b1-225ddb1aa557}

$$
\operatorname{IsCoboundary}(c) := \exists s, d^0 s = c
$$

## E0070 {#85ae446d-696f-5f14-be0d-d03c9f3dff52}

$$
\operatorname{IsObstruction}(c) := \neg \operatorname{IsCoboundary}(c)
$$

## E0071 {#f2ea6ea4-0227-523e-9578-ff9c0f34dae8}

$$
\mathcal{R}(c)
$$

## E0072 {#b3675336-a7ab-546f-8217-48b639fe7f1b}

$$
\operatorname{Sum.inr}
$$

## E0073 {#782a16c4-49a0-5b08-acdb-98bc058ad38b}

$$
\Pi^\sharp(e)
$$

## E0074 {#0ed0f2ce-f10c-52e9-b75a-dfe9f20d7c0b}

$$
\operatorname{Sum.inl}
$$

## E0075 {#5216aebe-e595-56dc-b808-03de14f2ade1}

$$
\leq 4
$$

## E0076 {#2ab780db-7516-5c71-b06c-32585518b0ed}

$$
\leq 8
$$

## E0077 {#e8a4bbda-ae5c-5945-b46c-1fe4a5d38270}

$$
(\forall r,\ \mathsf{IsAuth}(\mathrm{residualTerminal}(r))) \to \mathsf{False}
$$

## E0078 {#58f35d76-7307-5c90-9053-a46930cb3718}

$$
\operatorname{Nat}(\Omega_{\Lambda\Omega}, \mathsf{Auth}) = \emptyset
$$

## E0079 {#935e55ee-b572-50f3-8666-9bf97e94738e}

$$
U
$$

## E0080 {#be8747b2-a2be-5087-8128-4f16a7b42b46}

$$
\Sigma
$$

## E0081 {#46195f60-0ae1-5a12-b501-4229c7d295e2}

$$
\chi
$$

## E0082 {#1abbad36-e737-5006-a0df-7ffac347e020}

$$
\mathsf{Inv}
$$

## E0083 {#c2c31a44-ef8a-5d3e-981b-261dcb915a57}

$$
\gamma_{u,v}
$$

## E0084 {#65c0effe-f1b3-5af7-8e25-1e78e5526259}

$$
\mathcal{L}_\Omega
$$

## E0085 {#80c29140-58aa-519a-886c-6f2cfca80b2e}

$$
d^1 d^0 = 0
$$

## E0086 {#cb75a961-b953-5db0-834f-92b618b5de5c}

$$
Q^1 = C^1 / \mathrm{im}\,d^0
$$

## E0087 {#19ada606-44bb-5003-8fe7-c8789121d9b6}

$$
H^1 = \ker d^1 / \mathrm{im}\,d^0
$$

## E0088 {#d004858d-2646-53d9-87d5-b8b364ac5e3c}

$$
\mathbb{T}_{\mathsf{auth}} \oplus (\mathbb{T}_{\mathrm{res}} + \mathbb{F}_{\mathrm{res}})
$$

## E0089 {#4349ccce-a9a8-5c4e-b686-b47b06840cb9}

$$
\exists\,e,\ t = \mathsf{inl}\,e
$$

## E0090 {#d45526df-742d-5219-a1ff-c9c08827e506}

$$
\operatorname{Nat}(F, G)
$$

## E0091 {#49088633-91a3-5c14-a712-4fcc5bbf0565}

$$
F \Rightarrow G
$$

## E0092 {#afcd3e09-d7d8-5faf-abe8-b15e444acb16}

$$
\operatorname{Nat} = \varnothing
$$

## E0093 {#d8ff247d-f993-5b29-b999-654d17e4c463}

$$
C^0 \xrightarrow{d^0} C^1 \xrightarrow{d^1} C^2
$$

## E0094 {#c9a5b5bd-e388-544a-8816-4dea71e42b56}

$$
Q^1 := C^1/\operatorname{im} d^0
$$

## E0095 {#c05f774b-c06d-58df-8013-4a24c996e2e6}

$$
H^1 = \ker d^1/\operatorname{im} d^0
$$

## E0096 {#f9d89467-b318-50dc-8c33-93a2be0296d2}

$$
\mathrm{ObstructionRegime}(k{=}1)
$$

## E0097 {#3ba08637-a3bb-5039-aaf9-39d8711f7c55}

$$
C^0, C^1, C^2
$$

## E0098 {#dbb65d90-4e93-51b8-90fb-ca0ed0228240}

$$
d^0, d^1
$$

## E0099 {#75993c4e-db22-564e-ab49-ed6f391ce3d2}

$$
d^1 \circ d^0 = 0
$$

## E0100 {#12de8f87-cc93-524d-b096-5445c1804fbb}

$$
H^1 = 0
$$

## E0101 {#fad23cc2-31e3-5502-8e94-b504a25e0e46}

$$
\operatorname{im} d^0 = \ker d^1
$$

## E0102 {#a5eed349-026d-5647-8d7d-5de177650ca9}

$$
\operatorname{im} d^0
$$

## E0103 {#f45ad6c7-f045-515e-8ebf-a30d15a7890b}

$$
\operatorname{Nat}(\Omega_{\Lambda\Omega},\mathsf{Auth}) = \varnothing
$$

## E0104 {#55122650-66c2-5691-b6c9-2fcdd4c3c68b}

$$
H^1
$$


```

## `atlas/archive/070_pea/160_the_authority_firewall_a_machine_checked_separation_of_evidence_from_authority_in_finite_systems/authority_firewall_monograph.md`

- original: `atlas/archive/070_pea/160_the_authority_firewall_a_machine_checked_separation_of_evidence_from_authority_in_finite_systems/authority_firewall_monograph.md`
- sha256: `39dc21a60264b525296d1ff3485205524d6fc3b556451b424ad2b15d0042d59f`
- words: 9938

```markdown
<div align="center"># The Authority Firewall: A Machine-Checked Separation of Evidence from Authority in Finite Systems</div>
<div align="center">Jeremy H. Carroll</div>
<div align="center">2026-10-23</div>
<div align="center">Version 2.1.1</div>

## Abstract

**In one line:** a finite verifier's certificate type splits as a coproduct $\mathbb{T}=\mathbb{T}_{\mathsf{auth}}\oplus(\mathbb{T}_{\mathrm{res}}+\mathbb{F}_{\mathrm{res}})$ — authority terminals in one summand, all residual/defect outcomes in the other — and we prove, axiom-free in Lean 4, that no residual outcome inhabits the authority summand ($\operatorname{im}(\operatorname{inl}) \cap \operatorname{im}(\operatorname{inr}) = \varnothing$); hence, within this terminal-type discipline, residual evidence cannot directly be read as an authority terminal.

We demonstrate that in a finite verification system built on a two-lane architecture — one lane for obstruction evidence (Obstruction Evidence Lane), one for authority (Descent Authority Lane) — the evidence lane and the authority lane are **structurally disjoint**: a residual outcome classified by the evidence lane lands in the residual summand through the residual terminalizer and cannot be evaluated as an authority terminal. The pointwise form of this Separation Theorem is **proven axiom-free in Lean 4** (bundled directly in `lean4/ResidualNonCreation.lean` — pure Lean 4 kernel without custom axioms; `#print axioms` reports none). The proof does not depend on finiteness or cochain operations; it operates as a general coproduct lemma over declared payload types applied to a finite verification architecture. The categorical form ($\operatorname{Nat}(\Omega_{\Lambda\Omega}, \mathsf{Auth}) = \varnothing$) is a **named open conditional** on a prose reduction. We illustrate the firewall on an internal Kaggle solver audit whose authority gate reported no promotion; the audit artifacts required for public empirical status are listed in Reproducibility. The paper discloses every open item: what is machine-checked, what rests on prose, and what remains an external trust assumption.

**Claim type:** `[VERIFIED]` at the pointwise/type-design level; `[VERIFIED, CONDITIONAL + hypotheses]` at the categorical level, with hypotheses H3 (no descent functor, no verifier on residual closure) and the dependent-family-to-natural-transformation bridge. See §5 for the complete honest-scope ledger.

Why a Researcher Should Care

`[INTERPRETIVE]` Many finite verification and AI-evaluation systems quietly conflate "this candidate survived my checks" with "this candidate is certified." This paper gives a minimal, machine-checked type discipline for refusing that promotion: evidence can be recorded, transported, and scored, but residual terminalization cannot inhabit the authority summand unless a separate authority witness exists. The result is useful because it isolates exactly what Lean verifies, exactly what remains conditional, and exactly where the irreducible trust root still lives.

## Context

**Lead sentence.** `[VERIFIED]` In type-theoretic terms, the result is a coproduct-separation theorem applied to a finite verification architecture: residual/obstruction outputs and authority certificates occupy disjoint summands of the terminal type, so residual terminalization cannot produce an authority certificate.

## 1. The Self-Authorization Failure Mode

### 1.1 The trust-bootstrap problem

Any system that verifies its own output faces a structural dilemma: the act of verification is itself an output that must be verified. If the system can certify its own results — if evidence of having *attempted* a check can promote itself to *authority* that the check passed — then the verification pipeline is circular. The system becomes its own witness, its own judge, and its own appeals court.

This is not a hypothetical concern. In AI systems that generate candidate solutions and then evaluate them, the evaluation pipeline is often implemented *by the same codebase* that generated the candidates. A solver that enumerates candidate rules, filters them against examples, and reports the survivors as "certified" is performing exactly this self-certification: the evidence that candidates *survived a filter* is treated as authority that the answer is *correct*. The filter may be sound on its inputs — every candidate that passes genuinely matches the examples — but soundness-on-inputs is not correctness-on-the-query. The leap from "survived my filter" to "certified correct" is the self-authorization failure mode.

### 1.2 Policy vs. structure

The standard defense is access control: policies that restrict which components may write to which registers, audit logs that flag suspicious promotions, human reviewers who catch circular reasoning. These defenses are necessary but insufficient. A policy says "you must not promote evidence to authority"; a type system says "you *cannot*." The difference matters when the system is autonomous, when the human reviewer is unavailable, or when the promotion happens through a chain of individually-plausible steps that no single policy check catches.

We propose a structural alternative: design the system so that the *types* of evidence-lane outputs and authority-lane inputs are **disjoint by construction**. Not "disjoint because a policy forbids mixing them" — disjoint because the coproduct structure prevents an existing residual terminal from being identified with an authority terminal value. Within this terminal-type discipline, residual terminalization maps to the residual summand $\operatorname{inr}(r)$, which cannot be evaluated as an authority terminal $\operatorname{inl}(a)$. While this constructor disjointness prevents identifying a residual terminal value with an authority certificate, it does not by itself prevent callers from constructing separate, newly minted authority records; that boundary requires an explicit operational gate.

### 1.3 The Separation Theorem (preview)

This paper establishes that such a structural separation exists and is machine-checkable. In the Layered Authority Framework (General Theory of Layered Authority) tower, a six-layer architecture for finite verification systems:

- The **evidence lane** (Obstruction Evidence Lane: layers 1–3) detects defects, classifies them into a repair quotient $Q^1$, and records survivors.
- The **authority lane** (Descent Authority Lane: layers 4–5) certifies results via finite descent, compares them, and closes the verification.
- The **terminal layer** (Layer 6: $\Omega_{\Lambda\Omega}$, Residual Closure) classifies residual closures into $\mathbb{T}_{\mathrm{res}} + \mathbb{F}_{\mathrm{res}}$.
- The **firewall** between them enforces: $[q] \in Q^1 \not\Rightarrow \mathsf{Auth}$. Evidence is never authority.

The pointwise form of this separation — that no residual outcome can inhabit the authority terminal type — is proven in a small axiom-free Lean 4 kernel (bundled in `lean4/ResidualNonCreation.lean`; §3.3, Reproducibility). The categorical form (no natural transformation from the residual-closure functor to the authority functor) is a named conditional on a prose reduction that we disclose and defer to a companion paper.

We illustrate the firewall in §4 on an internal audit of a Kaggle competition solver that attempted exactly the self-certification pattern described above (pending public reproducibility artifacts). Under the reported audit conditions, the recorded authority gate reported no authority promotion. The solver's baseline score was treated as diagnostic output, not certified authority.

### 1.4 What this paper is not

This paper does not claim that the Layered Authority Framework tower is the only way to achieve structural separation, nor that structural separation alone suffices for AI safety. It claims one thing: that in this architecture, residual terminalization produces an outcome in the residual summand that cannot be identified with an authority terminal at the pointwise level, machine-checked; it is illustrated on an internal audit case (pending public reproducibility artifacts), not empirically validated. The honest-scope section (§5) lists every open item, including the irreducible trust root (C4: the replay-checker itself must be externally audited) and the categorical extension that remains prose.

## 2. Two-Lane Architecture: Evidence vs. Authority

### 2.1 Five primitives

The Layered Authority Framework tower is built from five primitive operations, each corresponding to a stage in the detection and resolution of defects in a finite system. We state them as definitions here; the compression theorem is an imported spine dependency typed `[VERIFIED, CONDITIONAL + hypotheses]` on the versioned canonical spine.

**Definition 2.1 (Five Primitives).** Let $(X, \partial)$ be a finite system with boundary operator $\partial$. The five primitives are:

1. **Difference** $C^1$: the space of 1-cochains measuring local defects. A defect is a discrepancy between a direct computation and a pasted (composed) computation: $\delta_b := \text{direct}_b - \text{pasted}_b$ where defined. Definition, not a theorem.
2. **Repair** $d^0$: the 0-coboundary operator. A defect in $\text{im}(d^0)$ is *exact* — it can be repaired by adjusting a 0-cochain (a local gauge choice). Definition, not a theorem.
3. **Quotient** $Q^1 := C^1 / \text{im}(d^0)$: the repair quotient. A class $[q] \in Q^1$ is a defect modulo repairs — an obstruction modulo local gauge choice that may or may not be closed under $d^1$. (Only nonzero classes in first cohomology $H^1 = \ker d^1 / \text{im}\,d^0$ certify non-repairability). Definition, not a theorem.
4. **Closure** $d^1$: the 1-coboundary operator. A 1-cochain $c$ with $d^1 c = 0$ is *closed* — it satisfies the global consistency condition. The quotient of closed cochains by exact ones gives the first cohomology $H^1 = \ker d^1 / \text{im}\,d^0$. Definition, not a theorem.
5. **Authority** $\Pi^\sharp$: the terminalizer. A terminalizer certificate is evidence that a finite descent process has converged — that the system has been verified against all relevant checks and the result is stable. Authority requires *external* evidence (a verified replay, a descent witness), not the defect data itself. Definition at the structural level; realization remains conditional on C4 (§5).

**Theorem 0.1** (Compression). `[VERIFIED, CONDITIONAL + hypotheses]` Every operation in the Layered Authority Framework tower factors through these five primitives, assuming the versioned canonical spine proof of §0.1. The factorization is unique up to the equivalence induced by $Q^1$. This paper imports that theorem; it does not re-prove it.

### 2.2 The evidence lane (Obstruction Evidence Lane)

The first three primitives — Difference, Repair, Quotient — form the **evidence lane**, governed by the General Theory of Finite Obstruction Calculus (Obstruction Evidence Lane). This lane *detects and classifies* defects but grants no authority:

- **Layer 1** ($\Omega_\partial$, Obstruction Evidence Lane): Detect defects. Compute $C^1$, identify exact repairs ($\text{im}\,d^0$), form the quotient $Q^1$. Classify each defect into one of three cohomological terminals — exact repair, stabilized survivor, or open obstruction — with **refusal / NoRule as a fourth routing terminal** (a defect may be routed out rather than classified; the cohomological part is three-way, the routing outcome is not a fourth cohomology class).
- **Layer 2** ($\Omega_\chi$, Transition Invariant Reindexing): Transport defect classifications across certified transitions. If a system is modified (a code change, a parameter update), reindex the obstruction invariants.
- **Layer 3** ($\Omega_O$, Diagnostic Composition Layer): Compare and compose obstruction diagnostics. Build a complete picture from partial observations.

The output of the evidence lane is a **classified residual**: a defect class $[q] \in Q^1$ together with its terminal classification. This output is *evidence* — it says what was found. It is not *authority* — it does not say the system is correct.

### 2.3 The authority lane (Descent Authority Lane)

The last two primitives — Closure and Authority — form the **authority lane**, governed by the General Theory of Finite Descent Authority (Descent Authority Lane). This lane *certifies* results:

- **Layer 4** ($\Omega_A$, Descent Authority Lane): Certify via finite descent. A descent witness is a terminating chain of checks, each reducing the verification problem to a smaller one, bottoming out at a base case. The descent must be *external* to the evidence lane — it cannot reuse the defect data as its own witness.
- **Layer 5** ($\Omega_\kappa$, Finite-Shadow Approximation): Continuum finite-shadow. Verify that the finite approximation faithfully represents the system.

The terminal layer ($\Omega_{\Lambda\Omega}$, Residual Closure Layer) classifies residual closures — what remains after all detection and repair. Its output lands in $\mathbb{T}_{\mathrm{res}} + \mathbb{F}_{\mathrm{res}}$ (residual classes or typed failures), structurally disjoint from the authority terminal $\mathbb{T}_{\mathsf{auth}}$.

### 2.4 The firewall

The two-lane architecture:

``​`text
  EVIDENCE / RESIDUAL CLOSURE                         AUTHORITY / DESCENT
  ┌─────────────────────────────────────────┐         ┌─────────────────────────────────────────┐
  │ Layer 1: Ω_∂ (Obstruction Evidence)     │         │ Layer 4: Ω_A (Descent Authority Lane)   │
  │  Detect defects, compute C¹, Q¹         │         │  Finite descent, external witness       │
  ├─────────────────────────────────────────┤         ├─────────────────────────────────────────┤
  │ Layer 2: Ω_χ (Transition Reindexing)    │         │ Layer 5: Ω_κ (Finite-Shadow Approx.)    │
  │  Transport across transitions           │         │  Continuum shadow                       │
  ├─────────────────────────────────────────┤         └────────────────────┬────────────────────┘
  │ Layer 3: Ω_O (Diagnostic Composition)   │                              │
  │  Compare / compose diagnostics          │                              │
  ├─────────────────────────────────────────┤                              │
  │ Layer 6: Ω_ΛΩ (Residual Closure Layer)  │                              │
  │  Residual closure classification        │                              │
  └────────────────────┬────────────────────┘                              │
                       │                                                   │
                       ▼                                                   ▼
                𝕋_res + 𝔽_res                                           𝕋_auth
                (inr summand)                                           (inl summand)
                       │                                                   │
                       └───────────────── FIREWALL ────────────────────────┘
                                      [q] ∈ Q¹ ⇏ Auth
                                  Sum.inr ≠ Sum.inl
``​`

The boundary between evidence and authority is enforced by the **firewall invariant**:

**Definition 2.2 (Authority, canonical §II.2).** For a layer $S$ and object $x$:

$$\mathsf{Authority}_S(x) := \Sigma(t : \mathbb{T}_{\mathsf{auth}})(\Pi^\sharp_S(x) = \mathsf{inl}(t) \wedge \mathsf{IsAuth}_S(t))$$

where $\mathsf{IsAuth}_S$ is a seven-guard predicate requiring: (1) a verified replay hash, (2) matching replay, (3) terminalizer present, (4) exhaustive search ($\kappa = 0$), (5) zero defect ($\delta = 0$), (6) descent witness, and (7) replay freshness. This is a well-formed Σ-record definition, not a theorem. **Ownership (Descent Authority Lane/Layered Authority Framework split):** the Authority *type*, $\mathsf{IsAuth}$, and the descent-packet data are **Descent Authority Lane-owned and imported here** (canonical §II.2); this paper does not mint them. What this paper contributes is the Layered Authority Framework-side **non-promotion rule** — that the residual lane cannot reach the authority summand — plus its terminalization discipline. Finite Obstruction Calculus/Obstruction Evidence Lane diagnoses and routes; it mints no authority.

> **Guard-scope firewall — $\mathsf{IsAuth}_S$ (seven guards) and the mechanized `IsGuardedAuth`.**
> The Lean kernel at `lean4/ResidualNonCreation.lean` formalizes both the raw coproduct separation (over freely inhabited `AuthEvidence`) and the full seven-guard operational predicate $\mathsf{IsAuth}_S$ (over `GuardedAuthEvidence` requiring proof of `AllGuardsPass`).
> Theorem `is_auth_s_factors_through_is_auth` mechanizes **PL-024-7**, proving that operational authority $\mathsf{IsAuth}_S$ factors through structural summand authority.
> Furthermore, the typed component bridge shows that any non-repairable obstruction in the discrete diagnostic cochain complex ($[c] \neq 0$ in $Q^1 = C^1 / \operatorname{im} d^0$) is mapped to a residual terminal that cannot inhabit the authority summand and strictly falsifies the truthful `deltaZero` guard.

The firewall invariant states:

> **No transport, realization, descent-repair, or feedback inhabits the authority summand.** (Canonical L932)

In particular, for any cohomology class $[q] \in Q^1$: $[q] \in Q^1 \not\Rightarrow \mathsf{Auth}$. Evidence is never authority. This is the Separation Theorem, proven pointwise in §3.

### 2.5 Which authority — scoping $\mathsf{Auth}$ (Layered Authority Framework)

`[SCOPE FENCE]` "Authority" is not one thing, and this paper does not earn all of it. Every unqualified use of $\mathsf{Auth}$, "authority", or "certified" in this paper is to be read at exactly one of the following scopes:

| Scope | Meaning | Status in this paper |
|---|---|---|
| **ContractAuthority** | The declared contract/packet schema was satisfied: the terminal carries the fields the contract names. | **In scope.** This is what $\mathbb{T}_{\mathsf{auth}}$ and the Def 2.2 Σ-record encode. |
| **VerifierScopedAuthority** | The declared verifier, on its declared inputs and within its declared evidence ceiling, reports the seven guards met. Sound only relative to that verifier — the C4 trust root (§5.3). | **In scope, and the strongest scope this paper reaches.** |
| **SemanticAuthority** | The certified proposition is *true of the world* — "the answer is correct." | **NOT AVAILABLE.** Requires a declared semantic adapter. **No semantic adapter is declared in this paper**, so no result here licenses it. |

This distinction is load-bearing for §1.1 and §4: the self-authorization failure mode is precisely a
silent slide from VerifierScopedAuthority ("survived my filter") to SemanticAuthority ("certified
correct"). The firewall of §3 blocks a *different*, narrower promotion — residual → authority summand
— and blocks it *structurally*. It does **not** convert VerifierScopedAuthority into SemanticAuthority,
and no amount of exact repair, replay, or diagnostic success does either (Layered Authority Framework non-promotion). A
passing verifier means the checks passed; it does not mean the claim is true. §4's Kaggle case illustrates the two distinct stages: before adversarial review, unverified flags passed the inadequate operational checks on asserted inputs; subsequent out-of-band review caught the missing truth tables and non-independent evaluator, after which the authority route refused promotion.

## 3. The Separation Theorem (Pointwise)

### 3.1 Theorem statement

**Theorem 3.1 (Separation / Firewall, pointwise form).** `[VERIFIED]`

Let the terminal type split as $\mathbb{T} = \mathbb{T}_{\mathsf{auth}} \oplus (\mathbb{T}_{\mathrm{res}} + \mathbb{F}_{\mathrm{res}})$, where $\mathbb{T}_{\mathsf{auth}}$ is the authority terminal type carrying terminalizer evidence, and $\mathbb{T}_{\mathrm{res}} + \mathbb{F}_{\mathrm{res}}$ collects every residual outcome (classified residual cohomology classes and typed closure/absorption failures). Define:

- $\mathsf{IsAuth}(t) :\equiv \exists\, e : \mathbb{T}_{\mathsf{auth}},\ t = \mathsf{inl}\,e$
- $\mathrm{residualTerminal}(r) := \mathsf{inr}\,r$

Then for every residual outcome $r$:

$$\neg\,\mathsf{IsAuth}(\mathrm{residualTerminal}(r))$$

That is: no residual terminal is an authority terminal. The injection images within the ambient terminal type $\mathbb{T}$ have empty intersection: $\operatorname{im}(\mathsf{inl}) \cap \operatorname{im}(\mathsf{inr}) = \varnothing$.

This (the **Pointwise Coproduct Separation Theorem**) is a theorem about systems that adopt this terminal-type discipline. It does not claim that every verification architecture must use this coproduct; it demonstrates that, once the authority and residual terminals are separated by this coproduct, residual-to-authority promotion is type-refused in this model. The conditional categorical form — no natural transformation $\Omega_{\Lambda\Omega}\Rightarrow\mathsf{Auth}$ under the functor category restriction and component factorization of §3.7 — is the **Categorical Firewall Theorem**; this restriction is scoped as an interface routing policy on terminal types (noting that constructor disjointness alone without category restrictions does not exclude natural transformations between constant singleton functors).

### 3.2 Proof

The proof is a single application of **coproduct-constructor disjointness** — the standard HoTT / type-theoretic fact that the two injections of a binary coproduct have disjoint images. In Lean 4, this is `Sum.noConfusion`: given `Sum.inr r = Sum.inl e`, derive `False`.

Suppose for contradiction that $\mathsf{IsAuth}(\mathrm{residualTerminal}(r))$ holds. Then there exists $e : \mathbb{T}_{\mathsf{auth}}$ such that $\mathrm{residualTerminal}(r) = \mathsf{inl}\,e$. But $\mathrm{residualTerminal}(r)$ is definitionally equal to $\mathsf{inr}\,r$, so we have $\mathsf{inr}\,r = \mathsf{inl}\,e$ — a constructor clash. This is `False` by `Sum.noConfusion`. $\square$

**Consequence (Theorem 3.2).** `[VERIFIED, CONDITIONAL + hypotheses]` If the residual layer is inhabited (any residual outcome $r_0$ exists — and residuals do exist), then the authority-extracting dependent family $\prod_r \mathsf{IsAuth}(\mathrm{residualTerminal}(r))$ is uninhabited:

$$\exists\, r_0 : \mathsf{ResidualOutcome} \implies \Big(\forall\, r,\ \mathsf{IsAuth}(\mathrm{residualTerminal}(r))\Big) \to \mathsf{False}$$

This is the immediate consequence of Theorem 3.1: instantiate the quantified statement at $r_0$.

### 3.3 Lean 4 kernel — verbatim listing

The following is the self-contained Lean 4 kernel, bundled directly in this deposit under `lean4/ResidualNonCreation.lean` (and historically developed in `GTTA14_ResidualNonCreation.lean`). It compiles under standard Lean 4 with zero external dependencies and zero errors, and in-file `#print axioms` reports **no axioms** for every theorem — the proofs are fully constructive, using only definitional equality and constructor disjointness. (Verified build and axiom report: see Reproducibility.)

``​`lean
/-!
## Residual Non-Creation and Terminal Disjointness

Formal verification of the Pointwise Coproduct Separation Theorem:
In a binary coproduct terminal type `Terminal := AuthEvidence ⊕ ResidualOutcome`,
residual terminals mapped via `Sum.inr` cannot inhabit the authority summand `Sum.inl`.

Namespace: `OmegaCore.ResidualClosureLayer`
Axioms: None (fully constructive, `#print axioms` reports no axioms).
-/

namespace OmegaCore.ResidualClosureLayer

/-- Authority terminal type `𝕋_auth`. An authority terminal carries terminalizer evidence. -/
structure AuthEvidence where
  packetId : String
  terminalizerId : String
  replayable : Bool
  deriving DecidableEq, Repr

/-- The residual terminalizer codomain `𝕋_res + 𝔽_res`: either a classified residual
    cohomology class (`residualClass`) or a typed closure/absorption failure (`residualFailure`).
    It contains no authority evidence by construction. -/
inductive ResidualOutcome where
  | residualClass : String → ResidualOutcome
  | residualFailure : String → ResidualOutcome
  deriving DecidableEq, Repr

/-- The global terminal type: authority terminals `⊕` residual outcomes.
    `inl` is the `𝕋_auth` summand, `inr` is the disjoint `𝕋_res + 𝔽_res` summand. -/
abbrev Terminal : Type := AuthEvidence ⊕ ResidualOutcome

/-- Authority predicate on a terminal: it lies in the `𝕋_auth` summand. -/
def IsAuth (t : Terminal) : Prop := ∃ e : AuthEvidence, t = Sum.inl e

/-- The residual terminalizer: every residual object terminalizes into the
    disjoint `inr` summand `𝕋_res + 𝔽_res`. -/
abbrev residualTerminal (r : ResidualOutcome) : Terminal := Sum.inr r

/-- Pointwise Coproduct Separation Theorem (Theorem 3.1):
    Residual terminalization produces a value in the residual summand and
    cannot identify that value with an authority terminal. -/
theorem residual_not_auth (r : ResidualOutcome) : ¬ IsAuth (residualTerminal r) := by
  intro h
  cases h with
  | intro e he =>
    have he' : (Sum.inr r : Terminal) = Sum.inl e := he
    contradiction

/-- Authority extractor dependent family over all residual outcomes. -/
abbrev AuthExtractor : Prop := ∀ (r : ResidualOutcome), IsAuth (residualTerminal r)

/-- Dependent-Family Emptiness (Theorem 3.2):
    Once the residual layer is inhabited (any residual object `r0` exists),
    the authority-extracting dependent family `AuthExtractor` is uninhabited. -/
theorem nat_residual_auth_empty (r0 : ResidualOutcome) : AuthExtractor → False := by
  intro α
  exact residual_not_auth r0 (α r0)

/-- Positive restatement: the only lawful inhabitant of `𝕋_auth` carries
    terminalizer evidence, never the residual terminalizer's output. -/
theorem authority_only_via_evidence (t : Terminal) (h : IsAuth t) :
    ∃ e : AuthEvidence, t = Sum.inl e := h

/-- Concrete finite witness proving inhabitation of `ResidualOutcome`. -/
def residualWitness : ResidualOutcome :=
  ResidualOutcome.residualClass "q42"

/-- Unconditional emptiness of the authority extractor family via concrete witness. -/
theorem authExtractor_empty : AuthExtractor → False :=
  nat_residual_auth_empty residualWitness

#print axioms residual_not_auth
#print axioms nat_residual_auth_empty
#print axioms authority_only_via_evidence
#print axioms authExtractor_empty

end OmegaCore.ResidualClosureLayer
``​`

### 3.4 Walkthrough

For readers unfamiliar with Lean 4, we annotate the key definitions:

| Lean construct | Mathematical object | Role in the proof |
|---|---|---|
| `structure AuthEvidence` | $\mathbb{T}_{\mathsf{auth}}$ | Authority terminal type. Carries `packetId`, `terminalizerId`, `replayable` — terminalizer evidence fields. |
| `inductive ResidualOutcome` | $\mathbb{T}_{\mathrm{res}} + \mathbb{F}_{\mathrm{res}}$ | Residual terminalizer codomain. Two constructors: classified residual (`residualClass`) and typed failure (`residualFailure`). Contains no authority evidence. |
| `abbrev Terminal` | $\mathbb{T}$ | The global terminal type: `AuthEvidence ⊕ ResidualOutcome`. The `⊕` is Lean's `Sum` type — a binary coproduct with injections `Sum.inl` and `Sum.inr`. |
| `def IsAuth` | $\mathsf{IsAuth}(t)$ | The authority predicate: $t$ lies in the `inl` (authority) summand. |
| `abbrev residualTerminal` | $\mathrm{residualTerminal}(r)$ | Maps every residual into the `inr` summand. Declared `abbrev` (not `def`) so Lean can see through it during type-checking. |
| `theorem residual_not_auth` | Theorem 3.1 | **The co-inhabitation witness.** Proof: assume `IsAuth (residualTerminal r)`, obtain `e` and equality `inr r = inl e`, derive `False` by `contradiction` (constructor disjointness). |
| `theorem nat_residual_auth_empty` | Theorem 3.2 | **Firewall consequence.** Given any inhabitant `r0`, instantiate `residual_not_auth r0` at the quantified statement's witness. |
| `theorem authority_only_via_evidence` | Positive form | The only inhabitants of $\mathsf{IsAuth}$ carry terminalizer evidence — tautological but clarifying. |

**What `#print axioms` reports:** Nothing. All theorems depend on zero axioms — not `propext`, not `Classical.choice`, not `Quot.sound`. The proof is fully constructive.

### 3.5 Worked reproducible finite example

`[VERIFIED]` The smallest concrete replay uses one authority packet and one residual class. In the global terminal type, the authority packet lands in `Sum.inl`; the residual class lands in `Sum.inr`. The theorem says the second row cannot be read as the first row.

| Row | Data | Terminal constructor | Authority? |
|---|---|---|---|
| 1 | `AuthEvidence(packetId = "A17", terminalizerId = "T3", replayable = true)` | `Sum.inl` | yes |
| 2 | `ResidualOutcome.residualClass "q42"` | `Sum.inr` | no |

Reproducible Lean replay (executable against `lean4/ResidualNonCreation.lean`):

``​`lean
open OmegaCore.ResidualClosureLayer

#check residual_not_auth

example :
    ¬ IsAuth
      (residualTerminal
        (ResidualOutcome.residualClass "q42")) :=
  residual_not_auth
    (ResidualOutcome.residualClass "q42")

#print axioms residual_not_auth
``​`

Expected result: Lean accepts the `example`, and the axiom report for `residual_not_auth` is empty. This is the finite worked instance behind the informal firewall slogan: `q42` may be diagnostic evidence, but its terminal constructor is `Sum.inr`, not `Sum.inl`.

Expected result: Lean accepts the `example`, and the axiom report for `residual_not_auth` is empty. This is the finite worked instance behind the informal firewall slogan: `q42` may be diagnostic evidence, but its terminal constructor is `Sum.inr`, not `Sum.inl`.

### 3.6 Companion kernels

Two additional Lean files establish the same structural separation at other layers of the tower:

**`OmegaCosmology/Primitives/AuthorityNonPromotion.lean` (Descent Authority Lane lane, 109 lines).** `[VERIFIED, CONDITIONAL + H-noEv]` Models `FormalStructure` (five constructors: `structureDerived`, `formalModelValid`, `possibleTask`, `branchRepresentation`, `ruleGeneratesPatterns`) and `AuthorityTerminal` (single constructor `sealed : TerminalizerEvidence → AuthorityTerminal`). Verifies `no_formal_to_authority_when_no_terminalizer` (L77-82): under hypothesis **H-noEv** := `TerminalizerEvidence → False`, no function `FormalStructure → AuthorityTerminal` exists. This is a hypothesis-gated function-emptiness result over **separate types** (not a coproduct), modeling the Descent Authority Lane lane's requirement that authority demands external descent evidence.

> **Vacuity disclosure (scope of this lemma).** `TerminalizerEvidence` is the raw record
> `{packetId : String, terminalizerId : String, replayable : Bool}`, which is **trivially inhabited**
> (e.g. `⟨"", "", false⟩`). Hypothesis **H-noEv** is therefore **unsatisfiable for this record type**,
> and the lemma is **vacuously true**: it constrains no system that can actually be built. The kernel's
> own header records the same limitation ("the original `TerminalizerEvidence` record is raw and easily
> inhabited; the non-promotion lemmas over it are therefore hypothesis-gated"). We retain the lemma as a
> *type-design statement* — it shows the intended shape of the Descent Authority Lane gate — and explicitly **do not**
> read it as a firewall theorem. A non-vacuous Descent Authority Lane lemma requires a terminalizer-evidence type whose
> inhabitation is itself gated by verified replay/descent rather than by free strings and booleans;
> the file's `VerifiedTerminalizerEvidence` lane is a step toward that shape but is **not** yet
> non-vacuous either (its `Prop`-valued fields are inhabitable by `True`). Tracked as **PL-024-6**.

**`OmegaCosmology/Primitives/TerminalDisjointness.lean` (Obstruction Evidence Lane terminals, 24 lines).** `[VERIFIED]` Models the Obstruction Evidence Lane terminals: `exactRepair`, `stabilizedSurvivor`, `openObstruction`, `refusal`. Verifies disjointness of `exactRepair` from each other terminal (`exactRepair ≠ stabilizedSurvivor`, `exactRepair ≠ openObstruction`, `exactRepair ≠ refusal`) by `contradiction` (L14-16). Scope notes: (i) only the `exactRepair` boundary is checked — the remaining pairs (`stabilizedSurvivor ≠ openObstruction`, etc.) are not proven; (ii) `classify_unique` is the trivial single-valuedness of a function (`rfl` plus `symm`, holding for *any* function into *any* type), **not** a substantive uniqueness-of-classification result; (iii) this kernel is terminal-**internal** — it does not reference $\mathbb{T}_{\mathsf{auth}}$. The cross-lane separation is established by `GTTA14_ResidualNonCreation.lean`.

> **Trichotomy note (Finite Obstruction Calculus vocabulary).** The cohomological classification is three-way — exact repair,
> stabilized survivor, open obstruction. `refusal` is a **fourth routing/terminal outcome** (NoRule),
> not a fourth cohomology class; the kernel above carries it as a fourth constructor accordingly.
> Where this paper says "trichotomy", it names the three-way cohomological part only.

### 3.7 Scope caveat

The Lean kernel models a **dependent family**, not a **categorical natural transformation**. It verifies that the family $\prod_r \mathsf{IsAuth}(\mathrm{residualTerminal}(r))$ is empty — no function can extract authority from residual terminals. It does **not** formalize functors, object-maps, or naturality squares.

The categorical statement $\operatorname{Nat}(\Omega_{\Lambda\Omega}, \mathsf{Auth}) = \varnothing$ (no natural transformation from the residual-closure functor to the authority functor) follows by §V.2's **prose reduction**: the residual-closure layer carries no descent functor $D$ and no verifier $V$, so any would-be transformation must factor through the dependent family, which is empty. If a forgetful component map $U : \operatorname{Nat}(\Omega_{\Lambda\Omega}, \mathsf{Auth}) \to \prod_r \mathsf{IsAuth}(\mathrm{residualTerminal}(r))$ is constructed under H3, then the Lean-proven emptiness of the dependent family forces $\operatorname{Nat}(\Omega_{\Lambda\Omega}, \mathsf{Auth})$ empty (a total map into $\varnothing$ has empty domain). Constructing this reduction is the named conditional step **PL-024-1**; it is not mechanized here. The residual is the **named prose hypothesis H3** (canonical Theorem V.2, L3478-3492; the three bullets at L3482-3484) plus that construction, not a missing coherence condition.

This honest gap is the primary target for Paper B (§5.3).

### 3.8 Mechanization of the Seven Operational Guards and Typed Component Bridge

To discharge the open obligations **PL-024-7** and the typed bridge requirement of **PL-024-1**, `lean4/ResidualNonCreation.lean` formalizes:

1. **The Seven Operational Guards ($\mathsf{IsAuth}_S$):**
   ``​`lean
   structure SevenGuards where
     validHash : Bool
     replayMatches : Bool
     terminalizerPresent : Bool
     kappaZero : Bool
     deltaZero : Bool
     descentWitness : Bool
     replayFresh : Bool

   def AllGuardsPass (g : SevenGuards) : Prop :=
     g.validHash = true ∧ g.replayMatches = true ∧ g.terminalizerPresent = true ∧
     g.kappaZero = true ∧ g.deltaZero = true ∧ g.descentWitness = true ∧ g.replayFresh = true
   ``​`
2. **Guarded Evidence and Guard Factorization:**
   Authority evidence `GuardedAuthEvidence` requires a proof of `AllGuardsPass guards`, preventing unchecked construction. Theorem `is_auth_s_factors_through_is_auth` shows that operational authority $\mathsf{IsAuth}_S$ implies structural summand membership $\mathsf{IsGuardedAuth}$.
3. **Discrete Diagnostic Cochain Complex:**
   Given a finite cell topology, 0-cochains $C^0 := V \to \mathbb{Z}$ (vertex potentials) and 1-cochains $C^1 := E \to \mathbb{Z}$ (edge transition discrepancies) are connected by the discrete coboundary $d^0 s(e) := s(\mathrm{tgt}(e)) - s(\mathrm{src}(e))$. Exact repair is defined by $\operatorname{IsCoboundary}(c) := \exists s, d^0 s = c$. Non-repairable obstructions are defined by non-zero classes in $Q^1 = C^1 / \operatorname{im} d^0$, i.e., $\operatorname{IsObstruction}(c) := \neg \operatorname{IsCoboundary}(c)$.
4. **Typed Component Bridge Theorems:**
   - **Bridge Mutual Exclusion (`bridge_mutual_exclusion`):** The canonical diagnostic route $\mathcal{R}(c)$ into $\operatorname{Sum.inr}$ and the guarded authority route $\Pi^\sharp(e)$ into $\operatorname{Sum.inl}$ have strictly disjoint images.
   - **Zero Authority on Diagnostic Route (`bridge_diagnostic_carries_no_authority`):** Diagnostic terminals carry zero authority under both $\mathsf{IsGuardedAuth}$ and $\mathsf{IsAuth}_S$.
   - **Obstruction Guard Refusal (`obstruction_cannot_pass_truthful_guards`):** For any non-repairable obstruction cochain, no evidence whose `deltaZero` guard is truthful can satisfy `AllGuardsPass`.
   - **Cochain Bridge Disjointness (`cochain_bridge_obstruction_disjoint`, `cochain_bridge_obstruction_not_auth_s`):** Obstructed cochains mapped via the diagnostic bridge cannot inhabit the authority summand or satisfy $\mathsf{IsAuth}_S$.

All theorems are verified axiom-free in Lean 4 without custom axioms (`#print axioms` empty).

## 4. Worked Negative Instance: The Laundered Survivor (Internal Audit — Pending Public Reproducibility)

### 4.1 Setup: a Kaggle solver claims certification

We illustrate the firewall on a live internal system (an internal audit, not a public empirical validation — see the section title and §5): a Kaggle competition solver for Boolean function identification. The solver (`BitwiseSolver`) enumerates candidate rules as AST (abstract syntax tree) expressions up to a declared bound (depth $\leq 4$, nodes $\leq 8$), deduplicates by truth table, filters candidates against training examples, and reports survivors. The solver's internal theorem — the `AstShiftExprBoundedReplayKernelTheorem` — claims four properties:

1. Canonical survivor enumeration is complete.
2. Replay checks all examples.
3. Singleton query output is preserved by the certificate.
4. The independent replay kernel evaluates the same normal forms as the candidate enumerator.

If all four held, the solver's output could plausibly be promoted to authority: "the answer is certified because the enumeration is exhaustive, the replay is complete, the output is determinate, and an independent evaluator agrees." This is exactly the self-certification pipeline that the firewall is designed to block.

### 4.2 The adversarial review

An adversarial code review (the "CC1" review, conducted against the shipped source) attacked all four clauses. Two are reported by internal audit as refuted, pending public artifacts:

**Clause 4 — INTERNAL-AUDIT CLAIM, OPEN UNTIL ARTIFACT ATTACHED (no independent evaluator).** ``OPEN`` The "public replay boundary" `candidate_rules_for_replay` is reported by the internal audit as a one-line delegate to `_candidate_rules` — the same internal method, hitting the same process-global singleton rule library. There is no second code path. An "independent verifier" that calls this boundary re-executes the identical enumerator. This is textbook replay self-certification. Public promotion requires the audit artifact, command, and output hash listed in Reproducibility.

Furthermore, the "normal form" is never evaluated. `AnfAstRule.apply` is `self.tt_bytes[value & 0xFF]` — a truth-table lookup, not a tree evaluation. The composite expression types (`UnaryExpr`, `BinaryExpr`, `TernaryExpr`) define no `eval` method. The canonical s-expression is decorative: a bug in the vectorized truth-table computation (`op_shl`, `op_shr`, `op_xor`) would silently desync the printed expression from the applied function, and nothing in the pipeline can detect it.

**Clause 1 — INTERNAL-AUDIT CLAIM, OPEN UNTIL ARTIFACT ATTACHED (incomplete enumeration).** ``OPEN`` The enumerator `build_expr8_library` is reported by the internal audit to deduplicate by truth table at every node-count step, keeping only the single lowest-cost representative. The DP then composes only from kept representatives. When a function's minimum-node representative is deeper than an alternative realization, composing through the deep representative exceeds the depth bound, and the parent function is never built — even though a shallower, higher-node-count subexpression would have kept both within bounds. A Pareto-complete reference enumerator (retaining the full `(node_count, depth)` frontier per truth table) finds **233 in-bound truth tables missing from the shipped library** (25,535 shipped vs. 25,768 Pareto-complete), of which **213 have shift-realizable in-bound expressions**. `search_exhaustive = True` is therefore false for this family. Public promotion requires the audit artifact, command, and output hash listed in Reproducibility.

**Clause 2 — UNATTACKED IN AUDIT.** The example-filtering loop genuinely checks all supplied examples under the internal audit protocol. `[INTERNAL-AUDIT CLAIM]`

**Clause 3 — MISLEADING.** `[INTERPRETIVE]` Query determinacy (the survivors agree on the query input) is internal consistency, not correctness. The audit's own `verdict()` returns NO-GO when label mismatches occur, proving determinate-but-wrong is a live possibility.

Additionally, membership in the `ast_shift_expr` class is a **cost-tiebreak artifact**: the class is defined by string-matching `shl:1`/`shr:1` on the canonical s-expression, but which spelling wins the tiebreak depends on lexicographic ordering (`"rotl" < "shl"`). Functions with genuine in-bound shift realizations are evicted when a rotation spelling wins. The class is not **quotient-saturated** — it is not closed under the truth-table equivalence the pipeline quotients by.

### 4.3 What the firewall did

Under the reported audit conditions, the authority gate reported `authority_certifiable = 0` for the bit family — and for several others (unit, gravity) where similar defects were found. The 46.67% baseline accuracy was reported as honest diagnostic output, not as a certified result. No row was promoted to `ExactRuleDerived` or `UniqueOutputDerived`.

This is consistent with the firewall discipline, but is not public empirical validation until the audit artifacts are attached. Chronologically, the internal audit records reflect two distinct stages: before adversarial review, unverified flags (including hardcoded search exhaustiveness) passed the inadequate operational checks on asserted inputs; subsequent out-of-band review (CC1) revealed the missing 233 truth tables and lack of an independent evaluator. When evaluated with these corrected inputs, the authority route refused promotion, routing the defect into a residual class.

### 4.4 The counterfactual

A system without the firewall — where evidence can promote itself to authority — would have:

1. Accepted `search_exhaustive = True` at face value (it is a field on solver output, not independently verified).
2. Treated the determinate query output as certified.
3. Shipped a 46.67% accuracy result as "verified."
4. Never detected the 233 missing truth tables, the absent evaluator, or the tiebreak-dependent class membership.

The firewall converts this from an informal assumption to a structural distinction: residual terminalization produces an outcome in the residual summand, which cannot be identified with an authority terminal under constructor disjointness.

### 4.5 The repeated-demotion pattern

The bit family's ast_shift_expr is not an isolated case. The same firewall blocked authority promotion for the unit family and the gravity family, where analogous defects were found (the underlying math was wrong in each case, and the evidence lane correctly classified the defects as unresolved). The pattern is: **the firewall holds precisely where it should — on families where the solver's claims do not survive adversarial review**. `[INTERPRETIVE]` Under the reported audit conditions this is consistent with the separation being operationally load-bearing; it is not a public demonstration of it, since the two load-bearing clause refutations (clauses 1 and 4) remain ``OPEN`` pending the artifacts listed in Reproducibility.

## 5. Honest Scope

This section is the paper's integrity anchor. We state precisely what is proven, what is conditional, and what is irreducible. Every item corresponds to a finding in the adversarial synthesis that attacked this paper's claims (16-agent swarm, `firewall_separation_attack.md`).

### 5.1 What is proven (axiom-free)

Pointwise separation: $\neg\,\mathsf{IsAuth}(\mathrm{residualTerminal}(r))$ — where `IsAuth` is **summand membership**, not Def 2.2's seven guards

Status: `[VERIFIED]`. Lean file (current path): `lean4/ResidualNonCreation.lean`. Theorem: `residual_not_auth`.

Dependent-family emptiness: $(\forall r,\ \mathsf{IsAuth}(\mathrm{residualTerminal}(r))) \to \mathsf{False}$

Status: `[VERIFIED, CONDITIONAL + H-inhab]`. Lean file (current path): same. Theorem: `nat_residual_auth_empty`; **H-inhab**: residual layer inhabited (discharged concretely in-file by `authExtractor_empty` via `residualWitness`).

Descent Authority Lane lane, type-design statement: no `FormalStructure → AuthorityTerminal` under **H-noEv**

Status: `[VERIFIED, CONDITIONAL + H-noEv]` — **vacuous: H-noEv is unsatisfiable** (see §3.6). Lean file (current path): `lean4/` (historical). Theorem: `no_formal_to_authority_when_no_terminalizer`; **H-noEv**: `TerminalizerEvidence → False`, unsatisfiable because the record is freely inhabited.

Obstruction Evidence Lane terminal disjointness at the `exactRepair` boundary: `exactRepair ≠ stabilizedSurvivor`, `≠ openObstruction`, `≠ refusal` (other pairs not proven)

Status: `[VERIFIED]`. Lean file (current path): `lean4/` (historical). Theorem: `terminal_disjoint_*`.

Positive form: an `IsAuth` inhabitant unpacks to a `Sum.inl` witness

Status: `[DEFINITION]`. Lean file (current path): `lean4/ResidualNonCreation.lean`. Theorem: `authority_only_via_evidence`; proved by the identity function (`:= h`) — record unpacking, not an independent structural result.

All five are axiom-free: `#print axioms` reports no axioms for any theorem. **Bundled and verified in `lean4/ResidualNonCreation.lean`** (see Reproducibility for current instructions).

*Note on the Descent Authority Lane lane statement:* this does **not** prove that formal structures cannot promote to authority when terminalizer evidence is constructible — and, because `TerminalizerEvidence` is freely inhabited, its hypothesis can never be discharged, so the lemma is vacuously true and carries **no** firewall force. It is retained as a statement of the *intended shape* of the Descent Authority Lane gate. The load-bearing separation in this paper is the coproduct result in row 1, which is not vacuous. Making the Descent Authority Lane lane non-vacuous is **PL-024-6**.

### 5.2 What is conditional

**5.2.1 — Categorical $\operatorname{Nat}(\Omega_{\Lambda\Omega}, \mathsf{Auth}) = \varnothing$.** `[VERIFIED, CONDITIONAL + hypotheses]`

The categorical form — no natural transformation from the residual-closure functor to the authority functor — rests on the prose reduction of §V.2 (canonical Theorem V.2, L3478-3492): the residual-closure layer carries no descent functor $D$ and no verifier $V$, so any would-be transformation must factor through the dependent family (which is empty by Theorem 3.2). Note the spine states V.2 as `[CONDITIONAL (GTTA-14)]` — "*subject to the co-inhabitation witness clause recorded in GTTA-14, this gives* $\operatorname{Nat}(\Omega_{\Lambda\Omega}, \mathsf{Auth}) = \emptyset$". This paper's Lean kernel discharges **exactly that witness clause** and no more; we additionally require the bridge $U$ below, so the position taken here is strictly more conservative than the spine's. The **naturality-square** portion reduces *conditional on constructing* the forgetful component map $U$ under H3 — the named step **PL-024-1**, not mechanized here: given such $U$, the Lean-proven emptiness of the dependent family forces the domain empty. The gap is the named hypothesis **H3** (no $D$, no $V$) together with that construction, not a missing coherence condition. Dischargeable; primary target for Paper B.

**5.2.2 — Four separately declared Lean authority encodings.** ``OPEN``

The tower carries four separately declared encodings, with no verified common adapter:

- `ResidualClosureLayer.AuthEvidence` = `String × String × Bool` (many inhabitants)
- `QM.AuthorityTerminal.sealed` over `TerminalizerEvidence` = `String × String × Bool` (no declared adapter to `AuthEvidence`)
- `Diagnostic Composition Layer.Terminal.AuthBranch` (nullary constructor — a singleton)
- `Layered Authority Framework.TerminalStatus.ExactAuthority` (nullary constructor — a singleton)

A common four-way type-isomorphism is unverified (the two string/string/bool encodings are isomorphic via record wrapping, and the two singletons are isomorphic to each other, but a uniform adapter across all four is unavailable). The separation holds **per-type** (each local `IsAuth` is proven disjoint from the corresponding residual type). The **cross-type federation** — that each local `IsAuth` factors through §II.2's single $\Sigma$-gate (canonical L1560) — is currently carried in prose, not mechanized. This is an engineering gap, not a mathematical one: the separation theorem holds at each layer independently.

**5.2.3 — MAJOR-3 lossy $\chi$-pentagon.** ``OPEN``

The strict-pullback reindexing core of the $\mathsf{Inv}$ pseudofunctor is discharged by the pullback mapping property (hypothesis **H-pb**, Def 0.2.3.4). The lossy remainder — the **D2 content-carrying 2-cell** for non-pullback transport — has four missing lemmas:

- **L1:** comparison-cell well-definedness (non-identity $\gamma_{u,v}$)
- **L2:** pentagon for content-carrying $\chi$ (Def II.8.1, canonical L1778-1784)
- **L3a/L3b:** unit triangles (canonical L1789)
- **L4:** comparison-cell **naturality** — absent from Def II.8.1 entirely; must be added before it can be discharged

At the existence level, this is irreducible-by-design: un-witnessed transitions are "not arrows of $\mathcal{L}_\Omega$" by definition (canonical L489). At the verification level, L1-L4 are a bounded open follow-on requiring Mathlib's bicategory layer. MAJOR-3 concerns the diagnostic $\mathsf{Inv}$ fibration and is **orthogonal to the firewall** — it touches no arrow into $\mathsf{Auth}$. Paper B territory.

### 5.3 What is irreducible

**C4 — Verifier-soundness.** ``OPEN``

The replay-checker kernel — the component that recomputes $\Pi^\sharp$ and compares replay hashes — must be externally audited. Verifier soundness is an assumption of this development and has not been derived from the listed replay/cochain premises; C4 is **not derivable** from finite-replay determinism + terminalization totality + $d^1 d^0 = 0$ (canonical L1714-1716). It can only be **shrunk** to a small, audited replay-checker kernel whose correctness is the system's irreducible trust root.

The Kaggle case study (§4) illustrates C4 concretely: `search_exhaustive = True` was a field on solver output, not independently recomputed. The forgery was in the verifier *input*; the type-level firewall still held; the laundering was blocked by out-of-band review (the CC1 adversarial audit), **not** by the `IsAuth` guards themselves (which passed on the asserted inputs, such as the hardcoded `search_exhaustive = True`, leaving CC1 to catch the false premise). This is C4 working exactly as theorized: the type system catches category errors (evidence ≠ authority), but the correctness of what counts as evidence is the trust root.

### 5.4 Falsifiability

**Falsifiability line.** The pointwise theorem is falsified by any Lean term inhabiting `IsAuth (residualTerminal r)` for some residual `r`; the categorical theorem is falsified by a valid construction bypassing H3 or by a faithful model of the tower in which residual closure carries an authority-producing route.

This paper's central claim fails if:

- A Lean term of type `IsAuth (residualTerminal r)` can be constructed for any `r : ResidualOutcome`. (This would require a proof of `Sum.inr r = Sum.inl e`, which is `False` by constructor disjointness.)
- The coproduct structure of the terminal type is shown to be an artifact of the modeling choice rather than a faithful representation of the tower's type design. (The coproduct mirrors the §V.2 summand split; a challenge would need to show that §V.2's type assignment is wrong, not just that a different modeling is possible.)

### 5.5 Tower status

**`UNIFIED_CONDITIONAL_STRONG`** — not `PROVED`, not `UNIFIED_EXCEPT_C4`.

`UNIFIED_EXCEPT_C4` would claim C4 is the only remaining gap. Our own evidence refutes this: at least two open items are neither C4 nor realization-side (the categorical Nat=∅ missing lemma and the MAJOR-3 lossy D2 pentagon). The honest status is: the firewall's load-bearing witness is machine-checked, the coherence core is closed, and what remains is a short, named, located list of conditionals — none of which falsifies the spine.

## 6. Related Work and Implications

### 6.1 Related work

**Proof-carrying code (Necula, 1997).** `[STANDARD + citation]` PCC attaches machine-checkable proofs to executable code, explicitly separating an untrusted proof producer from a consumer's small trusted checker. The Layered Authority Framework firewall operates at a complementary level: rather than verifying that code satisfies a specification, the firewall provides a type-level separation preventing residual diagnostics from evaluating as authority terminals. PCC establishes "does this candidate satisfy the specification relative to the checker?"; the firewall establishes that residual terminalization lands strictly in the residual summand.

**Certified compilation (CompCert, CakeML).** `[STANDARD + citation]` Certified compilers carry a proof that compilation preserves semantics. Like PCC, this addresses correctness of a specific transformation, not the meta-question of whether the certification pipeline is self-referential. A certified-compilation pipeline would exhibit the self-authorization failure mode only if the proof-checking or authority-producing step depended on the same unaudited pipeline whose output it certifies; if the proof is checked by an independent trusted kernel, the situation is different. Where the failure mode does arise, the Layered Authority Framework firewall would catch it: the evidence-lane output (compilation diagnostics) cannot type-promote to authority-lane input (correctness certificate).

**Byzantine fault tolerance (Lamport, 1982; Castro & Liskov, 1999).** `[STANDARD + citation]` BFT addresses malicious participants in distributed consensus. The Layered Authority Framework firewall addresses a different adversary: a system that is not malicious but structurally misconfigured — its verification pipeline is circular by design, not by attack. BFT assumes a fault model and sufficient non-faulty replicas; the firewall instead addresses type-level evidence/authority separation inside a verification architecture.

**Self-verification limits (Gödel's second incompleteness; Löb's theorem; MIRI "tiling agents" / Vingean reflection).** `[STANDARD + citation]` *Differs:* these establish that a sufficiently strong system cannot prove its own consistency/soundness; the firewall does not evade this — it *localizes* it as the irreducible trust root C4 (§5.3) and type-isolates everything else. (Yudkowsky & Herreshoff 2013; Fallenstein & Soares 2015)

**AI alignment verification (Christiano et al., 2018; Irving et al., 2018).** `[STANDARD + citation]` AI safety proposals often invoke "debate" or "amplification" to verify AI outputs. These proposals face the self-authorization problem when the debater/amplifier shares a codebase or training distribution with the system being verified. The Layered Authority Framework firewall offers a concrete type-theoretic criterion for when a proposed verification pipeline is genuinely external vs. self-referential.

### 6.2 What is different

`[INTERPRETIVE]` Three properties distinguish the Layered Authority Framework firewall from prior work:

1. **Structural, not policy.** The separation is enforced by constructor disjointness ($\operatorname{im}(\mathsf{inl}) \cap \operatorname{im}(\mathsf{inr}) = \varnothing$), not by access-control lists or runtime flags. Residual terminalization cannot evaluate to an authority certificate.
2. **Machine-checked.** The pointwise form is proven in a small axiom-free Lean 4 kernel (bundled in `lean4/ResidualNonCreation.lean`; §3.3). The proof is auditable, replayable, and carries no hidden dependencies.
3. **Honest about its trust root.** The paper explicitly names C4 (verifier-soundness) as an irreducible axiom. No finite system escapes this; we disclose it rather than hiding it behind a stronger claim.

### 6.3 Implications

`[INTERPRETIVE]` Any AI system that can modify its own verification pipeline — retrain its reward model, update its evaluation rubric, adjust its confidence thresholds — should expose a structural separation between evidence production and authority production, or else state why an equivalent anti-self-authorization mechanism is present. The Layered Authority Framework tower provides one concrete realization: the evidence lane detects and classifies, the authority lane certifies, and the types prevent cross-contamination.

The core separation kernel is bundled directly in this deposit under `lean4/ResidualNonCreation.lean` (with historical development in `GTTA14_ResidualNonCreation.lean`). The categorical extension — formalizing the natural-transformation emptiness and the MAJOR-3 full discharge — is an open research target (Paper B).

References

- Necula, G. C. (1997). *Proof-Carrying Code*. POPL '97, 106–119.
- Leroy, X. (2009). *Formal verification of a realistic compiler* (CompCert). Communications of the ACM, 52(7), 107–115.
- Kumar, R., Myreen, M. O., Norrish, M., & Owens, S. (2014). *CakeML: A Verified Implementation of ML*. POPL '14, 179–191.
- Lamport, L., Shostak, R., & Pease, M. (1982). *The Byzantine Generals Problem*. ACM TOPLAS, 4(3), 382–401.
- Castro, M., & Liskov, B. (1999). *Practical Byzantine Fault Tolerance*. OSDI '99.
- Irving, G., Christiano, P., & Amodei, D. (2018). *AI Safety via Debate*. arXiv:1805.00899.
- Christiano, P., Shlegeris, B., & Amodei, D. (2018). *Supervising Strong Learners by Amplifying Weak Experts* (iterated amplification). arXiv:1810.08575.
- Yudkowsky, E., & Herreshoff, M. (2013). *Tiling Agents for Self-Modifying AI, and the Löbian Obstacle*. MIRI.
- Fallenstein, B., & Soares, N. (2015). *Vingean Reflection: Reliable Reasoning for Self-Improving Agents*. MIRI Technical Report.

Notation

| Symbol | Definition | First use |
|---|---|---|
| $C^1$ | Space of 1-cochains (defect measurements) | §2.1 |
| $d^0$ | 0-coboundary operator (repair) | §2.1 |
| $Q^1 = C^1 / \mathrm{im}\,d^0$ | Repair quotient (obstructions modulo exact repairs) | §2.1 |
| $H^1 = \ker d^1 / \mathrm{im}\,d^0$ | First cohomology (non-repairable obstruction cycles) | §2.1 |
| $d^1$ | 1-coboundary operator (closure) | §2.1 |
| $\Pi^\sharp$ | Terminalizer (authority) | §2.1 |
| $\mathbb{T}$ | Global terminal type: $\mathbb{T}_{\mathsf{auth}} \oplus (\mathbb{T}_{\mathrm{res}} + \mathbb{F}_{\mathrm{res}})$ | §3.1 |
| $\mathsf{IsAuth}(t)$ | Authority predicate: $\exists\,e,\ t = \mathsf{inl}\,e$ | §3.1 |
| $\mathrm{residualTerminal}(r)$ | $\mathsf{inr}\,r$ (maps residuals into the disjoint summand) | §3.1 |
| $\operatorname{Nat}(F, G)$ | Set of natural transformations $F \Rightarrow G$ | §3.6 |
| $\Omega_{\Lambda\Omega}$ | Residual-closure layer (Residual Closure Layer, layer 6) | §2.3 |
| $\mathsf{Auth}$ | Authority functor / $\Sigma$-record (§II.2) | §2.4 |
| $[q] \in Q^1 \not\Rightarrow \mathsf{Auth}$ | The Separation Theorem (evidence ≠ authority) | §1.3 |

Claim Ledger

Per the paper hygiene standard, every substantive claim is typed with the fixed tags `[DEFINITION]`, `[VERIFIED]`, `[PROVEN, CONDITIONAL + H1...Hn]`, `[STANDARD + citation]`, `[MECHANIZED-PARTIAL]`, `[WORKED EXAMPLE]`, `[IMPLEMENTATION CONTRACT]`, `[SCOPE FENCE]`, `[CONJECTURE]`, `[INTERPRETIVE]`, or ``OPEN``. A standalone companion ledger is also provided in `authority_firewall_claim_ledger.md`.

| Claim | Type | Location |
|---|---|---|
| Five primitives compress the tower | `[VERIFIED, CONDITIONAL + hypotheses]` | Theorem 0.1, §2.1; imported from the versioned canonical spine |
| Five primitives and Authority Σ-record | `[DEFINITION]` | Definition 2.1, §2.1; Definition 2.2, §2.4 |
| Authority type / `IsAuth` / descent-packet data are **Descent Authority Lane-owned and imported**; the non-promotion rule is this paper's Layered Authority Framework contribution | `[SCOPE FENCE]` | Definition 2.2, §2.4; Finite Obstruction Calculus/Layered Authority Framework Compliance Note |
| Pointwise separation: $\neg\,\mathsf{IsAuth}(\mathrm{residualTerminal}(r))$, at the **zero-guard** `IsAuth` scope | `[VERIFIED]` | Theorem 3.1, §3.2 |
| Mechanized `IsAuth` carries **none** of Def 2.2's seven guards; `AuthEvidence` is freely inhabited | `[SCOPE FENCE]` | §2.4 guard-scope firewall; PL-024-7 |
| ContractAuthority / VerifierScopedAuthority in scope; **SemanticAuthority NOT AVAILABLE** (no semantic adapter declared) | `[SCOPE FENCE]` | §2.5 |
| Dependent-family emptiness | `[VERIFIED, CONDITIONAL + H-inhab]` | Theorem 3.2, §3.2; H-inhab: residual layer inhabited |
| Descent Authority Lane-lane non-promotion under H-noEv — **vacuous, H-noEv unsatisfiable** | `[VERIFIED, CONDITIONAL + H-noEv]` | §3.6 vacuity disclosure; §5.1; PL-024-6 |
| Obstruction Evidence Lane terminal disjointness at the `exactRepair` boundary (other pairs unproven); `refusal`/NoRule is a fourth **routing** terminal, not a fourth cohomology class | `[VERIFIED]` | §3.6; §2.2 |
| `classify_unique` is trivial single-valuedness of a function, not substantive classification uniqueness | `[DEFINITION]` | §3.6 |
| `authority_only_via_evidence` is the identity function (`:= h`) — record unpacking | `[DEFINITION]` | §5.1 |
| Worked `q42` replay | `[WORKED EXAMPLE]` | §3.5 |
| Bundled Lean kernel in `lean4/ResidualNonCreation.lean` | `[IMPLEMENTATION CONTRACT]` | Reproducibility |
| Clause 4 refuted (no independent evaluator) | ``OPEN`` | §4.2; internal audit claim pending public artifact |
| Clause 1 refuted (233 missing truth tables) | ``OPEN`` | §4.2; internal audit claim pending public artifact |
| Clause 2 unattacked in audit | `[INTERNAL-AUDIT CLAIM]` | §4.2 |
| Clause 3 (determinacy ≠ correctness) | `[INTERPRETIVE]` | §4.2 |
| Categorical $\operatorname{Nat} = \varnothing$ | `[VERIFIED, CONDITIONAL + hypotheses]` | §5.2.1; hypotheses H3 and dependent-family-to-Nat bridge |
| Four-type authority federation | ``OPEN`` | §5.2.2 |
| MAJOR-3 D2 content-carrying 2-cell | ``OPEN`` | §5.2.3 |
| C4 verifier-soundness | ``OPEN`` | §5.3 |
| Related-work positioning | `[STANDARD + citation]` | §6.1 |
| Firewall blocks self-authorization in practice | `[INTERPRETIVE]` | §4.3; artifact-dependent |
| Any autonomous AI needs structural firewall | `[INTERPRETIVE]` | §6.3 |

**Definition audit.** The five primitives, the Authority Σ-record, `IsAuth`, and `residualTerminal` are definitions. The theorem-level claims begin only when the paper establishes disjointness or derives an uninhabited family from those definitions.

Reproducibility

**Lean — Bundled kernel verification:**

The primary mathematical kernel is bundled directly within this package at `lean4/ResidualNonCreation.lean`:

- **Source:** `lean4/ResidualNonCreation.lean` (108 lines, pure Lean 4, no Mathlib required).
- **Command:**

  ``​`bash
  lean lean4/ResidualNonCreation.lean
  ``​`

- **Axiom report:** `#print axioms` is executed in-file for `residual_not_auth`, `nat_residual_auth_empty`, `authority_only_via_evidence`, and `authExtractor_empty`. Each prints:
  `'OmegaCore.ResidualClosureLayer.<theorem>' does not depend on any axioms`.
- **Scope reminder:** an axiom-free green build certifies only the exact statements listed in §5.1 at the strength stated there — in particular the zero-guard reading of `IsAuth` (§2.4). It does not discharge PL-024-1 … PL-024-8.

**Python reference implementation & tests:**

- **Tests (11 passed):**
  ``​`bash
  py -3.12 -m pytest code/tests/test_authority_firewall.py
  ``​`
- **Deposit verification:**
  ``​`bash
  py -3.12 verify_deposit.py --test code/tests/test_authority_firewall.py
  ``​`

**Kaggle CC1 (internal audit — pending public reproducibility; tracked as PL-024-4):** The §4 negative instance is an internal-audit claim. The following public artifacts are required before it carries empirical status and are **not yet attached**:

- **Commit:** *(pending)*
- **Command:** *(pending)*
- **Missing-table report hash:** *(pending)*
- **Baseline-score report hash:** *(pending)*

**Audit Companions:**

- The Omega Sweeper structure-sweep synthesis: `omega_engine/research/omega_sweeper/04_model_runs/run_024_authority_firewall/final_synthesis.md`.
- The 16-agent adversarial synthesis: `omega_engine/.product_development/initial_planning_docs/firewall_separation_attack.md`.

Finite Obstruction Calculus / Layered Authority Framework Compliance Note

**Role:** Layered Authority Framework-side authority **non-promotion** paper. It states and mechanizes (pointwise) the rule that the Obstruction Evidence Lane evidence lane cannot reach the Descent Authority Lane authority summand. It is a constraint *on* authority, not a source of it.  
**Degree:** Finite, degree-1 obstruction regime. $C^0 \xrightarrow{d^0} C^1 \xrightarrow{d^1} C^2$; $Q^1 := C^1/\operatorname{im} d^0$; $H^1 = \ker d^1/\operatorname{im} d^0$. Separation is proven at the **pointwise type level** (terminal-type discipline), not the categorical level.  
**Obstruction regime / Finite Obstruction Calculus data:** $\mathrm{ObstructionRegime}(k{=}1)$; cochains $C^0, C^1, C^2$; differentials $d^0, d^1$; $d^1 \circ d^0 = 0$ is a **declared/imported axiom** (canonical L1714-1716), not re-proven here. ZeroRel / local sameness: exactness at $C^1$ iff $H^1 = 0$ (the exact-repair case $\operatorname{im} d^0 = \ker d^1$). Gauge/observer: repair = adjustment by a 0-cochain ($\operatorname{im} d^0$); no observer norm is declared in this paper. **Lift policy: no lift is claimed or licensed here.** **Terminal policy:** $\mathbb{T} = \mathbb{T}_{\mathsf{auth}} \oplus (\mathbb{T}_{\mathrm{res}} + \mathbb{F}_{\mathrm{res}})$, with `refusal`/NoRule as a fourth **routing** terminal (the cohomological classification is three-way).  
**Consumes:** Theorem 0.1 (compression) — imported, conditional; the canonical §II.2 Authority Σ-record and seven-guard $\mathsf{IsAuth}_S$ — **Descent Authority Lane-owned, imported**; §V.2's residual-closure bullets; hypothesis H3 (no descent functor $D$, no verifier $V$ on residual closure).  
**Produces:** Theorem 3.1 (pointwise coproduct separation) — mechanized, axiom-free; Theorem 3.2 (dependent-family emptiness) under H-inhab; Theorem 3.3 (operational seven-guard factorization `is_auth_s_factors_through_is_auth`); Theorem 3.4 (typed component bridge mutual exclusion and obstruction defect refusal); the Layered Authority Framework non-promotion rule $[q] \in Q^1 \not\Rightarrow \mathsf{Auth}$ at the terminal-type-discipline scope.  
**Does not produce:** SemanticAuthority (no semantic adapter declared); a mechanized categorical $\operatorname{Nat}(\Omega_{\Lambda\Omega},\mathsf{Auth}) = \varnothing$; a discharge of C4; public empirical validation; the four-type authority federation; any lift licence.  
**Authority status:** **Authority-bearing paper — "Authority: none" does not apply.** Scoped per §2.5: **ContractAuthority** and **VerifierScopedAuthority** are in scope; **SemanticAuthority is NOT AVAILABLE**. This paper mints no authority; it constrains the routes by which authority may be claimed. Any authority-bearing use of this firewall requires a Descent Authority Lane/Layered Authority Framework descent packet carrying `SpecificationIdentity`, `DetectorAdequacy`, `ExhaustionWitness`, `EvidenceCeiling`, `ReplayWitness`, `Terminalizer`, and an `IsAuth` guard — of which this paper mechanizes the structural `IsAuth`, the operational seven-guard $\mathsf{IsAuth}_S$, and the typed component bridge in `lean4/ResidualNonCreation.lean`; **`SpecificationIdentity`, `DetectorAdequacy`, and `EvidenceCeiling` are declared here as required and are NOT supplied** (PL-024-8).  
**Declared imports:** compression Theorem 0.1; canonical §II.2 Authority record + $\mathsf{IsAuth}_S$; §V.2 prose reduction; H3; H-pb (pullback mapping property, Def 0.2.3.4).  
**OracleNeeded / Q-gated items:** PL-024-1 (categorical natural transformation from the typed component bridge under H3); the Layer-5 "continuum finite-shadow" ($\Omega_\kappa$, Finite-Shadow Approximation) is **named in the architecture but not constructed at this paper's declared finite degree — Q-gated**, and nothing here depends on it; MAJOR-3 L1-L4 ($\chi$-pentagon, unit triangles, comparison-cell naturality), which additionally need Mathlib's bicategory layer.  
**Layered Authority Framework boundary:** **Descent Authority Lane** owns the Authority type, `IsAuth`, and descent-packet data. **Layered Authority Framework** owns the governance capstone, terminalization discipline, and the authority non-promotion rules — this paper's contribution sits here. **Finite Obstruction Calculus/Obstruction Evidence Lane** diagnoses, classifies, and routes obstruction packets and **mints no authority**. Tower layer labels (1-6) are role/routing indices, **not ontological levels**.  
**Mechanization status:** `[MECHANIZED-PARTIAL]`. Mechanized and re-verified axiom-free: `residual_not_auth`, `nat_residual_auth_empty`, `authExtractor_empty`, `is_auth_s_factors_through_is_auth`, `guarded_evidence_satisfies_is_auth_s`, `diagnostic_not_guarded_auth`, `diagnostic_not_auth_s`, `bridge_mutual_exclusion`, `bridge_diagnostic_carries_no_authority`, `obstruction_cannot_pass_truthful_guards`, `cochain_bridge_obstruction_disjoint`, `cochain_bridge_obstruction_not_auth_s`, `no_formal_to_authority_when_no_terminalizer` (**vacuous — see §3.6**), `terminal_disjoint_*`, `classify_unique` (trivial), `authority_only_via_evidence` (identity function). Not mechanized: the full categorical natural transformation, the federation, C4.  
**Remaining open obligations:** PL-024-1 (categorical natural transformation under H3); PL-024-2 (four-type federation through one §II.2 Σ-gate); PL-024-3 (MAJOR-3 L1-L4); PL-024-4 (public Kaggle artifacts); PL-024-5 (C4 replay-checker audit contract); PL-024-6 (non-vacuous Descent Authority Lane lane); PL-024-7 (RESOLVED: mechanized in `lean4/ResidualNonCreation.lean`); PL-024-8 (`SpecificationIdentity` / `DetectorAdequacy` / `EvidenceCeiling` for authority-bearing use).  

**Formalization-status firewall.** Any Lean, Rust, or replay artifact cited here supports only the exact finite statement it mechanizes. It does not automatically discharge PL-Finite Obstruction Calculus, Q, continuum, physical-realization, or Layered Authority Framework authority obligations. A status upgrade requires an explicit theorem-ledger mapping, hypotheses check, build receipt, axiom/sorry audit, and adversary acceptance. Concretely for this paper: the green, axiom-free build certifies `inr ≠ inl`, the seven operational guards factorization, and the typed component bridge inside a declared terminal-type discipline — it certifies **no** naturality, **no** verifier soundness, and **no** empirical claim.

**Detector adequacy warning.** A replayable detector/profile is not automatically adequate for a claim. A collapsing detector can make every profile exact. Any authority-bearing Layered Authority Framework use requires a `DetectorAdequacy` certificate naming the protected distinctions, adversarial cases, and known blind spots for the declared claim scope. **This paper supplies no such certificate**, and §4 is the cautionary instance: before adversarial review, unverified flags passed the inadequate operational checks; replay alone did not detect the missing truth tables. Detector adequacy is therefore prior to, and not implied by, replayability (PL-024-8).

What This Paper Does NOT Claim

> **Best framing:** This paper is a finite type-theoretic firewall showing that residual evidence cannot inhabit the authority terminal summand.

It is **NOT**:

- **A complete proof of the Layered Authority Framework tower.** The tower status is `UNIFIED_CONDITIONAL_STRONG` (§5.5).
- **A complete AI-safety theorem.** Structural separation alone does not suffice; C4 (§5.3) is irreducible and out-of-band auditing remains necessary.
- **A complete categorical theorem.** It does NOT claim the categorical $\operatorname{Nat}(\Omega_{\Lambda\Omega}, \mathsf{Auth}) = \varnothing$ is mechanized. That is a named open conditional (§5.2.1).
- **A public empirical Kaggle validation.** The Kaggle case is currently an internal-audit illustration pending public reproducibility artifacts (§4).
- **A claim of SemanticAuthority.** No semantic adapter is declared, so nothing here licenses "the answer is true." The reachable scopes are ContractAuthority and VerifierScopedAuthority (§2.5).
- **A claim that operational guards replace external verifier soundness.** The mechanized $\mathsf{IsAuth}_S$ formalizes the operational guards; soundness relative to external ground truth remains the C4 trust root (§5.3).
- **A Descent Authority Lane firewall theorem.** The Descent Authority Lane-lane lemma is vacuous — its hypothesis is unsatisfiable for the record type it quantifies over (§3.6) — and is retained only as a type-design statement.

Additional non-claims:

- It does NOT claim the Kaggle result is "good." The 46.67% baseline is honest, not impressive. The paper's value is the *theorem*, not the score.
- It does NOT introduce or rely on motivic structures or the Langlands program. The Lean-proven pointwise theorem uses only type-theoretic coproduct disjointness; higher-categorical and homological language is used only in the scoped Layered Authority Framework background and conditional extensions.

Revision Notes

**Version Note: v2.1.0 (2026-10-08).** Standardized academic release incorporating publication review remediations:
- Bundled self-contained Lean 4 proof in `lean4/ResidualNonCreation.lean` under exact `OmegaCore.ResidualClosureLayer` namespace.
- Enforced strict runtime payload, tag, and exact boolean guard contracts in `code/mod_authority_firewall_core.py` with 10 passing unit tests covering all reproduced review edge cases.
- Deflated constructor disjointness claims to eliminate self-authorization overreach, clarifying that coproduct disjointness prevents identifying an existing residual terminal with an authority certificate.
- Reconciled audit narrative into explicit pre-review and post-review stages; downgraded Clause 2 to internal audit claim.
- Aligned mathematical terminology: repair quotient $Q^1$ vs first cohomology $H^1$, injection image intersection $\operatorname{im}(\mathsf{inl}) \cap \operatorname{im}(\mathsf{inr}) = \varnothing$.
- Corrected architecture diagram routing for Layer 6.
- Aligned code license to PolyForm Noncommercial 1.0.0 and removed pending DOI placeholder.

**Version Note: v2.0.1 (2026-10-07).** Release verification tooling alignment.  
**Version Note: v2.0.0 (2026-10-07).** Initial publication-grade monograph promotion.  
**Version Note: v1 Pre-Print / v0.1 Pre-Print (June 2026).** Historical pre-print drafts.

> **Pedagogical Crosswalk Notice:** Streamlined pedagogical exposition for this kernel is provided under [`100_mathematical_foundations/`](../100_mathematical_foundations/). This monograph remains the primary mathematical home.


Claim-ID body index (packaging)

| ID | Home |
|---|---|
| `AF-01` | sibling `authority_firewall_claim_ledger.md` |
| `AF-02` | sibling `authority_firewall_claim_ledger.md` |
| `AF-03` | sibling `authority_firewall_claim_ledger.md` |
| `AF-04` | sibling `authority_firewall_claim_ledger.md` |
| `AF-05` | sibling `authority_firewall_claim_ledger.md` |
| `AF-06` | sibling `authority_firewall_claim_ledger.md` |
| `AF-07` | sibling `authority_firewall_claim_ledger.md` |
| `AF-08` | sibling `authority_firewall_claim_ledger.md` |
| `AF-09` | sibling `authority_firewall_claim_ledger.md` |
| `AF-20` | sibling `authority_firewall_claim_ledger.md` |
| `AF-21` | sibling `authority_firewall_claim_ledger.md` |
| `AF-22` | sibling `authority_firewall_claim_ledger.md` |
| `AF-23` | sibling `authority_firewall_claim_ledger.md` |
| `AF-24` | sibling `authority_firewall_claim_ledger.md` |
| `AF-10` | sibling `authority_firewall_claim_ledger.md` |
| `AF-11` | sibling `authority_firewall_claim_ledger.md` |
| `AF-12` | sibling `authority_firewall_claim_ledger.md` |
| `AF-13` | sibling `authority_firewall_claim_ledger.md` |
| `AF-14` | sibling `authority_firewall_claim_ledger.md` |
| `AF-15` | sibling `authority_firewall_claim_ledger.md` |
| `AF-16` | sibling `authority_firewall_claim_ledger.md` |
| `AF-17` | sibling `authority_firewall_claim_ledger.md` |
| `AF-18` | sibling `authority_firewall_claim_ledger.md` |
| `AF-19` | sibling `authority_firewall_claim_ledger.md` |
| `IsAuth` | sibling `authority_firewall_claim_ledger.md` |
| `residualTerminal` | sibling `authority_firewall_claim_ledger.md` |
| `authority_only_via_evidence` | sibling `authority_firewall_claim_ledger.md` |
| `PL-024-1` | sibling `authority_firewall_claim_ledger.md` |
| `PL-024-2` | sibling `authority_firewall_claim_ledger.md` |
| `PL-024-3` | sibling `authority_firewall_claim_ledger.md` |
| `PL-024-4` | sibling `authority_firewall_claim_ledger.md` |
| `PL-024-5` | sibling `authority_firewall_claim_ledger.md` |
| `PL-024-6` | sibling `authority_firewall_claim_ledger.md` |
| `PL-024-7` | sibling `authority_firewall_claim_ledger.md` |
| `PL-024-8` | sibling `authority_firewall_claim_ledger.md` |
| `PL-024-9` | sibling `authority_firewall_claim_ledger.md` |


```

## `atlas/archive/070_pea/160_the_authority_firewall_a_machine_checked_separation_of_evidence_from_authority_in_finite_systems/authority_firewall_monograph.tex`

- original: `atlas/archive/070_pea/160_the_authority_firewall_a_machine_checked_separation_of_evidence_from_authority_in_finite_systems/authority_firewall_monograph.tex`
- sha256: `51c7bde1a647544f827eb8e87eac2c03d95d603fc0de7393a78088cba5a9733e`
- words: 10443

```tex
% manuscript-sha256: 39dc21a60264b525296d1ff3485205524d6fc3b556451b424ad2b15d0042d59f
% spine-sha256: 4793bca876a41b42fe26aa5e563da48d7cc157ea5e0acdf329bd13249f705350
% Options for packages loaded elsewhere
\PassOptionsToPackage{unicode}{hyperref}
\PassOptionsToPackage{hyphens}{url}
\documentclass[
  10pt,
]{article}
\usepackage{xcolor}
\usepackage[margin=1in]{geometry}
\usepackage{amsmath,amssymb}
\setcounter{secnumdepth}{-\maxdimen} % remove section numbering
\usepackage{iftex}
\ifPDFTeX
  \usepackage[T1]{fontenc}
  \usepackage[utf8]{inputenc}
  \usepackage{textcomp} % provide euro and other symbols
\else % if luatex or xetex
  \usepackage{unicode-math} % this also loads fontspec
  \defaultfontfeatures{Scale=MatchLowercase}
  \defaultfontfeatures[\rmfamily]{Ligatures=TeX,Scale=1}
\fi
\usepackage{lmodern}
\ifPDFTeX\else
  % xetex/luatex font selection
\fi
% Use upquote if available, for straight quotes in verbatim environments
\IfFileExists{upquote.sty}{\usepackage{upquote}}{}
\IfFileExists{microtype.sty}{% use microtype if available
  \usepackage[]{microtype}
  \UseMicrotypeSet[protrusion]{basicmath} % disable protrusion for tt fonts
}{}
\makeatletter
\@ifundefined{KOMAClassName}{% if non-KOMA class
  \IfFileExists{parskip.sty}{%
    \usepackage{parskip}
  }{% else
    \setlength{\parindent}{0pt}
    \setlength{\parskip}{6pt plus 2pt minus 1pt}}
}{% if KOMA class
  \KOMAoptions{parskip=half}}
\makeatother
\usepackage{color}
\usepackage{fancyvrb}
\newcommand{\VerbBar}{|}
\newcommand{\VERB}{\Verb[commandchars=\\\{\}]}
\DefineVerbatimEnvironment{Highlighting}{Verbatim}{commandchars=\\\{\}}
% Add ',fontsize=\small' for more characters per line
\newenvironment{Shaded}{}{}
\newcommand{\AlertTok}[1]{\textcolor[rgb]{1.00,0.00,0.00}{\textbf{#1}}}
\newcommand{\AnnotationTok}[1]{\textcolor[rgb]{0.38,0.63,0.69}{\textbf{\textit{#1}}}}
\newcommand{\AttributeTok}[1]{\textcolor[rgb]{0.49,0.56,0.16}{#1}}
\newcommand{\BaseNTok}[1]{\textcolor[rgb]{0.25,0.63,0.44}{#1}}
\newcommand{\BuiltInTok}[1]{\textcolor[rgb]{0.00,0.50,0.00}{#1}}
\newcommand{\CharTok}[1]{\textcolor[rgb]{0.25,0.44,0.63}{#1}}
\newcommand{\CommentTok}[1]{\textcolor[rgb]{0.38,0.63,0.69}{\textit{#1}}}
\newcommand{\CommentVarTok}[1]{\textcolor[rgb]{0.38,0.63,0.69}{\textbf{\textit{#1}}}}
\newcommand{\ConstantTok}[1]{\textcolor[rgb]{0.53,0.00,0.00}{#1}}
\newcommand{\ControlFlowTok}[1]{\textcolor[rgb]{0.00,0.44,0.13}{\textbf{#1}}}
\newcommand{\DataTypeTok}[1]{\textcolor[rgb]{0.56,0.13,0.00}{#1}}
\newcommand{\DecValTok}[1]{\textcolor[rgb]{0.25,0.63,0.44}{#1}}
\newcommand{\DocumentationTok}[1]{\textcolor[rgb]{0.73,0.13,0.13}{\textit{#1}}}
\newcommand{\ErrorTok}[1]{\textcolor[rgb]{1.00,0.00,0.00}{\textbf{#1}}}
\newcommand{\ExtensionTok}[1]{#1}
\newcommand{\FloatTok}[1]{\textcolor[rgb]{0.25,0.63,0.44}{#1}}
\newcommand{\FunctionTok}[1]{\textcolor[rgb]{0.02,0.16,0.49}{#1}}
\newcommand{\ImportTok}[1]{\textcolor[rgb]{0.00,0.50,0.00}{\textbf{#1}}}
\newcommand{\InformationTok}[1]{\textcolor[rgb]{0.38,0.63,0.69}{\textbf{\textit{#1}}}}
\newcommand{\KeywordTok}[1]{\textcolor[rgb]{0.00,0.44,0.13}{\textbf{#1}}}
\newcommand{\NormalTok}[1]{#1}
\newcommand{\OperatorTok}[1]{\textcolor[rgb]{0.40,0.40,0.40}{#1}}
\newcommand{\OtherTok}[1]{\textcolor[rgb]{0.00,0.44,0.13}{#1}}
\newcommand{\PreprocessorTok}[1]{\textcolor[rgb]{0.74,0.48,0.00}{#1}}
\newcommand{\RegionMarkerTok}[1]{#1}
\newcommand{\SpecialCharTok}[1]{\textcolor[rgb]{0.25,0.44,0.63}{#1}}
\newcommand{\SpecialStringTok}[1]{\textcolor[rgb]{0.73,0.40,0.53}{#1}}
\newcommand{\StringTok}[1]{\textcolor[rgb]{0.25,0.44,0.63}{#1}}
\newcommand{\VariableTok}[1]{\textcolor[rgb]{0.10,0.09,0.49}{#1}}
\newcommand{\VerbatimStringTok}[1]{\textcolor[rgb]{0.25,0.44,0.63}{#1}}
\newcommand{\WarningTok}[1]{\textcolor[rgb]{0.38,0.63,0.69}{\textbf{\textit{#1}}}}
\usepackage{longtable,booktabs,array}
\usepackage{calc} % for calculating minipage widths
% Correct order of tables after \paragraph or \subparagraph
\usepackage{etoolbox}
\makeatletter
\patchcmd\longtable{\par}{\if@noskipsec\mbox{}\fi\par}{}{}
\makeatother
% Allow footnotes in longtable head/foot
\IfFileExists{footnotehyper.sty}{\usepackage{footnotehyper}}{\usepackage{footnote}}
\makesavenoteenv{longtable}
\setlength{\emergencystretch}{3em} % prevent overfull lines
\providecommand{\tightlist}{%
  \setlength{\itemsep}{0pt}\setlength{\parskip}{0pt}}
% Academic LaTeX preamble for representation abundance is not physical authority.
%
% Typesetting is not evidence for any claim.
% Uses XeLaTeX for comprehensive Unicode and math font support.

\usepackage{fontspec}
\usepackage{unicode-math}
\setmainfont{Times New Roman}
\setmonofont{Cascadia Mono}[Scale=0.80]
\setmathfont{Latin Modern Math}
\usepackage{newunicodechar}
\newunicodechar{⊕}{\ensuremath{\oplus}}
\newunicodechar{⟨}{\ensuremath{\langle}}
\newunicodechar{⟩}{\ensuremath{\rangle}}
\newunicodechar{∧}{\ensuremath{\wedge}}
\newunicodechar{⊔}{\ensuremath{\sqcup}}

\usepackage{amsmath,amssymb,amsthm}
\usepackage[margin=1in]{geometry}
\usepackage{longtable,booktabs,array}
\usepackage{microtype}
\usepackage{enumitem}
\setlist{nosep,leftmargin=1.4em}

\usepackage[dvipsnames]{xcolor}
\usepackage[colorlinks=true,linkcolor=RoyalBlue,urlcolor=RoyalBlue,
            citecolor=RoyalBlue,breaklinks=true]{hyperref}
\usepackage{fvextra}
\usepackage{framed}
\fvset{breaklines=true,breakanywhere=true,fontsize=\small}
\RecustomVerbatimEnvironment{verbatim}{Verbatim}{breaklines=true,breakanywhere=true,fontsize=\small}

\AtBeginEnvironment{longtable}{\small}
\setlength{\tabcolsep}{4pt}
\renewcommand{\arraystretch}{1.15}

\providecommand{\tightlist}{%
  \setlength{\itemsep}{0pt}\setlength{\parskip}{0pt}}

\definecolor{quoterule}{gray}{0.75}
\renewenvironment{quote}
  {\begin{leftbar}\small}
  {\end{leftbar}}

\usepackage[htt]{hyphenat}
\usepackage{xurl}
\emergencystretch=3em
\sloppy
\hfuzz=0pt
\vfuzz=0pt
\hbadness=10000
\vbadness=10000

% Preserve Unicode symbols in prose and verbatim code with a local font fallback.
\newfontfamily\paperSymbolFont{Cambria Math}
\newXeTeXintercharclass\paperSymbolClass
\XeTeXcharclass"21CF=\paperSymbolClass
\XeTeXcharclass"2200=\paperSymbolClass
\XeTeXcharclass"2203=\paperSymbolClass
\XeTeXcharclass"2208=\paperSymbolClass
\XeTeXcharclass"2227=\paperSymbolClass
\XeTeXcharclass"2205=\paperSymbolClass
\XeTeXcharclass"2295=\paperSymbolClass
\XeTeXcharclass"2294=\paperSymbolClass
\XeTeXcharclass"27E8=\paperSymbolClass
\XeTeXcharclass"27E9=\paperSymbolClass
\XeTeXcharclass"1D53D=\paperSymbolClass
\XeTeXcharclass"1D54B=\paperSymbolClass
\XeTeXinterchartoks 0 \paperSymbolClass={\begingroup\paperSymbolFont}
\XeTeXinterchartoks \paperSymbolClass 0={\endgroup}
\XeTeXinterchartoks 4095 \paperSymbolClass={\begingroup\paperSymbolFont}
\XeTeXinterchartoks \paperSymbolClass 4095={\endgroup}
\XeTeXinterchartokenstate=1

% Long code identifiers in narrow table cells may break without changing tokens.
\DeclareRobustCommand{\texttt}[1]{{\paperSymbolFont\nolinkurl{#1}}}

\usepackage{bookmark}
\IfFileExists{xurl.sty}{\usepackage{xurl}}{} % add URL line breaks if available
\urlstyle{same}
\hypersetup{
  hidelinks,
  pdfcreator={LaTeX via pandoc}}

\author{}
\date{}

\begin{document}

\begin{center}
{\LARGE\bfseries The Authority Firewall: A Machine-Checked Separation of Evidence from
Authority in Finite Systems\par}
Jeremy H. Carroll\par
2026-10-23\par
Version 2.1.1\par
\end{center}

\subsection{Abstract}\label{abstract}

\textbf{In one line:} a finite verifier's certificate type splits as a coproduct \protect\hypertarget{math-E0001-0001}{}{\(\mathbb{T}=\mathbb{T}_{\mathsf{auth}}\oplus(\mathbb{T}_{\mathrm{res}}+\mathbb{F}_{\mathrm{res}})\)} --- authority terminals in one summand, all residual/defect outcomes in the other --- and we prove, axiom-free in Lean 4, that no residual outcome inhabits the authority summand (\protect\hypertarget{math-E0002-0002}{}{\(\operatorname{im}(\operatorname{inl}) \cap \operatorname{im}(\operatorname{inr}) = \varnothing\)}); hence, within this terminal-type discipline, residual evidence cannot directly be read as an authority terminal.

We demonstrate that in a finite verification system built on a two-lane architecture --- one lane for obstruction evidence (Obstruction Evidence Lane), one for authority (Descent Authority Lane) --- the evidence lane and the authority lane are \textbf{structurally disjoint}: a residual outcome classified by the evidence lane lands in the residual summand through the residual terminalizer and cannot be evaluated as an authority terminal. The pointwise form of this Separation Theorem is \textbf{proven axiom-free in Lean 4} (bundled directly in \texttt{lean4/ResidualNonCreation.lean} --- pure Lean 4 kernel without custom axioms; \texttt{\#print\ axioms} reports none). The proof does not depend on finiteness or cochain operations; it operates as a general coproduct lemma over declared payload types applied to a finite verification architecture. The categorical form (\protect\hypertarget{math-E0003-0003}{}{\(\operatorname{Nat}(\Omega_{\Lambda\Omega}, \mathsf{Auth}) = \varnothing\)}) is a \textbf{named open conditional} on a prose reduction. We illustrate the firewall on an internal Kaggle solver audit whose authority gate reported no promotion; the audit artifacts required for public empirical status are listed in Reproducibility. The paper discloses every open item: what is machine-checked, what rests on prose, and what remains an external trust assumption.

\textbf{Claim type:} \texttt{{[}VERIFIED{]}} at the pointwise/type-design level; \texttt{{[}VERIFIED,\ CONDITIONAL\ +\ hypotheses{]}} at the categorical level, with hypotheses H3 (no descent functor, no verifier on residual closure) and the dependent-family-to-natural-transformation bridge. See §5 for the complete honest-scope ledger.

Why a Researcher Should Care

\texttt{{[}INTERPRETIVE{]}} Many finite verification and AI-evaluation systems quietly conflate ``this candidate survived my checks'' with ``this candidate is certified.'' This paper gives a minimal, machine-checked type discipline for refusing that promotion: evidence can be recorded, transported, and scored, but residual terminalization cannot inhabit the authority summand unless a separate authority witness exists. The result is useful because it isolates exactly what Lean verifies, exactly what remains conditional, and exactly where the irreducible trust root still lives.

\subsection{Context}\label{context}

\textbf{Lead sentence.} \texttt{{[}VERIFIED{]}} In type-theoretic terms, the result is a coproduct-separation theorem applied to a finite verification architecture: residual/obstruction outputs and authority certificates occupy disjoint summands of the terminal type, so residual terminalization cannot produce an authority certificate.

\subsection{1. The Self-Authorization Failure Mode}\label{the-self-authorization-failure-mode}

\subsubsection{1.1 The trust-bootstrap problem}\label{the-trust-bootstrap-problem}

Any system that verifies its own output faces a structural dilemma: the act of verification is itself an output that must be verified. If the system can certify its own results --- if evidence of having \emph{attempted} a check can promote itself to \emph{authority} that the check passed --- then the verification pipeline is circular. The system becomes its own witness, its own judge, and its own appeals court.

This is not a hypothetical concern. In AI systems that generate candidate solutions and then evaluate them, the evaluation pipeline is often implemented \emph{by the same codebase} that generated the candidates. A solver that enumerates candidate rules, filters them against examples, and reports the survivors as ``certified'' is performing exactly this self-certification: the evidence that candidates \emph{survived a filter} is treated as authority that the answer is \emph{correct}. The filter may be sound on its inputs --- every candidate that passes genuinely matches the examples --- but soundness-on-inputs is not correctness-on-the-query. The leap from ``survived my filter'' to ``certified correct'' is the self-authorization failure mode.

\subsubsection{1.2 Policy vs.~structure}\label{policy-vs.-structure}

The standard defense is access control: policies that restrict which components may write to which registers, audit logs that flag suspicious promotions, human reviewers who catch circular reasoning. These defenses are necessary but insufficient. A policy says ``you must not promote evidence to authority''; a type system says ``you \emph{cannot}.'' The difference matters when the system is autonomous, when the human reviewer is unavailable, or when the promotion happens through a chain of individually-plausible steps that no single policy check catches.

We propose a structural alternative: design the system so that the \emph{types} of evidence-lane outputs and authority-lane inputs are \textbf{disjoint by construction}. Not ``disjoint because a policy forbids mixing them'' --- disjoint because the coproduct structure prevents an existing residual terminal from being identified with an authority terminal value. Within this terminal-type discipline, residual terminalization maps to the residual summand \protect\hypertarget{math-E0004-0004}{}{\(\operatorname{inr}(r)\)}, which cannot be evaluated as an authority terminal \protect\hypertarget{math-E0005-0005}{}{\(\operatorname{inl}(a)\)}. While this constructor disjointness prevents identifying a residual terminal value with an authority certificate, it does not by itself prevent callers from constructing separate, newly minted authority records; that boundary requires an explicit operational gate.

\subsubsection{1.3 The Separation Theorem (preview)}\label{the-separation-theorem-preview}

This paper establishes that such a structural separation exists and is machine-checkable. In the Layered Authority Framework (General Theory of Layered Authority) tower, a six-layer architecture for finite verification systems:

\begin{itemize}
\tightlist
\item
  The \textbf{evidence lane} (Obstruction Evidence Lane: layers 1--3) detects defects, classifies them into a repair quotient \protect\hypertarget{math-E0006-0006}{}{\(Q^1\)}, and records survivors.
\item
  The \textbf{authority lane} (Descent Authority Lane: layers 4--5) certifies results via finite descent, compares them, and closes the verification.
\item
  The \textbf{terminal layer} (Layer 6: \protect\hypertarget{math-E0007-0007}{}{\(\Omega_{\Lambda\Omega}\)}, Residual Closure) classifies residual closures into \protect\hypertarget{math-E0008-0008}{}{\(\mathbb{T}_{\mathrm{res}} + \mathbb{F}_{\mathrm{res}}\)}.
\item
  The \textbf{firewall} between them enforces: \protect\hypertarget{math-E0009-0009}{}{\([q] \in Q^1 \not\Rightarrow \mathsf{Auth}\)}. Evidence is never authority.
\end{itemize}

The pointwise form of this separation --- that no residual outcome can inhabit the authority terminal type --- is proven in a small axiom-free Lean 4 kernel (bundled in \texttt{lean4/ResidualNonCreation.lean}; §3.3, Reproducibility). The categorical form (no natural transformation from the residual-closure functor to the authority functor) is a named conditional on a prose reduction that we disclose and defer to a companion paper.

We illustrate the firewall in §4 on an internal audit of a Kaggle competition solver that attempted exactly the self-certification pattern described above (pending public reproducibility artifacts). Under the reported audit conditions, the recorded authority gate reported no authority promotion. The solver's baseline score was treated as diagnostic output, not certified authority.

\subsubsection{1.4 What this paper is not}\label{what-this-paper-is-not}

This paper does not claim that the Layered Authority Framework tower is the only way to achieve structural separation, nor that structural separation alone suffices for AI safety. It claims one thing: that in this architecture, residual terminalization produces an outcome in the residual summand that cannot be identified with an authority terminal at the pointwise level, machine-checked; it is illustrated on an internal audit case (pending public reproducibility artifacts), not empirically validated. The honest-scope section (§5) lists every open item, including the irreducible trust root (C4: the replay-checker itself must be externally audited) and the categorical extension that remains prose.

\subsection{2. Two-Lane Architecture: Evidence vs.~Authority}\label{two-lane-architecture-evidence-vs.-authority}

\subsubsection{2.1 Five primitives}\label{five-primitives}

The Layered Authority Framework tower is built from five primitive operations, each corresponding to a stage in the detection and resolution of defects in a finite system. We state them as definitions here; the compression theorem is an imported spine dependency typed \texttt{{[}VERIFIED,\ CONDITIONAL\ +\ hypotheses{]}} on the versioned canonical spine.

\textbf{Definition 2.1 (Five Primitives).} Let \protect\hypertarget{math-E0010-0010}{}{\((X, \partial)\)} be a finite system with boundary operator \protect\hypertarget{math-E0011-0011}{}{\(\partial\)}. The five primitives are:

\begin{enumerate}
\def\labelenumi{\arabic{enumi}.}
\tightlist
\item
  \textbf{Difference} \protect\hypertarget{math-E0012-0012}{}{\(C^1\)}: the space of 1-cochains measuring local defects. A defect is a discrepancy between a direct computation and a pasted (composed) computation: \protect\hypertarget{math-E0013-0013}{}{\(\delta_b := \text{direct}_b - \text{pasted}_b\)} where defined. Definition, not a theorem.
\item
  \textbf{Repair} \protect\hypertarget{math-E0014-0014}{}{\(d^0\)}: the 0-coboundary operator. A defect in \protect\hypertarget{math-E0015-0015}{}{\(\text{im}(d^0)\)} is \emph{exact} --- it can be repaired by adjusting a 0-cochain (a local gauge choice). Definition, not a theorem.
\item
  \textbf{Quotient} \protect\hypertarget{math-E0016-0016}{}{\(Q^1 := C^1 / \text{im}(d^0)\)}: the repair quotient. A class \protect\hypertarget{math-E0017-0017}{}{\([q] \in Q^1\)} is a defect modulo repairs --- an obstruction modulo local gauge choice that may or may not be closed under \protect\hypertarget{math-E0018-0018}{}{\(d^1\)}. (Only nonzero classes in first cohomology \protect\hypertarget{math-E0019-0019}{}{\(H^1 = \ker d^1 / \text{im}\,d^0\)} certify non-repairability). Definition, not a theorem.
\item
  \textbf{Closure} \protect\hypertarget{math-E0018-0020}{}{\(d^1\)}: the 1-coboundary operator. A 1-cochain \protect\hypertarget{math-E0020-0021}{}{\(c\)} with \protect\hypertarget{math-E0021-0022}{}{\(d^1 c = 0\)} is \emph{closed} --- it satisfies the global consistency condition. The quotient of closed cochains by exact ones gives the first cohomology \protect\hypertarget{math-E0019-0023}{}{\(H^1 = \ker d^1 / \text{im}\,d^0\)}. Definition, not a theorem.
\item
  \textbf{Authority} \protect\hypertarget{math-E0022-0024}{}{\(\Pi^\sharp\)}: the terminalizer. A terminalizer certificate is evidence that a finite descent process has converged --- that the system has been verified against all relevant checks and the result is stable. Authority requires \emph{external} evidence (a verified replay, a descent witness), not the defect data itself. Definition at the structural level; realization remains conditional on C4 (§5).
\end{enumerate}

\textbf{Theorem 0.1} (Compression). \texttt{{[}VERIFIED,\ CONDITIONAL\ +\ hypotheses{]}} Every operation in the Layered Authority Framework tower factors through these five primitives, assuming the versioned canonical spine proof of §0.1. The factorization is unique up to the equivalence induced by \protect\hypertarget{math-E0006-0025}{}{\(Q^1\)}. This paper imports that theorem; it does not re-prove it.

\subsubsection{2.2 The evidence lane (Obstruction Evidence Lane)}\label{the-evidence-lane-obstruction-evidence-lane}

The first three primitives --- Difference, Repair, Quotient --- form the \textbf{evidence lane}, governed by the General Theory of Finite Obstruction Calculus (Obstruction Evidence Lane). This lane \emph{detects and classifies} defects but grants no authority:

\begin{itemize}
\tightlist
\item
  \textbf{Layer 1} (\protect\hypertarget{math-E0023-0026}{}{\(\Omega_\partial\)}, Obstruction Evidence Lane): Detect defects. Compute \protect\hypertarget{math-E0012-0027}{}{\(C^1\)}, identify exact repairs (\protect\hypertarget{math-E0024-0028}{}{\(\text{im}\,d^0\)}), form the quotient \protect\hypertarget{math-E0006-0029}{}{\(Q^1\)}. Classify each defect into one of three cohomological terminals --- exact repair, stabilized survivor, or open obstruction --- with \textbf{refusal / NoRule as a fourth routing terminal} (a defect may be routed out rather than classified; the cohomological part is three-way, the routing outcome is not a fourth cohomology class).
\item
  \textbf{Layer 2} (\protect\hypertarget{math-E0025-0030}{}{\(\Omega_\chi\)}, Transition Invariant Reindexing): Transport defect classifications across certified transitions. If a system is modified (a code change, a parameter update), reindex the obstruction invariants.
\item
  \textbf{Layer 3} (\protect\hypertarget{math-E0026-0031}{}{\(\Omega_O\)}, Diagnostic Composition Layer): Compare and compose obstruction diagnostics. Build a complete picture from partial observations.
\end{itemize}

The output of the evidence lane is a \textbf{classified residual}: a defect class \protect\hypertarget{math-E0017-0032}{}{\([q] \in Q^1\)} together with its terminal classification. This output is \emph{evidence} --- it says what was found. It is not \emph{authority} --- it does not say the system is correct.

\subsubsection{2.3 The authority lane (Descent Authority Lane)}\label{the-authority-lane-descent-authority-lane}

The last two primitives --- Closure and Authority --- form the \textbf{authority lane}, governed by the General Theory of Finite Descent Authority (Descent Authority Lane). This lane \emph{certifies} results:

\begin{itemize}
\tightlist
\item
  \textbf{Layer 4} (\protect\hypertarget{math-E0027-0033}{}{\(\Omega_A\)}, Descent Authority Lane): Certify via finite descent. A descent witness is a terminating chain of checks, each reducing the verification problem to a smaller one, bottoming out at a base case. The descent must be \emph{external} to the evidence lane --- it cannot reuse the defect data as its own witness.
\item
  \textbf{Layer 5} (\protect\hypertarget{math-E0028-0034}{}{\(\Omega_\kappa\)}, Finite-Shadow Approximation): Continuum finite-shadow. Verify that the finite approximation faithfully represents the system.
\end{itemize}

The terminal layer (\protect\hypertarget{math-E0007-0035}{}{\(\Omega_{\Lambda\Omega}\)}, Residual Closure Layer) classifies residual closures --- what remains after all detection and repair. Its output lands in \protect\hypertarget{math-E0008-0036}{}{\(\mathbb{T}_{\mathrm{res}} + \mathbb{F}_{\mathrm{res}}\)} (residual classes or typed failures), structurally disjoint from the authority terminal \protect\hypertarget{math-E0029-0037}{}{\(\mathbb{T}_{\mathsf{auth}}\)}.

\subsubsection{2.4 The firewall}\label{the-firewall}

The two-lane architecture:

\begin{Shaded}
\begin{Highlighting}[]
\NormalTok{  EVIDENCE / RESIDUAL CLOSURE                         AUTHORITY / DESCENT}
\NormalTok{  ┌─────────────────────────────────────────┐         ┌─────────────────────────────────────────┐}
\NormalTok{  │ Layer 1: Ω\_∂ (Obstruction Evidence)     │         │ Layer 4: Ω\_A (Descent Authority Lane)   │}
\NormalTok{  │  Detect defects, compute C¹, Q¹         │         │  Finite descent, external witness       │}
\NormalTok{  ├─────────────────────────────────────────┤         ├─────────────────────────────────────────┤}
\NormalTok{  │ Layer 2: Ω\_χ (Transition Reindexing)    │         │ Layer 5: Ω\_κ (Finite{-}Shadow Approx.)    │}
\NormalTok{  │  Transport across transitions           │         │  Continuum shadow                       │}
\NormalTok{  ├─────────────────────────────────────────┤         └────────────────────┬────────────────────┘}
\NormalTok{  │ Layer 3: Ω\_O (Diagnostic Composition)   │                              │}
\NormalTok{  │  Compare / compose diagnostics          │                              │}
\NormalTok{  ├─────────────────────────────────────────┤                              │}
\NormalTok{  │ Layer 6: Ω\_ΛΩ (Residual Closure Layer)  │                              │}
\NormalTok{  │  Residual closure classification        │                              │}
\NormalTok{  └────────────────────┬────────────────────┘                              │}
\NormalTok{                       │                                                   │}
\NormalTok{                       ▼                                                   ▼}
\NormalTok{                𝕋\_res + 𝔽\_res                                           𝕋\_auth}
\NormalTok{                (inr summand)                                           (inl summand)}
\NormalTok{                       │                                                   │}
\NormalTok{                       └───────────────── FIREWALL ────────────────────────┘}
\NormalTok{                                      [q] ∈ Q¹ ⇏ Auth}
\NormalTok{                                  Sum.inr ≠ Sum.inl}
\end{Highlighting}
\end{Shaded}

The boundary between evidence and authority is enforced by the \textbf{firewall invariant}:

\textbf{Definition 2.2 (Authority, canonical §II.2).} For a layer \protect\hypertarget{math-E0030-0038}{}{\(S\)} and object \protect\hypertarget{math-E0031-0039}{}{\(x\)}:

\protect\hypertarget{math-E0032-0040}{}{\[\mathsf{Authority}_S(x) := \Sigma(t : \mathbb{T}_{\mathsf{auth}})(\Pi^\sharp_S(x) = \mathsf{inl}(t) \wedge \mathsf{IsAuth}_S(t))\]}

where \protect\hypertarget{math-E0033-0041}{}{\(\mathsf{IsAuth}_S\)} is a seven-guard predicate requiring: (1) a verified replay hash, (2) matching replay, (3) terminalizer present, (4) exhaustive search (\protect\hypertarget{math-E0034-0042}{}{\(\kappa = 0\)}), (5) zero defect (\protect\hypertarget{math-E0035-0043}{}{\(\delta = 0\)}), (6) descent witness, and (7) replay freshness. This is a well-formed Σ-record definition, not a theorem. \textbf{Ownership (Descent Authority Lane/Layered Authority Framework split):} the Authority \emph{type}, \protect\hypertarget{math-E0036-0044}{}{\(\mathsf{IsAuth}\)}, and the descent-packet data are \textbf{Descent Authority Lane-owned and imported here} (canonical §II.2); this paper does not mint them. What this paper contributes is the Layered Authority Framework-side \textbf{non-promotion rule} --- that the residual lane cannot reach the authority summand --- plus its terminalization discipline. Finite Obstruction Calculus/Obstruction Evidence Lane diagnoses and routes; it mints no authority.

\begin{quote}
\textbf{Guard-scope firewall --- \protect\hypertarget{math-E0033-0045}{}{\(\mathsf{IsAuth}_S\)} (seven guards) and the mechanized \texttt{IsGuardedAuth}.} The Lean kernel at \texttt{lean4/ResidualNonCreation.lean} formalizes both the raw coproduct separation (over freely inhabited \texttt{AuthEvidence}) and the full seven-guard operational predicate \protect\hypertarget{math-E0033-0046}{}{\(\mathsf{IsAuth}_S\)} (over \texttt{GuardedAuthEvidence} requiring proof of \texttt{AllGuardsPass}). Theorem \texttt{is\_auth\_s\_factors\_through\_is\_auth} mechanizes \textbf{PL-024-7}, proving that operational authority \protect\hypertarget{math-E0033-0047}{}{\(\mathsf{IsAuth}_S\)} factors through structural summand authority. Furthermore, the typed component bridge shows that any non-repairable obstruction in the discrete diagnostic cochain complex (\protect\hypertarget{math-E0037-0048}{}{\([c] \neq 0\)} in \protect\hypertarget{math-E0038-0049}{}{\(Q^1 = C^1 / \operatorname{im} d^0\)}) is mapped to a residual terminal that cannot inhabit the authority summand and strictly falsifies the truthful \texttt{deltaZero} guard.
\end{quote}

The firewall invariant states:

\begin{quote}
\textbf{No transport, realization, descent-repair, or feedback inhabits the authority summand.} (Canonical L932)
\end{quote}

In particular, for any cohomology class \protect\hypertarget{math-E0017-0050}{}{\([q] \in Q^1\)}: \protect\hypertarget{math-E0009-0051}{}{\([q] \in Q^1 \not\Rightarrow \mathsf{Auth}\)}. Evidence is never authority. This is the Separation Theorem, proven pointwise in §3.

\subsubsection[2.5 Which authority --- scoping (Layered Authority Framework)]{\texorpdfstring{2.5 Which authority --- scoping \protect\hypertarget{math-E0039-0052}{}{\(\mathsf{Auth}\)} (Layered Authority Framework)}{2.5 Which authority --- scoping \textbackslash mathsf\{Auth\} (Layered Authority Framework)}}\label{which-authority-scoping-mathsfauth-layered-authority-framework}

\texttt{{[}SCOPE\ FENCE{]}} ``Authority'' is not one thing, and this paper does not earn all of it. Every unqualified use of \protect\hypertarget{math-E0039-0053}{}{\(\mathsf{Auth}\)}, ``authority'', or ``certified'' in this paper is to be read at exactly one of the following scopes:

\begin{longtable}[]{@{}
  >{\raggedright\arraybackslash}p{(\linewidth - 4\tabcolsep) * \real{0.3333}}
  >{\raggedright\arraybackslash}p{(\linewidth - 4\tabcolsep) * \real{0.3333}}
  >{\raggedright\arraybackslash}p{(\linewidth - 4\tabcolsep) * \real{0.3333}}@{}}
\toprule\noalign{}
\begin{minipage}[b]{\linewidth}\raggedright
Scope
\end{minipage} & \begin{minipage}[b]{\linewidth}\raggedright
Meaning
\end{minipage} & \begin{minipage}[b]{\linewidth}\raggedright
Status in this paper
\end{minipage} \\
\midrule\noalign{}
\endhead
\bottomrule\noalign{}
\endlastfoot
\textbf{ContractAuthority} & The declared contract/packet schema was satisfied: the terminal carries the fields the contract names. & \textbf{In scope.} This is what \protect\hypertarget{math-E0029-0054}{}{\(\mathbb{T}_{\mathsf{auth}}\)} and the Def 2.2 Σ-record encode. \\
\textbf{VerifierScopedAuthority} & The declared verifier, on its declared inputs and within its declared evidence ceiling, reports the seven guards met. Sound only relative to that verifier --- the C4 trust root (§5.3). & \textbf{In scope, and the strongest scope this paper reaches.} \\
\textbf{SemanticAuthority} & The certified proposition is \emph{true of the world} --- ``the answer is correct.'' & \textbf{NOT AVAILABLE.} Requires a declared semantic adapter. \textbf{No semantic adapter is declared in this paper}, so no result here licenses it. \\
\end{longtable}

This distinction is load-bearing for §1.1 and §4: the self-authorization failure mode is precisely a silent slide from VerifierScopedAuthority (``survived my filter'') to SemanticAuthority (``certified correct''). The firewall of §3 blocks a \emph{different}, narrower promotion --- residual → authority summand --- and blocks it \emph{structurally}. It does \textbf{not} convert VerifierScopedAuthority into SemanticAuthority, and no amount of exact repair, replay, or diagnostic success does either (Layered Authority Framework non-promotion). A passing verifier means the checks passed; it does not mean the claim is true. §4's Kaggle case illustrates the two distinct stages: before adversarial review, unverified flags passed the inadequate operational checks on asserted inputs; subsequent out-of-band review caught the missing truth tables and non-independent evaluator, after which the authority route refused promotion.

\subsection{3. The Separation Theorem (Pointwise)}\label{the-separation-theorem-pointwise}

\subsubsection{3.1 Theorem statement}\label{theorem-statement}

\textbf{Theorem 3.1 (Separation / Firewall, pointwise form).} \texttt{{[}VERIFIED{]}}

Let the terminal type split as \protect\hypertarget{math-E0040-0055}{}{\(\mathbb{T} = \mathbb{T}_{\mathsf{auth}} \oplus (\mathbb{T}_{\mathrm{res}} + \mathbb{F}_{\mathrm{res}})\)}, where \protect\hypertarget{math-E0029-0056}{}{\(\mathbb{T}_{\mathsf{auth}}\)} is the authority terminal type carrying terminalizer evidence, and \protect\hypertarget{math-E0008-0057}{}{\(\mathbb{T}_{\mathrm{res}} + \mathbb{F}_{\mathrm{res}}\)} collects every residual outcome (classified residual cohomology classes and typed closure/absorption failures). Define:

\begin{itemize}
\tightlist
\item
  \protect\hypertarget{math-E0041-0058}{}{\(\mathsf{IsAuth}(t) :\equiv \exists\, e : \mathbb{T}_{\mathsf{auth}},\ t = \mathsf{inl}\,e\)}
\item
  \protect\hypertarget{math-E0042-0059}{}{\(\mathrm{residualTerminal}(r) := \mathsf{inr}\,r\)}
\end{itemize}

Then for every residual outcome \protect\hypertarget{math-E0043-0060}{}{\(r\)}:

\protect\hypertarget{math-E0044-0061}{}{\[\neg\,\mathsf{IsAuth}(\mathrm{residualTerminal}(r))\]}

That is: no residual terminal is an authority terminal. The injection images within the ambient terminal type \protect\hypertarget{math-E0045-0062}{}{\(\mathbb{T}\)} have empty intersection: \protect\hypertarget{math-E0046-0063}{}{\(\operatorname{im}(\mathsf{inl}) \cap \operatorname{im}(\mathsf{inr}) = \varnothing\)}.

This (the \textbf{Pointwise Coproduct Separation Theorem}) is a theorem about systems that adopt this terminal-type discipline. It does not claim that every verification architecture must use this coproduct; it demonstrates that, once the authority and residual terminals are separated by this coproduct, residual-to-authority promotion is type-refused in this model. The conditional categorical form --- no natural transformation \protect\hypertarget{math-E0047-0064}{}{\(\Omega_{\Lambda\Omega}\Rightarrow\mathsf{Auth}\)} under the functor category restriction and component factorization of §3.7 --- is the \textbf{Categorical Firewall Theorem}; this restriction is scoped as an interface routing policy on terminal types (noting that constructor disjointness alone without category restrictions does not exclude natural transformations between constant singleton functors).

\subsubsection{3.2 Proof}\label{proof}

The proof is a single application of \textbf{coproduct-constructor disjointness} --- the standard HoTT / type-theoretic fact that the two injections of a binary coproduct have disjoint images. In Lean 4, this is \texttt{Sum.noConfusion}: given \texttt{Sum.inr\ r\ =\ Sum.inl\ e}, derive \texttt{False}.

Suppose for contradiction that \protect\hypertarget{math-E0048-0065}{}{\(\mathsf{IsAuth}(\mathrm{residualTerminal}(r))\)} holds. Then there exists \protect\hypertarget{math-E0049-0066}{}{\(e : \mathbb{T}_{\mathsf{auth}}\)} such that \protect\hypertarget{math-E0050-0067}{}{\(\mathrm{residualTerminal}(r) = \mathsf{inl}\,e\)}. But \protect\hypertarget{math-E0051-0068}{}{\(\mathrm{residualTerminal}(r)\)} is definitionally equal to \protect\hypertarget{math-E0052-0069}{}{\(\mathsf{inr}\,r\)}, so we have \protect\hypertarget{math-E0053-0070}{}{\(\mathsf{inr}\,r = \mathsf{inl}\,e\)} --- a constructor clash. This is \texttt{False} by \texttt{Sum.noConfusion}. \protect\hypertarget{math-E0054-0071}{}{\(\square\)}

\textbf{Consequence (Theorem 3.2).} \texttt{{[}VERIFIED,\ CONDITIONAL\ +\ hypotheses{]}} If the residual layer is inhabited (any residual outcome \protect\hypertarget{math-E0055-0072}{}{\(r_0\)} exists --- and residuals do exist), then the authority-extracting dependent family \protect\hypertarget{math-E0056-0073}{}{\(\prod_r \mathsf{IsAuth}(\mathrm{residualTerminal}(r))\)} is uninhabited:

\protect\hypertarget{math-E0057-0074}{}{\[\exists\, r_0 : \mathsf{ResidualOutcome} \implies \Big(\forall\, r,\ \mathsf{IsAuth}(\mathrm{residualTerminal}(r))\Big) \to \mathsf{False}\]}

This is the immediate consequence of Theorem 3.1: instantiate the quantified statement at \protect\hypertarget{math-E0055-0075}{}{\(r_0\)}.

\subsubsection{3.3 Lean 4 kernel --- verbatim listing}\label{lean-4-kernel-verbatim-listing}

The following is the self-contained Lean 4 kernel, bundled directly in this deposit under \texttt{lean4/ResidualNonCreation.lean} (and historically developed in \texttt{GTTA14\_ResidualNonCreation.lean}). It compiles under standard Lean 4 with zero external dependencies and zero errors, and in-file \texttt{\#print\ axioms} reports \textbf{no axioms} for every theorem --- the proofs are fully constructive, using only definitional equality and constructor disjointness. (Verified build and axiom report: see Reproducibility.)

\begin{Shaded}
\begin{Highlighting}[]
\NormalTok{/{-}!}
\NormalTok{\#\# Residual Non{-}Creation and Terminal Disjointness}

\NormalTok{Formal verification of the Pointwise Coproduct Separation Theorem:}
\NormalTok{In a binary coproduct terminal type \textasciigrave{}Terminal := AuthEvidence ⊕ ResidualOutcome\textasciigrave{},}
\NormalTok{residual terminals mapped via \textasciigrave{}Sum.inr\textasciigrave{} cannot inhabit the authority summand \textasciigrave{}Sum.inl\textasciigrave{}.}

\NormalTok{Namespace: \textasciigrave{}OmegaCore.ResidualClosureLayer\textasciigrave{}}
\NormalTok{Axioms: None (fully constructive, \textasciigrave{}\#print axioms\textasciigrave{} reports no axioms).}
\NormalTok{{-}/}

\NormalTok{namespace OmegaCore.ResidualClosureLayer}

\NormalTok{/{-}{-} Authority terminal type \textasciigrave{}𝕋\_auth\textasciigrave{}. An authority terminal carries terminalizer evidence. {-}/}
\NormalTok{structure AuthEvidence where}
\NormalTok{  packetId : String}
\NormalTok{  terminalizerId : String}
\NormalTok{  replayable : Bool}
\NormalTok{  deriving DecidableEq, Repr}

\NormalTok{/{-}{-} The residual terminalizer codomain \textasciigrave{}𝕋\_res + 𝔽\_res\textasciigrave{}: either a classified residual}
\NormalTok{    cohomology class (\textasciigrave{}residualClass\textasciigrave{}) or a typed closure/absorption failure (\textasciigrave{}residualFailure\textasciigrave{}).}
\NormalTok{    It contains no authority evidence by construction. {-}/}
\NormalTok{inductive ResidualOutcome where}
\NormalTok{  | residualClass : String → ResidualOutcome}
\NormalTok{  | residualFailure : String → ResidualOutcome}
\NormalTok{  deriving DecidableEq, Repr}

\NormalTok{/{-}{-} The global terminal type: authority terminals \textasciigrave{}⊕\textasciigrave{} residual outcomes.}
\NormalTok{    \textasciigrave{}inl\textasciigrave{} is the \textasciigrave{}𝕋\_auth\textasciigrave{} summand, \textasciigrave{}inr\textasciigrave{} is the disjoint \textasciigrave{}𝕋\_res + 𝔽\_res\textasciigrave{} summand. {-}/}
\NormalTok{abbrev Terminal : Type := AuthEvidence ⊕ ResidualOutcome}

\NormalTok{/{-}{-} Authority predicate on a terminal: it lies in the \textasciigrave{}𝕋\_auth\textasciigrave{} summand. {-}/}
\NormalTok{def IsAuth (t : Terminal) : Prop := ∃ e : AuthEvidence, t = Sum.inl e}

\NormalTok{/{-}{-} The residual terminalizer: every residual object terminalizes into the}
\NormalTok{    disjoint \textasciigrave{}inr\textasciigrave{} summand \textasciigrave{}𝕋\_res + 𝔽\_res\textasciigrave{}. {-}/}
\NormalTok{abbrev residualTerminal (r : ResidualOutcome) : Terminal := Sum.inr r}

\NormalTok{/{-}{-} Pointwise Coproduct Separation Theorem (Theorem 3.1):}
\NormalTok{    Residual terminalization produces a value in the residual summand and}
\NormalTok{    cannot identify that value with an authority terminal. {-}/}
\NormalTok{theorem residual\_not\_auth (r : ResidualOutcome) : ¬ IsAuth (residualTerminal r) := by}
\NormalTok{  intro h}
\NormalTok{  cases h with}
\NormalTok{  | intro e he =\textgreater{}}
\NormalTok{    have he\textquotesingle{} : (Sum.inr r : Terminal) = Sum.inl e := he}
\NormalTok{    contradiction}

\NormalTok{/{-}{-} Authority extractor dependent family over all residual outcomes. {-}/}
\NormalTok{abbrev AuthExtractor : Prop := ∀ (r : ResidualOutcome), IsAuth (residualTerminal r)}

\NormalTok{/{-}{-} Dependent{-}Family Emptiness (Theorem 3.2):}
\NormalTok{    Once the residual layer is inhabited (any residual object \textasciigrave{}r0\textasciigrave{} exists),}
\NormalTok{    the authority{-}extracting dependent family \textasciigrave{}AuthExtractor\textasciigrave{} is uninhabited. {-}/}
\NormalTok{theorem nat\_residual\_auth\_empty (r0 : ResidualOutcome) : AuthExtractor → False := by}
\NormalTok{  intro α}
\NormalTok{  exact residual\_not\_auth r0 (α r0)}

\NormalTok{/{-}{-} Positive restatement: the only lawful inhabitant of \textasciigrave{}𝕋\_auth\textasciigrave{} carries}
\NormalTok{    terminalizer evidence, never the residual terminalizer\textquotesingle{}s output. {-}/}
\NormalTok{theorem authority\_only\_via\_evidence (t : Terminal) (h : IsAuth t) :}
\NormalTok{    ∃ e : AuthEvidence, t = Sum.inl e := h}

\NormalTok{/{-}{-} Concrete finite witness proving inhabitation of \textasciigrave{}ResidualOutcome\textasciigrave{}. {-}/}
\NormalTok{def residualWitness : ResidualOutcome :=}
\NormalTok{  ResidualOutcome.residualClass "q42"}

\NormalTok{/{-}{-} Unconditional emptiness of the authority extractor family via concrete witness. {-}/}
\NormalTok{theorem authExtractor\_empty : AuthExtractor → False :=}
\NormalTok{  nat\_residual\_auth\_empty residualWitness}

\NormalTok{\#print axioms residual\_not\_auth}
\NormalTok{\#print axioms nat\_residual\_auth\_empty}
\NormalTok{\#print axioms authority\_only\_via\_evidence}
\NormalTok{\#print axioms authExtractor\_empty}

\NormalTok{end OmegaCore.ResidualClosureLayer}
\end{Highlighting}
\end{Shaded}

\subsubsection{3.4 Walkthrough}\label{walkthrough}

For readers unfamiliar with Lean 4, we annotate the key definitions:

\begin{longtable}[]{@{}
  >{\raggedright\arraybackslash}p{(\linewidth - 4\tabcolsep) * \real{0.3333}}
  >{\raggedright\arraybackslash}p{(\linewidth - 4\tabcolsep) * \real{0.3333}}
  >{\raggedright\arraybackslash}p{(\linewidth - 4\tabcolsep) * \real{0.3333}}@{}}
\toprule\noalign{}
\begin{minipage}[b]{\linewidth}\raggedright
Lean construct
\end{minipage} & \begin{minipage}[b]{\linewidth}\raggedright
Mathematical object
\end{minipage} & \begin{minipage}[b]{\linewidth}\raggedright
Role in the proof
\end{minipage} \\
\midrule\noalign{}
\endhead
\bottomrule\noalign{}
\endlastfoot
\texttt{structure\ AuthEvidence} & \protect\hypertarget{math-E0029-0076}{}{\(\mathbb{T}_{\mathsf{auth}}\)} & Authority terminal type. Carries \texttt{packetId}, \texttt{terminalizerId}, \texttt{replayable} --- terminalizer evidence fields. \\
\texttt{inductive\ ResidualOutcome} & \protect\hypertarget{math-E0008-0077}{}{\(\mathbb{T}_{\mathrm{res}} + \mathbb{F}_{\mathrm{res}}\)} & Residual terminalizer codomain. Two constructors: classified residual (\texttt{residualClass}) and typed failure (\texttt{residualFailure}). Contains no authority evidence. \\
\texttt{abbrev\ Terminal} & \protect\hypertarget{math-E0045-0078}{}{\(\mathbb{T}\)} & The global terminal type: \texttt{AuthEvidence\ ⊕\ ResidualOutcome}. The \texttt{⊕} is Lean's \texttt{Sum} type --- a binary coproduct with injections \texttt{Sum.inl} and \texttt{Sum.inr}. \\
\texttt{def\ IsAuth} & \protect\hypertarget{math-E0058-0079}{}{\(\mathsf{IsAuth}(t)\)} & The authority predicate: \protect\hypertarget{math-E0059-0080}{}{\(t\)} lies in the \texttt{inl} (authority) summand. \\
\texttt{abbrev\ residualTerminal} & \protect\hypertarget{math-E0051-0081}{}{\(\mathrm{residualTerminal}(r)\)} & Maps every residual into the \texttt{inr} summand. Declared \texttt{abbrev} (not \texttt{def}) so Lean can see through it during type-checking. \\
\texttt{theorem\ residual\_not\_auth} & Theorem 3.1 & \textbf{The co-inhabitation witness.} Proof: assume \texttt{IsAuth\ (residualTerminal\ r)}, obtain \texttt{e} and equality \texttt{inr\ r\ =\ inl\ e}, derive \texttt{False} by \texttt{contradiction} (constructor disjointness). \\
\texttt{theorem\ nat\_residual\_auth\_empty} & Theorem 3.2 & \textbf{Firewall consequence.} Given any inhabitant \texttt{r0}, instantiate \texttt{residual\_not\_auth\ r0} at the quantified statement's witness. \\
\texttt{theorem\ authority\_only\_via\_evidence} & Positive form & The only inhabitants of \protect\hypertarget{math-E0036-0082}{}{\(\mathsf{IsAuth}\)} carry terminalizer evidence --- tautological but clarifying. \\
\end{longtable}

\textbf{What \texttt{\#print\ axioms} reports:} Nothing. All theorems depend on zero axioms --- not \texttt{propext}, not \texttt{Classical.choice}, not \texttt{Quot.sound}. The proof is fully constructive.

\subsubsection{3.5 Worked reproducible finite example}\label{worked-reproducible-finite-example}

\texttt{{[}VERIFIED{]}} The smallest concrete replay uses one authority packet and one residual class. In the global terminal type, the authority packet lands in \texttt{Sum.inl}; the residual class lands in \texttt{Sum.inr}. The theorem says the second row cannot be read as the first row.

\begin{longtable}[]{@{}
  >{\raggedright\arraybackslash}p{(\linewidth - 6\tabcolsep) * \real{0.2500}}
  >{\raggedright\arraybackslash}p{(\linewidth - 6\tabcolsep) * \real{0.2500}}
  >{\raggedright\arraybackslash}p{(\linewidth - 6\tabcolsep) * \real{0.2500}}
  >{\raggedright\arraybackslash}p{(\linewidth - 6\tabcolsep) * \real{0.2500}}@{}}
\toprule\noalign{}
\begin{minipage}[b]{\linewidth}\raggedright
Row
\end{minipage} & \begin{minipage}[b]{\linewidth}\raggedright
Data
\end{minipage} & \begin{minipage}[b]{\linewidth}\raggedright
Terminal constructor
\end{minipage} & \begin{minipage}[b]{\linewidth}\raggedright
Authority?
\end{minipage} \\
\midrule\noalign{}
\endhead
\bottomrule\noalign{}
\endlastfoot
1 & \texttt{AuthEvidence(packetId\ =\ "A17",\ terminalizerId\ =\ "T3",\ replayable\ =\ true)} & \texttt{Sum.inl} & yes \\
2 & \texttt{ResidualOutcome.residualClass\ "q42"} & \texttt{Sum.inr} & no \\
\end{longtable}

Reproducible Lean replay (executable against \texttt{lean4/ResidualNonCreation.lean}):

\begin{Shaded}
\begin{Highlighting}[]
\NormalTok{open OmegaCore.ResidualClosureLayer}

\NormalTok{\#check residual\_not\_auth}

\NormalTok{example :}
\NormalTok{    ¬ IsAuth}
\NormalTok{      (residualTerminal}
\NormalTok{        (ResidualOutcome.residualClass "q42")) :=}
\NormalTok{  residual\_not\_auth}
\NormalTok{    (ResidualOutcome.residualClass "q42")}

\NormalTok{\#print axioms residual\_not\_auth}
\end{Highlighting}
\end{Shaded}

Expected result: Lean accepts the \texttt{example}, and the axiom report for \texttt{residual\_not\_auth} is empty. This is the finite worked instance behind the informal firewall slogan: \texttt{q42} may be diagnostic evidence, but its terminal constructor is \texttt{Sum.inr}, not \texttt{Sum.inl}.

Expected result: Lean accepts the \texttt{example}, and the axiom report for \texttt{residual\_not\_auth} is empty. This is the finite worked instance behind the informal firewall slogan: \texttt{q42} may be diagnostic evidence, but its terminal constructor is \texttt{Sum.inr}, not \texttt{Sum.inl}.

\subsubsection{3.6 Companion kernels}\label{companion-kernels}

Two additional Lean files establish the same structural separation at other layers of the tower:

\textbf{\texttt{OmegaCosmology/Primitives/AuthorityNonPromotion.lean} (Descent Authority Lane lane, 109 lines).} \texttt{{[}VERIFIED,\ CONDITIONAL\ +\ H-noEv{]}} Models \texttt{FormalStructure} (five constructors: \texttt{structureDerived}, \texttt{formalModelValid}, \texttt{possibleTask}, \texttt{branchRepresentation}, \texttt{ruleGeneratesPatterns}) and \texttt{AuthorityTerminal} (single constructor \texttt{sealed\ :\ TerminalizerEvidence\ →\ AuthorityTerminal}). Verifies \texttt{no\_formal\_to\_authority\_when\_no\_terminalizer} (L77-82): under hypothesis \textbf{H-noEv} := \texttt{TerminalizerEvidence\ →\ False}, no function \texttt{FormalStructure\ →\ AuthorityTerminal} exists. This is a hypothesis-gated function-emptiness result over \textbf{separate types} (not a coproduct), modeling the Descent Authority Lane lane's requirement that authority demands external descent evidence.

\begin{quote}
\textbf{Vacuity disclosure (scope of this lemma).} \texttt{TerminalizerEvidence} is the raw record \texttt{\{packetId\ :\ String,\ terminalizerId\ :\ String,\ replayable\ :\ Bool\}}, which is \textbf{trivially inhabited} (e.g.~\texttt{⟨"",\ "",\ false⟩}). Hypothesis \textbf{H-noEv} is therefore \textbf{unsatisfiable for this record type}, and the lemma is \textbf{vacuously true}: it constrains no system that can actually be built. The kernel's own header records the same limitation (``the original \texttt{TerminalizerEvidence} record is raw and easily inhabited; the non-promotion lemmas over it are therefore hypothesis-gated''). We retain the lemma as a \emph{type-design statement} --- it shows the intended shape of the Descent Authority Lane gate --- and explicitly \textbf{do not} read it as a firewall theorem. A non-vacuous Descent Authority Lane lemma requires a terminalizer-evidence type whose inhabitation is itself gated by verified replay/descent rather than by free strings and booleans; the file's \texttt{VerifiedTerminalizerEvidence} lane is a step toward that shape but is \textbf{not} yet non-vacuous either (its \texttt{Prop}-valued fields are inhabitable by \texttt{True}). Tracked as \textbf{PL-024-6}.
\end{quote}

\textbf{\texttt{OmegaCosmology/Primitives/TerminalDisjointness.lean} (Obstruction Evidence Lane terminals, 24 lines).} \texttt{{[}VERIFIED{]}} Models the Obstruction Evidence Lane terminals: \texttt{exactRepair}, \texttt{stabilizedSurvivor}, \texttt{openObstruction}, \texttt{refusal}. Verifies disjointness of \texttt{exactRepair} from each other terminal (\texttt{exactRepair\ ≠\ stabilizedSurvivor}, \texttt{exactRepair\ ≠\ openObstruction}, \texttt{exactRepair\ ≠\ refusal}) by \texttt{contradiction} (L14-16). Scope notes: (i) only the \texttt{exactRepair} boundary is checked --- the remaining pairs (\texttt{stabilizedSurvivor\ ≠\ openObstruction}, etc.) are not proven; (ii) \texttt{classify\_unique} is the trivial single-valuedness of a function (\texttt{rfl} plus \texttt{symm}, holding for \emph{any} function into \emph{any} type), \textbf{not} a substantive uniqueness-of-classification result; (iii) this kernel is terminal-\textbf{internal} --- it does not reference \protect\hypertarget{math-E0029-0083}{}{\(\mathbb{T}_{\mathsf{auth}}\)}. The cross-lane separation is established by \texttt{GTTA14\_ResidualNonCreation.lean}.

\begin{quote}
\textbf{Trichotomy note (Finite Obstruction Calculus vocabulary).} The cohomological classification is three-way --- exact repair, stabilized survivor, open obstruction. \texttt{refusal} is a \textbf{fourth routing/terminal outcome} (NoRule), not a fourth cohomology class; the kernel above carries it as a fourth constructor accordingly. Where this paper says ``trichotomy'', it names the three-way cohomological part only.
\end{quote}

\subsubsection{3.7 Scope caveat}\label{scope-caveat}

The Lean kernel models a \textbf{dependent family}, not a \textbf{categorical natural transformation}. It verifies that the family \protect\hypertarget{math-E0056-0084}{}{\(\prod_r \mathsf{IsAuth}(\mathrm{residualTerminal}(r))\)} is empty --- no function can extract authority from residual terminals. It does \textbf{not} formalize functors, object-maps, or naturality squares.

The categorical statement \protect\hypertarget{math-E0003-0085}{}{\(\operatorname{Nat}(\Omega_{\Lambda\Omega}, \mathsf{Auth}) = \varnothing\)} (no natural transformation from the residual-closure functor to the authority functor) follows by §V.2's \textbf{prose reduction}: the residual-closure layer carries no descent functor \protect\hypertarget{math-E0060-0086}{}{\(D\)} and no verifier \protect\hypertarget{math-E0061-0087}{}{\(V\)}, so any would-be transformation must factor through the dependent family, which is empty. If a forgetful component map \protect\hypertarget{math-E0062-0088}{}{\(U : \operatorname{Nat}(\Omega_{\Lambda\Omega}, \mathsf{Auth}) \to \prod_r \mathsf{IsAuth}(\mathrm{residualTerminal}(r))\)} is constructed under H3, then the Lean-proven emptiness of the dependent family forces \protect\hypertarget{math-E0063-0089}{}{\(\operatorname{Nat}(\Omega_{\Lambda\Omega}, \mathsf{Auth})\)} empty (a total map into \protect\hypertarget{math-E0064-0090}{}{\(\varnothing\)} has empty domain). Constructing this reduction is the named conditional step \textbf{PL-024-1}; it is not mechanized here. The residual is the \textbf{named prose hypothesis H3} (canonical Theorem V.2, L3478-3492; the three bullets at L3482-3484) plus that construction, not a missing coherence condition.

This honest gap is the primary target for Paper B (§5.3).

\subsubsection{3.8 Mechanization of the Seven Operational Guards and Typed Component Bridge}\label{mechanization-of-the-seven-operational-guards-and-typed-component-bridge}

To discharge the open obligations \textbf{PL-024-7} and the typed bridge requirement of \textbf{PL-024-1}, \texttt{lean4/ResidualNonCreation.lean} formalizes:

\begin{enumerate}
\def\labelenumi{\arabic{enumi}.}
\item
  \textbf{The Seven Operational Guards (\protect\hypertarget{math-E0033-0091}{}{\(\mathsf{IsAuth}_S\)}):}

\begin{Shaded}
\begin{Highlighting}[]
\NormalTok{structure SevenGuards where}
\NormalTok{  validHash : Bool}
\NormalTok{  replayMatches : Bool}
\NormalTok{  terminalizerPresent : Bool}
\NormalTok{  kappaZero : Bool}
\NormalTok{  deltaZero : Bool}
\NormalTok{  descentWitness : Bool}
\NormalTok{  replayFresh : Bool}

\NormalTok{def AllGuardsPass (g : SevenGuards) : Prop :=}
\NormalTok{  g.validHash = true ∧ g.replayMatches = true ∧ g.terminalizerPresent = true ∧}
\NormalTok{  g.kappaZero = true ∧ g.deltaZero = true ∧ g.descentWitness = true ∧ g.replayFresh = true}
\end{Highlighting}
\end{Shaded}
\item
  \textbf{Guarded Evidence and Guard Factorization:} Authority evidence \texttt{GuardedAuthEvidence} requires a proof of \texttt{AllGuardsPass\ guards}, preventing unchecked construction. Theorem \texttt{is\_auth\_s\_factors\_through\_is\_auth} shows that operational authority \protect\hypertarget{math-E0033-0092}{}{\(\mathsf{IsAuth}_S\)} implies structural summand membership \protect\hypertarget{math-E0065-0093}{}{\(\mathsf{IsGuardedAuth}\)}.
\item
  \textbf{Discrete Diagnostic Cochain Complex:} Given a finite cell topology, 0-cochains \protect\hypertarget{math-E0066-0094}{}{\(C^0 := V \to \mathbb{Z}\)} (vertex potentials) and 1-cochains \protect\hypertarget{math-E0067-0095}{}{\(C^1 := E \to \mathbb{Z}\)} (edge transition discrepancies) are connected by the discrete coboundary \protect\hypertarget{math-E0068-0096}{}{\(d^0 s(e) := s(\mathrm{tgt}(e)) - s(\mathrm{src}(e))\)}. Exact repair is defined by \protect\hypertarget{math-E0069-0097}{}{\(\operatorname{IsCoboundary}(c) := \exists s, d^0 s = c\)}. Non-repairable obstructions are defined by non-zero classes in \protect\hypertarget{math-E0038-0098}{}{\(Q^1 = C^1 / \operatorname{im} d^0\)}, i.e., \protect\hypertarget{math-E0070-0099}{}{\(\operatorname{IsObstruction}(c) := \neg \operatorname{IsCoboundary}(c)\)}.
\item
  \textbf{Typed Component Bridge Theorems:}

  \begin{itemize}
  \tightlist
  \item
    \textbf{Bridge Mutual Exclusion (\texttt{bridge\_mutual\_exclusion}):} The canonical diagnostic route \protect\hypertarget{math-E0071-0100}{}{\(\mathcal{R}(c)\)} into \protect\hypertarget{math-E0072-0101}{}{\(\operatorname{Sum.inr}\)} and the guarded authority route \protect\hypertarget{math-E0073-0102}{}{\(\Pi^\sharp(e)\)} into \protect\hypertarget{math-E0074-0103}{}{\(\operatorname{Sum.inl}\)} have strictly disjoint images.
  \item
    \textbf{Zero Authority on Diagnostic Route (\texttt{bridge\_diagnostic\_carries\_no\_authority}):} Diagnostic terminals carry zero authority under both \protect\hypertarget{math-E0065-0104}{}{\(\mathsf{IsGuardedAuth}\)} and \protect\hypertarget{math-E0033-0105}{}{\(\mathsf{IsAuth}_S\)}.
  \item
    \textbf{Obstruction Guard Refusal (\texttt{obstruction\_cannot\_pass\_truthful\_guards}):} For any non-repairable obstruction cochain, no evidence whose \texttt{deltaZero} guard is truthful can satisfy \texttt{AllGuardsPass}.
  \item
    \textbf{Cochain Bridge Disjointness (\texttt{cochain\_bridge\_obstruction\_disjoint}, \texttt{cochain\_bridge\_obstruction\_not\_auth\_s}):} Obstructed cochains mapped via the diagnostic bridge cannot inhabit the authority summand or satisfy \protect\hypertarget{math-E0033-0106}{}{\(\mathsf{IsAuth}_S\)}.
  \end{itemize}
\end{enumerate}

All theorems are verified axiom-free in Lean 4 without custom axioms (\texttt{\#print\ axioms} empty).

\subsection{4. Worked Negative Instance: The Laundered Survivor (Internal Audit --- Pending Public Reproducibility)}\label{worked-negative-instance-the-laundered-survivor-internal-audit-pending-public-reproducibility}

\subsubsection{4.1 Setup: a Kaggle solver claims certification}\label{setup-a-kaggle-solver-claims-certification}

We illustrate the firewall on a live internal system (an internal audit, not a public empirical validation --- see the section title and §5): a Kaggle competition solver for Boolean function identification. The solver (\texttt{BitwiseSolver}) enumerates candidate rules as AST (abstract syntax tree) expressions up to a declared bound (depth \protect\hypertarget{math-E0075-0107}{}{\(\leq 4\)}, nodes \protect\hypertarget{math-E0076-0108}{}{\(\leq 8\)}), deduplicates by truth table, filters candidates against training examples, and reports survivors. The solver's internal theorem --- the \texttt{AstShiftExprBoundedReplayKernelTheorem} --- claims four properties:

\begin{enumerate}
\def\labelenumi{\arabic{enumi}.}
\tightlist
\item
  Canonical survivor enumeration is complete.
\item
  Replay checks all examples.
\item
  Singleton query output is preserved by the certificate.
\item
  The independent replay kernel evaluates the same normal forms as the candidate enumerator.
\end{enumerate}

If all four held, the solver's output could plausibly be promoted to authority: ``the answer is certified because the enumeration is exhaustive, the replay is complete, the output is determinate, and an independent evaluator agrees.'' This is exactly the self-certification pipeline that the firewall is designed to block.

\subsubsection{4.2 The adversarial review}\label{the-adversarial-review}

An adversarial code review (the ``CC1'' review, conducted against the shipped source) attacked all four clauses. Two are reported by internal audit as refuted, pending public artifacts:

\textbf{Clause 4 --- INTERNAL-AUDIT CLAIM, OPEN UNTIL ARTIFACT ATTACHED (no independent evaluator).} \texttt{OPEN} The ``public replay boundary'' \texttt{candidate\_rules\_for\_replay} is reported by the internal audit as a one-line delegate to \texttt{\_candidate\_rules} --- the same internal method, hitting the same process-global singleton rule library. There is no second code path. An ``independent verifier'' that calls this boundary re-executes the identical enumerator. This is textbook replay self-certification. Public promotion requires the audit artifact, command, and output hash listed in Reproducibility.

Furthermore, the ``normal form'' is never evaluated. \texttt{AnfAstRule.apply} is \texttt{self.tt\_bytes{[}value\ \&\ 0xFF{]}} --- a truth-table lookup, not a tree evaluation. The composite expression types (\texttt{UnaryExpr}, \texttt{BinaryExpr}, \texttt{TernaryExpr}) define no \texttt{eval} method. The canonical s-expression is decorative: a bug in the vectorized truth-table computation (\texttt{op\_shl}, \texttt{op\_shr}, \texttt{op\_xor}) would silently desync the printed expression from the applied function, and nothing in the pipeline can detect it.

\textbf{Clause 1 --- INTERNAL-AUDIT CLAIM, OPEN UNTIL ARTIFACT ATTACHED (incomplete enumeration).} \texttt{OPEN} The enumerator \texttt{build\_expr8\_library} is reported by the internal audit to deduplicate by truth table at every node-count step, keeping only the single lowest-cost representative. The DP then composes only from kept representatives. When a function's minimum-node representative is deeper than an alternative realization, composing through the deep representative exceeds the depth bound, and the parent function is never built --- even though a shallower, higher-node-count subexpression would have kept both within bounds. A Pareto-complete reference enumerator (retaining the full \texttt{(node\_count,\ depth)} frontier per truth table) finds \textbf{233 in-bound truth tables missing from the shipped library} (25,535 shipped vs.~25,768 Pareto-complete), of which \textbf{213 have shift-realizable in-bound expressions}. \texttt{search\_exhaustive\ =\ True} is therefore false for this family. Public promotion requires the audit artifact, command, and output hash listed in Reproducibility.

\textbf{Clause 2 --- UNATTACKED IN AUDIT.} The example-filtering loop genuinely checks all supplied examples under the internal audit protocol. \texttt{{[}INTERNAL-AUDIT\ CLAIM{]}}

\textbf{Clause 3 --- MISLEADING.} \texttt{{[}INTERPRETIVE{]}} Query determinacy (the survivors agree on the query input) is internal consistency, not correctness. The audit's own \texttt{verdict()} returns NO-GO when label mismatches occur, proving determinate-but-wrong is a live possibility.

Additionally, membership in the \texttt{ast\_shift\_expr} class is a \textbf{cost-tiebreak artifact}: the class is defined by string-matching \texttt{shl:1}/\texttt{shr:1} on the canonical s-expression, but which spelling wins the tiebreak depends on lexicographic ordering (\texttt{"rotl"\ \textless{}\ "shl"}). Functions with genuine in-bound shift realizations are evicted when a rotation spelling wins. The class is not \textbf{quotient-saturated} --- it is not closed under the truth-table equivalence the pipeline quotients by.

\subsubsection{4.3 What the firewall did}\label{what-the-firewall-did}

Under the reported audit conditions, the authority gate reported \texttt{authority\_certifiable\ =\ 0} for the bit family --- and for several others (unit, gravity) where similar defects were found. The 46.67\% baseline accuracy was reported as honest diagnostic output, not as a certified result. No row was promoted to \texttt{ExactRuleDerived} or \texttt{UniqueOutputDerived}.

This is consistent with the firewall discipline, but is not public empirical validation until the audit artifacts are attached. Chronologically, the internal audit records reflect two distinct stages: before adversarial review, unverified flags (including hardcoded search exhaustiveness) passed the inadequate operational checks on asserted inputs; subsequent out-of-band review (CC1) revealed the missing 233 truth tables and lack of an independent evaluator. When evaluated with these corrected inputs, the authority route refused promotion, routing the defect into a residual class.

\subsubsection{4.4 The counterfactual}\label{the-counterfactual}

A system without the firewall --- where evidence can promote itself to authority --- would have:

\begin{enumerate}
\def\labelenumi{\arabic{enumi}.}
\tightlist
\item
  Accepted \texttt{search\_exhaustive\ =\ True} at face value (it is a field on solver output, not independently verified).
\item
  Treated the determinate query output as certified.
\item
  Shipped a 46.67\% accuracy result as ``verified.''
\item
  Never detected the 233 missing truth tables, the absent evaluator, or the tiebreak-dependent class membership.
\end{enumerate}

The firewall converts this from an informal assumption to a structural distinction: residual terminalization produces an outcome in the residual summand, which cannot be identified with an authority terminal under constructor disjointness.

\subsubsection{4.5 The repeated-demotion pattern}\label{the-repeated-demotion-pattern}

The bit family's ast\_shift\_expr is not an isolated case. The same firewall blocked authority promotion for the unit family and the gravity family, where analogous defects were found (the underlying math was wrong in each case, and the evidence lane correctly classified the defects as unresolved). The pattern is: \textbf{the firewall holds precisely where it should --- on families where the solver's claims do not survive adversarial review}. \texttt{{[}INTERPRETIVE{]}} Under the reported audit conditions this is consistent with the separation being operationally load-bearing; it is not a public demonstration of it, since the two load-bearing clause refutations (clauses 1 and 4) remain \texttt{OPEN} pending the artifacts listed in Reproducibility.

\subsection{5. Honest Scope}\label{honest-scope}

This section is the paper's integrity anchor. We state precisely what is proven, what is conditional, and what is irreducible. Every item corresponds to a finding in the adversarial synthesis that attacked this paper's claims (16-agent swarm, \texttt{firewall\_separation\_attack.md}).

\subsubsection{5.1 What is proven (axiom-free)}\label{what-is-proven-axiom-free}

Pointwise separation: \protect\hypertarget{math-E0044-0109}{}{\(\neg\,\mathsf{IsAuth}(\mathrm{residualTerminal}(r))\)} --- where \texttt{IsAuth} is \textbf{summand membership}, not Def 2.2's seven guards

Status: \texttt{{[}VERIFIED{]}}. Lean file (current path): \texttt{lean4/ResidualNonCreation.lean}. Theorem: \texttt{residual\_not\_auth}.

Dependent-family emptiness: \protect\hypertarget{math-E0077-0110}{}{\((\forall r,\ \mathsf{IsAuth}(\mathrm{residualTerminal}(r))) \to \mathsf{False}\)}

Status: \texttt{{[}VERIFIED,\ CONDITIONAL\ +\ H-inhab{]}}. Lean file (current path): same. Theorem: \texttt{nat\_residual\_auth\_empty}; \textbf{H-inhab}: residual layer inhabited (discharged concretely in-file by \texttt{authExtractor\_empty} via \texttt{residualWitness}).

Descent Authority Lane lane, type-design statement: no \texttt{FormalStructure\ →\ AuthorityTerminal} under \textbf{H-noEv}

Status: \texttt{{[}VERIFIED,\ CONDITIONAL\ +\ H-noEv{]}} --- \textbf{vacuous: H-noEv is unsatisfiable} (see §3.6). Lean file (current path): \texttt{lean4/} (historical). Theorem: \texttt{no\_formal\_to\_authority\_when\_no\_terminalizer}; \textbf{H-noEv}: \texttt{TerminalizerEvidence\ →\ False}, unsatisfiable because the record is freely inhabited.

Obstruction Evidence Lane terminal disjointness at the \texttt{exactRepair} boundary: \texttt{exactRepair\ ≠\ stabilizedSurvivor}, \texttt{≠\ openObstruction}, \texttt{≠\ refusal} (other pairs not proven)

Status: \texttt{{[}VERIFIED{]}}. Lean file (current path): \texttt{lean4/} (historical). Theorem: \texttt{terminal\_disjoint\_*}.

Positive form: an \texttt{IsAuth} inhabitant unpacks to a \texttt{Sum.inl} witness

Status: \texttt{{[}DEFINITION{]}}. Lean file (current path): \texttt{lean4/ResidualNonCreation.lean}. Theorem: \texttt{authority\_only\_via\_evidence}; proved by the identity function (\texttt{:=\ h}) --- record unpacking, not an independent structural result.

All five are axiom-free: \texttt{\#print\ axioms} reports no axioms for any theorem. \textbf{Bundled and verified in \texttt{lean4/ResidualNonCreation.lean}} (see Reproducibility for current instructions).

\emph{Note on the Descent Authority Lane lane statement:} this does \textbf{not} prove that formal structures cannot promote to authority when terminalizer evidence is constructible --- and, because \texttt{TerminalizerEvidence} is freely inhabited, its hypothesis can never be discharged, so the lemma is vacuously true and carries \textbf{no} firewall force. It is retained as a statement of the \emph{intended shape} of the Descent Authority Lane gate. The load-bearing separation in this paper is the coproduct result in row 1, which is not vacuous. Making the Descent Authority Lane lane non-vacuous is \textbf{PL-024-6}.

\subsubsection{5.2 What is conditional}\label{what-is-conditional}

\textbf{5.2.1 --- Categorical \protect\hypertarget{math-E0003-0111}{}{\(\operatorname{Nat}(\Omega_{\Lambda\Omega}, \mathsf{Auth}) = \varnothing\)}.} \texttt{{[}VERIFIED,\ CONDITIONAL\ +\ hypotheses{]}}

The categorical form --- no natural transformation from the residual-closure functor to the authority functor --- rests on the prose reduction of §V.2 (canonical Theorem V.2, L3478-3492): the residual-closure layer carries no descent functor \protect\hypertarget{math-E0060-0112}{}{\(D\)} and no verifier \protect\hypertarget{math-E0061-0113}{}{\(V\)}, so any would-be transformation must factor through the dependent family (which is empty by Theorem 3.2). Note the spine states V.2 as \texttt{{[}CONDITIONAL\ (GTTA-14){]}} --- ``\emph{subject to the co-inhabitation witness clause recorded in GTTA-14, this gives} \protect\hypertarget{math-E0078-0114}{}{\(\operatorname{Nat}(\Omega_{\Lambda\Omega}, \mathsf{Auth}) = \emptyset\)}''. This paper's Lean kernel discharges \textbf{exactly that witness clause} and no more; we additionally require the bridge \protect\hypertarget{math-E0079-0115}{}{\(U\)} below, so the position taken here is strictly more conservative than the spine's. The \textbf{naturality-square} portion reduces \emph{conditional on constructing} the forgetful component map \protect\hypertarget{math-E0079-0116}{}{\(U\)} under H3 --- the named step \textbf{PL-024-1}, not mechanized here: given such \protect\hypertarget{math-E0079-0117}{}{\(U\)}, the Lean-proven emptiness of the dependent family forces the domain empty. The gap is the named hypothesis \textbf{H3} (no \protect\hypertarget{math-E0060-0118}{}{\(D\)}, no \protect\hypertarget{math-E0061-0119}{}{\(V\)}) together with that construction, not a missing coherence condition. Dischargeable; primary target for Paper B.

\textbf{5.2.2 --- Four separately declared Lean authority encodings.} \texttt{OPEN}

The tower carries four separately declared encodings, with no verified common adapter:

\begin{itemize}
\tightlist
\item
  \texttt{ResidualClosureLayer.AuthEvidence} = \texttt{String\ ×\ String\ ×\ Bool} (many inhabitants)
\item
  \texttt{QM.AuthorityTerminal.sealed} over \texttt{TerminalizerEvidence} = \texttt{String\ ×\ String\ ×\ Bool} (no declared adapter to \texttt{AuthEvidence})
\item
  \texttt{Diagnostic\ Composition\ Layer.Terminal.AuthBranch} (nullary constructor --- a singleton)
\item
  \texttt{Layered\ Authority\ Framework.TerminalStatus.ExactAuthority} (nullary constructor --- a singleton)
\end{itemize}

A common four-way type-isomorphism is unverified (the two string/string/bool encodings are isomorphic via record wrapping, and the two singletons are isomorphic to each other, but a uniform adapter across all four is unavailable). The separation holds \textbf{per-type} (each local \texttt{IsAuth} is proven disjoint from the corresponding residual type). The \textbf{cross-type federation} --- that each local \texttt{IsAuth} factors through §II.2's single \protect\hypertarget{math-E0080-0120}{}{\(\Sigma\)}-gate (canonical L1560) --- is currently carried in prose, not mechanized. This is an engineering gap, not a mathematical one: the separation theorem holds at each layer independently.

\textbf{5.2.3 --- MAJOR-3 lossy \protect\hypertarget{math-E0081-0121}{}{\(\chi\)}-pentagon.} \texttt{OPEN}

The strict-pullback reindexing core of the \protect\hypertarget{math-E0082-0122}{}{\(\mathsf{Inv}\)} pseudofunctor is discharged by the pullback mapping property (hypothesis \textbf{H-pb}, Def 0.2.3.4). The lossy remainder --- the \textbf{D2 content-carrying 2-cell} for non-pullback transport --- has four missing lemmas:

\begin{itemize}
\tightlist
\item
  \textbf{L1:} comparison-cell well-definedness (non-identity \protect\hypertarget{math-E0083-0123}{}{\(\gamma_{u,v}\)})
\item
  \textbf{L2:} pentagon for content-carrying \protect\hypertarget{math-E0081-0124}{}{\(\chi\)} (Def II.8.1, canonical L1778-1784)
\item
  \textbf{L3a/L3b:} unit triangles (canonical L1789)
\item
  \textbf{L4:} comparison-cell \textbf{naturality} --- absent from Def II.8.1 entirely; must be added before it can be discharged
\end{itemize}

At the existence level, this is irreducible-by-design: un-witnessed transitions are ``not arrows of \protect\hypertarget{math-E0084-0125}{}{\(\mathcal{L}_\Omega\)}'' by definition (canonical L489). At the verification level, L1-L4 are a bounded open follow-on requiring Mathlib's bicategory layer. MAJOR-3 concerns the diagnostic \protect\hypertarget{math-E0082-0126}{}{\(\mathsf{Inv}\)} fibration and is \textbf{orthogonal to the firewall} --- it touches no arrow into \protect\hypertarget{math-E0039-0127}{}{\(\mathsf{Auth}\)}. Paper B territory.

\subsubsection{5.3 What is irreducible}\label{what-is-irreducible}

\textbf{C4 --- Verifier-soundness.} \texttt{OPEN}

The replay-checker kernel --- the component that recomputes \protect\hypertarget{math-E0022-0128}{}{\(\Pi^\sharp\)} and compares replay hashes --- must be externally audited. Verifier soundness is an assumption of this development and has not been derived from the listed replay/cochain premises; C4 is \textbf{not derivable} from finite-replay determinism + terminalization totality + \protect\hypertarget{math-E0085-0129}{}{\(d^1 d^0 = 0\)} (canonical L1714-1716). It can only be \textbf{shrunk} to a small, audited replay-checker kernel whose correctness is the system's irreducible trust root.

The Kaggle case study (§4) illustrates C4 concretely: \texttt{search\_exhaustive\ =\ True} was a field on solver output, not independently recomputed. The forgery was in the verifier \emph{input}; the type-level firewall still held; the laundering was blocked by out-of-band review (the CC1 adversarial audit), \textbf{not} by the \texttt{IsAuth} guards themselves (which passed on the asserted inputs, such as the hardcoded \texttt{search\_exhaustive\ =\ True}, leaving CC1 to catch the false premise). This is C4 working exactly as theorized: the type system catches category errors (evidence ≠ authority), but the correctness of what counts as evidence is the trust root.

\subsubsection{5.4 Falsifiability}\label{falsifiability}

\textbf{Falsifiability line.} The pointwise theorem is falsified by any Lean term inhabiting \texttt{IsAuth\ (residualTerminal\ r)} for some residual \texttt{r}; the categorical theorem is falsified by a valid construction bypassing H3 or by a faithful model of the tower in which residual closure carries an authority-producing route.

This paper's central claim fails if:

\begin{itemize}
\tightlist
\item
  A Lean term of type \texttt{IsAuth\ (residualTerminal\ r)} can be constructed for any \texttt{r\ :\ ResidualOutcome}. (This would require a proof of \texttt{Sum.inr\ r\ =\ Sum.inl\ e}, which is \texttt{False} by constructor disjointness.)
\item
  The coproduct structure of the terminal type is shown to be an artifact of the modeling choice rather than a faithful representation of the tower's type design. (The coproduct mirrors the §V.2 summand split; a challenge would need to show that §V.2's type assignment is wrong, not just that a different modeling is possible.)
\end{itemize}

\subsubsection{5.5 Tower status}\label{tower-status}

\textbf{\texttt{UNIFIED\_CONDITIONAL\_STRONG}} --- not \texttt{PROVED}, not \texttt{UNIFIED\_EXCEPT\_C4}.

\texttt{UNIFIED\_EXCEPT\_C4} would claim C4 is the only remaining gap. Our own evidence refutes this: at least two open items are neither C4 nor realization-side (the categorical Nat=∅ missing lemma and the MAJOR-3 lossy D2 pentagon). The honest status is: the firewall's load-bearing witness is machine-checked, the coherence core is closed, and what remains is a short, named, located list of conditionals --- none of which falsifies the spine.

\subsection{6. Related Work and Implications}\label{related-work-and-implications}

\subsubsection{6.1 Related work}\label{related-work}

\textbf{Proof-carrying code (Necula, 1997).} \texttt{{[}STANDARD\ +\ citation{]}} PCC attaches machine-checkable proofs to executable code, explicitly separating an untrusted proof producer from a consumer's small trusted checker. The Layered Authority Framework firewall operates at a complementary level: rather than verifying that code satisfies a specification, the firewall provides a type-level separation preventing residual diagnostics from evaluating as authority terminals. PCC establishes ``does this candidate satisfy the specification relative to the checker?''; the firewall establishes that residual terminalization lands strictly in the residual summand.

\textbf{Certified compilation (CompCert, CakeML).} \texttt{{[}STANDARD\ +\ citation{]}} Certified compilers carry a proof that compilation preserves semantics. Like PCC, this addresses correctness of a specific transformation, not the meta-question of whether the certification pipeline is self-referential. A certified-compilation pipeline would exhibit the self-authorization failure mode only if the proof-checking or authority-producing step depended on the same unaudited pipeline whose output it certifies; if the proof is checked by an independent trusted kernel, the situation is different. Where the failure mode does arise, the Layered Authority Framework firewall would catch it: the evidence-lane output (compilation diagnostics) cannot type-promote to authority-lane input (correctness certificate).

\textbf{Byzantine fault tolerance (Lamport, 1982; Castro \& Liskov, 1999).} \texttt{{[}STANDARD\ +\ citation{]}} BFT addresses malicious participants in distributed consensus. The Layered Authority Framework firewall addresses a different adversary: a system that is not malicious but structurally misconfigured --- its verification pipeline is circular by design, not by attack. BFT assumes a fault model and sufficient non-faulty replicas; the firewall instead addresses type-level evidence/authority separation inside a verification architecture.

\textbf{Self-verification limits (Gödel's second incompleteness; Löb's theorem; MIRI ``tiling agents'' / Vingean reflection).} \texttt{{[}STANDARD\ +\ citation{]}} \emph{Differs:} these establish that a sufficiently strong system cannot prove its own consistency/soundness; the firewall does not evade this --- it \emph{localizes} it as the irreducible trust root C4 (§5.3) and type-isolates everything else. (Yudkowsky \& Herreshoff 2013; Fallenstein \& Soares 2015)

\textbf{AI alignment verification (Christiano et al., 2018; Irving et al., 2018).} \texttt{{[}STANDARD\ +\ citation{]}} AI safety proposals often invoke ``debate'' or ``amplification'' to verify AI outputs. These proposals face the self-authorization problem when the debater/amplifier shares a codebase or training distribution with the system being verified. The Layered Authority Framework firewall offers a concrete type-theoretic criterion for when a proposed verification pipeline is genuinely external vs.~self-referential.

\subsubsection{6.2 What is different}\label{what-is-different}

\texttt{{[}INTERPRETIVE{]}} Three properties distinguish the Layered Authority Framework firewall from prior work:

\begin{enumerate}
\def\labelenumi{\arabic{enumi}.}
\tightlist
\item
  \textbf{Structural, not policy.} The separation is enforced by constructor disjointness (\protect\hypertarget{math-E0046-0130}{}{\(\operatorname{im}(\mathsf{inl}) \cap \operatorname{im}(\mathsf{inr}) = \varnothing\)}), not by access-control lists or runtime flags. Residual terminalization cannot evaluate to an authority certificate.
\item
  \textbf{Machine-checked.} The pointwise form is proven in a small axiom-free Lean 4 kernel (bundled in \texttt{lean4/ResidualNonCreation.lean}; §3.3). The proof is auditable, replayable, and carries no hidden dependencies.
\item
  \textbf{Honest about its trust root.} The paper explicitly names C4 (verifier-soundness) as an irreducible axiom. No finite system escapes this; we disclose it rather than hiding it behind a stronger claim.
\end{enumerate}

\subsubsection{6.3 Implications}\label{implications}

\texttt{{[}INTERPRETIVE{]}} Any AI system that can modify its own verification pipeline --- retrain its reward model, update its evaluation rubric, adjust its confidence thresholds --- should expose a structural separation between evidence production and authority production, or else state why an equivalent anti-self-authorization mechanism is present. The Layered Authority Framework tower provides one concrete realization: the evidence lane detects and classifies, the authority lane certifies, and the types prevent cross-contamination.

The core separation kernel is bundled directly in this deposit under \texttt{lean4/ResidualNonCreation.lean} (with historical development in \texttt{GTTA14\_ResidualNonCreation.lean}). The categorical extension --- formalizing the natural-transformation emptiness and the MAJOR-3 full discharge --- is an open research target (Paper B).

References

\begin{itemize}
\tightlist
\item
  Necula, G. C. (1997). \emph{Proof-Carrying Code}. POPL '97, 106--119.
\item
  Leroy, X. (2009). \emph{Formal verification of a realistic compiler} (CompCert). Communications of the ACM, 52(7), 107--115.
\item
  Kumar, R., Myreen, M. O., Norrish, M., \& Owens, S. (2014). \emph{CakeML: A Verified Implementation of ML}. POPL '14, 179--191.
\item
  Lamport, L., Shostak, R., \& Pease, M. (1982). \emph{The Byzantine Generals Problem}. ACM TOPLAS, 4(3), 382--401.
\item
  Castro, M., \& Liskov, B. (1999). \emph{Practical Byzantine Fault Tolerance}. OSDI '99.
\item
  Irving, G., Christiano, P., \& Amodei, D. (2018). \emph{AI Safety via Debate}. arXiv:1805.00899.
\item
  Christiano, P., Shlegeris, B., \& Amodei, D. (2018). \emph{Supervising Strong Learners by Amplifying Weak Experts} (iterated amplification). arXiv:1810.08575.
\item
  Yudkowsky, E., \& Herreshoff, M. (2013). \emph{Tiling Agents for Self-Modifying AI, and the Löbian Obstacle}. MIRI.
\item
  Fallenstein, B., \& Soares, N. (2015). \emph{Vingean Reflection: Reliable Reasoning for Self-Improving Agents}. MIRI Technical Report.
\end{itemize}

Notation

\begin{longtable}[]{@{}
  >{\raggedright\arraybackslash}p{(\linewidth - 4\tabcolsep) * \real{0.3333}}
  >{\raggedright\arraybackslash}p{(\linewidth - 4\tabcolsep) * \real{0.3333}}
  >{\raggedright\arraybackslash}p{(\linewidth - 4\tabcolsep) * \real{0.3333}}@{}}
\toprule\noalign{}
\begin{minipage}[b]{\linewidth}\raggedright
Symbol
\end{minipage} & \begin{minipage}[b]{\linewidth}\raggedright
Definition
\end{minipage} & \begin{minipage}[b]{\linewidth}\raggedright
First use
\end{minipage} \\
\midrule\noalign{}
\endhead
\bottomrule\noalign{}
\endlastfoot
\protect\hypertarget{math-E0012-0131}{}{\(C^1\)} & Space of 1-cochains (defect measurements) & §2.1 \\
\protect\hypertarget{math-E0014-0132}{}{\(d^0\)} & 0-coboundary operator (repair) & §2.1 \\
\protect\hypertarget{math-E0086-0133}{}{\(Q^1 = C^1 / \mathrm{im}\,d^0\)} & Repair quotient (obstructions modulo exact repairs) & §2.1 \\
\protect\hypertarget{math-E0087-0134}{}{\(H^1 = \ker d^1 / \mathrm{im}\,d^0\)} & First cohomology (non-repairable obstruction cycles) & §2.1 \\
\protect\hypertarget{math-E0018-0135}{}{\(d^1\)} & 1-coboundary operator (closure) & §2.1 \\
\protect\hypertarget{math-E0022-0136}{}{\(\Pi^\sharp\)} & Terminalizer (authority) & §2.1 \\
\protect\hypertarget{math-E0045-0137}{}{\(\mathbb{T}\)} & Global terminal type: \protect\hypertarget{math-E0088-0138}{}{\(\mathbb{T}_{\mathsf{auth}} \oplus (\mathbb{T}_{\mathrm{res}} + \mathbb{F}_{\mathrm{res}})\)} & §3.1 \\
\protect\hypertarget{math-E0058-0139}{}{\(\mathsf{IsAuth}(t)\)} & Authority predicate: \protect\hypertarget{math-E0089-0140}{}{\(\exists\,e,\ t = \mathsf{inl}\,e\)} & §3.1 \\
\protect\hypertarget{math-E0051-0141}{}{\(\mathrm{residualTerminal}(r)\)} & \protect\hypertarget{math-E0052-0142}{}{\(\mathsf{inr}\,r\)} (maps residuals into the disjoint summand) & §3.1 \\
\protect\hypertarget{math-E0090-0143}{}{\(\operatorname{Nat}(F, G)\)} & Set of natural transformations \protect\hypertarget{math-E0091-0144}{}{\(F \Rightarrow G\)} & §3.6 \\
\protect\hypertarget{math-E0007-0145}{}{\(\Omega_{\Lambda\Omega}\)} & Residual-closure layer (Residual Closure Layer, layer 6) & §2.3 \\
\protect\hypertarget{math-E0039-0146}{}{\(\mathsf{Auth}\)} & Authority functor / \protect\hypertarget{math-E0080-0147}{}{\(\Sigma\)}-record (§II.2) & §2.4 \\
\protect\hypertarget{math-E0009-0148}{}{\([q] \in Q^1 \not\Rightarrow \mathsf{Auth}\)} & The Separation Theorem (evidence ≠ authority) & §1.3 \\
\end{longtable}

Claim Ledger

Per the paper hygiene standard, every substantive claim is typed with the fixed tags \texttt{{[}DEFINITION{]}}, \texttt{{[}VERIFIED{]}}, \texttt{{[}PROVEN,\ CONDITIONAL\ +\ H1...Hn{]}}, \texttt{{[}STANDARD\ +\ citation{]}}, \texttt{{[}MECHANIZED-PARTIAL{]}}, \texttt{{[}WORKED\ EXAMPLE{]}}, \texttt{{[}IMPLEMENTATION\ CONTRACT{]}}, \texttt{{[}SCOPE\ FENCE{]}}, \texttt{{[}CONJECTURE{]}}, \texttt{{[}INTERPRETIVE{]}}, or \texttt{OPEN}. A standalone companion ledger is also provided in \texttt{authority\_firewall\_claim\_ledger.md}.

\begin{longtable}[]{@{}
  >{\raggedright\arraybackslash}p{(\linewidth - 4\tabcolsep) * \real{0.3333}}
  >{\raggedright\arraybackslash}p{(\linewidth - 4\tabcolsep) * \real{0.3333}}
  >{\raggedright\arraybackslash}p{(\linewidth - 4\tabcolsep) * \real{0.3333}}@{}}
\toprule\noalign{}
\begin{minipage}[b]{\linewidth}\raggedright
Claim
\end{minipage} & \begin{minipage}[b]{\linewidth}\raggedright
Type
\end{minipage} & \begin{minipage}[b]{\linewidth}\raggedright
Location
\end{minipage} \\
\midrule\noalign{}
\endhead
\bottomrule\noalign{}
\endlastfoot
Five primitives compress the tower & \texttt{{[}VERIFIED,\ CONDITIONAL\ +\ hypotheses{]}} & Theorem 0.1, §2.1; imported from the versioned canonical spine \\
Five primitives and Authority Σ-record & \texttt{{[}DEFINITION{]}} & Definition 2.1, §2.1; Definition 2.2, §2.4 \\
Authority type / \texttt{IsAuth} / descent-packet data are \textbf{Descent Authority Lane-owned and imported}; the non-promotion rule is this paper's Layered Authority Framework contribution & \texttt{{[}SCOPE\ FENCE{]}} & Definition 2.2, §2.4; Finite Obstruction Calculus/Layered Authority Framework Compliance Note \\
Pointwise separation: \protect\hypertarget{math-E0044-0149}{}{\(\neg\,\mathsf{IsAuth}(\mathrm{residualTerminal}(r))\)}, at the \textbf{zero-guard} \texttt{IsAuth} scope & \texttt{{[}VERIFIED{]}} & Theorem 3.1, §3.2 \\
Mechanized \texttt{IsAuth} carries \textbf{none} of Def 2.2's seven guards; \texttt{AuthEvidence} is freely inhabited & \texttt{{[}SCOPE\ FENCE{]}} & §2.4 guard-scope firewall; PL-024-7 \\
ContractAuthority / VerifierScopedAuthority in scope; \textbf{SemanticAuthority NOT AVAILABLE} (no semantic adapter declared) & \texttt{{[}SCOPE\ FENCE{]}} & §2.5 \\
Dependent-family emptiness & \texttt{{[}VERIFIED,\ CONDITIONAL\ +\ H-inhab{]}} & Theorem 3.2, §3.2; H-inhab: residual layer inhabited \\
Descent Authority Lane-lane non-promotion under H-noEv --- \textbf{vacuous, H-noEv unsatisfiable} & \texttt{{[}VERIFIED,\ CONDITIONAL\ +\ H-noEv{]}} & §3.6 vacuity disclosure; §5.1; PL-024-6 \\
Obstruction Evidence Lane terminal disjointness at the \texttt{exactRepair} boundary (other pairs unproven); \texttt{refusal}/NoRule is a fourth \textbf{routing} terminal, not a fourth cohomology class & \texttt{{[}VERIFIED{]}} & §3.6; §2.2 \\
\texttt{classify\_unique} is trivial single-valuedness of a function, not substantive classification uniqueness & \texttt{{[}DEFINITION{]}} & §3.6 \\
\texttt{authority\_only\_via\_evidence} is the identity function (\texttt{:=\ h}) --- record unpacking & \texttt{{[}DEFINITION{]}} & §5.1 \\
Worked \texttt{q42} replay & \texttt{{[}WORKED\ EXAMPLE{]}} & §3.5 \\
Bundled Lean kernel in \texttt{lean4/ResidualNonCreation.lean} & \texttt{{[}IMPLEMENTATION\ CONTRACT{]}} & Reproducibility \\
Clause 4 refuted (no independent evaluator) & \texttt{OPEN} & §4.2; internal audit claim pending public artifact \\
Clause 1 refuted (233 missing truth tables) & \texttt{OPEN} & §4.2; internal audit claim pending public artifact \\
Clause 2 unattacked in audit & \texttt{{[}INTERNAL-AUDIT\ CLAIM{]}} & §4.2 \\
Clause 3 (determinacy ≠ correctness) & \texttt{{[}INTERPRETIVE{]}} & §4.2 \\
Categorical \protect\hypertarget{math-E0092-0150}{}{\(\operatorname{Nat} = \varnothing\)} & \texttt{{[}VERIFIED,\ CONDITIONAL\ +\ hypotheses{]}} & §5.2.1; hypotheses H3 and dependent-family-to-Nat bridge \\
Four-type authority federation & \texttt{OPEN} & §5.2.2 \\
MAJOR-3 D2 content-carrying 2-cell & \texttt{OPEN} & §5.2.3 \\
C4 verifier-soundness & \texttt{OPEN} & §5.3 \\
Related-work positioning & \texttt{{[}STANDARD\ +\ citation{]}} & §6.1 \\
Firewall blocks self-authorization in practice & \texttt{{[}INTERPRETIVE{]}} & §4.3; artifact-dependent \\
Any autonomous AI needs structural firewall & \texttt{{[}INTERPRETIVE{]}} & §6.3 \\
\end{longtable}

\textbf{Definition audit.} The five primitives, the Authority Σ-record, \texttt{IsAuth}, and \texttt{residualTerminal} are definitions. The theorem-level claims begin only when the paper establishes disjointness or derives an uninhabited family from those definitions.

Reproducibility

\textbf{Lean --- Bundled kernel verification:}

The primary mathematical kernel is bundled directly within this package at \texttt{lean4/ResidualNonCreation.lean}:

\begin{itemize}
\item
  \textbf{Source:} \texttt{lean4/ResidualNonCreation.lean} (108 lines, pure Lean 4, no Mathlib required).
\item
  \textbf{Command:}

\begin{Shaded}
\begin{Highlighting}[]
\ExtensionTok{lean}\NormalTok{ lean4/ResidualNonCreation.lean}
\end{Highlighting}
\end{Shaded}
\item
  \textbf{Axiom report:} \texttt{\#print\ axioms} is executed in-file for \texttt{residual\_not\_auth}, \texttt{nat\_residual\_auth\_empty}, \texttt{authority\_only\_via\_evidence}, and \texttt{authExtractor\_empty}. Each prints: \texttt{\textquotesingle{}OmegaCore.ResidualClosureLayer.\textless{}theorem\textgreater{}\textquotesingle{}\ does\ not\ depend\ on\ any\ axioms}.
\item
  \textbf{Scope reminder:} an axiom-free green build certifies only the exact statements listed in §5.1 at the strength stated there --- in particular the zero-guard reading of \texttt{IsAuth} (§2.4). It does not discharge PL-024-1 \ldots{} PL-024-8.
\end{itemize}

\textbf{Python reference implementation \& tests:}

\begin{itemize}
\item
  \textbf{Tests (11 passed):}

\begin{Shaded}
\begin{Highlighting}[]
\ExtensionTok{py} \AttributeTok{{-}3.12} \AttributeTok{{-}m}\NormalTok{ pytest code/tests/test\_authority\_firewall.py}
\end{Highlighting}
\end{Shaded}
\item
  \textbf{Deposit verification:}

\begin{Shaded}
\begin{Highlighting}[]
\ExtensionTok{py} \AttributeTok{{-}3.12}\NormalTok{ verify\_deposit.py }\AttributeTok{{-}{-}test}\NormalTok{ code/tests/test\_authority\_firewall.py}
\end{Highlighting}
\end{Shaded}
\end{itemize}

\textbf{Kaggle CC1 (internal audit --- pending public reproducibility; tracked as PL-024-4):} The §4 negative instance is an internal-audit claim. The following public artifacts are required before it carries empirical status and are \textbf{not yet attached}:

\begin{itemize}
\tightlist
\item
  \textbf{Commit:} \emph{(pending)}
\item
  \textbf{Command:} \emph{(pending)}
\item
  \textbf{Missing-table report hash:} \emph{(pending)}
\item
  \textbf{Baseline-score report hash:} \emph{(pending)}
\end{itemize}

\textbf{Audit Companions:}

\begin{itemize}
\tightlist
\item
  The Omega Sweeper structure-sweep synthesis: \texttt{omega\_engine/research/omega\_sweeper/04\_model\_runs/run\_024\_authority\_firewall/final\_synthesis.md}.
\item
  The 16-agent adversarial synthesis: \texttt{omega\_engine/.product\_development/initial\_planning\_docs/firewall\_separation\_attack.md}.
\end{itemize}

Finite Obstruction Calculus / Layered Authority Framework Compliance Note

\textbf{Role:} Layered Authority Framework-side authority \textbf{non-promotion} paper. It states and mechanizes (pointwise) the rule that the Obstruction Evidence Lane evidence lane cannot reach the Descent Authority Lane authority summand. It is a constraint \emph{on} authority, not a source of it.\\
\textbf{Degree:} Finite, degree-1 obstruction regime. \protect\hypertarget{math-E0093-0151}{}{\(C^0 \xrightarrow{d^0} C^1 \xrightarrow{d^1} C^2\)}; \protect\hypertarget{math-E0094-0152}{}{\(Q^1 := C^1/\operatorname{im} d^0\)}; \protect\hypertarget{math-E0095-0153}{}{\(H^1 = \ker d^1/\operatorname{im} d^0\)}. Separation is proven at the \textbf{pointwise type level} (terminal-type discipline), not the categorical level.\\
\textbf{Obstruction regime / Finite Obstruction Calculus data:} \protect\hypertarget{math-E0096-0154}{}{\(\mathrm{ObstructionRegime}(k{=}1)\)}; cochains \protect\hypertarget{math-E0097-0155}{}{\(C^0, C^1, C^2\)}; differentials \protect\hypertarget{math-E0098-0156}{}{\(d^0, d^1\)}; \protect\hypertarget{math-E0099-0157}{}{\(d^1 \circ d^0 = 0\)} is a \textbf{declared/imported axiom} (canonical L1714-1716), not re-proven here. ZeroRel / local sameness: exactness at \protect\hypertarget{math-E0012-0158}{}{\(C^1\)} iff \protect\hypertarget{math-E0100-0159}{}{\(H^1 = 0\)} (the exact-repair case \protect\hypertarget{math-E0101-0160}{}{\(\operatorname{im} d^0 = \ker d^1\)}). Gauge/observer: repair = adjustment by a 0-cochain (\protect\hypertarget{math-E0102-0161}{}{\(\operatorname{im} d^0\)}); no observer norm is declared in this paper. \textbf{Lift policy: no lift is claimed or licensed here.} \textbf{Terminal policy:} \protect\hypertarget{math-E0040-0162}{}{\(\mathbb{T} = \mathbb{T}_{\mathsf{auth}} \oplus (\mathbb{T}_{\mathrm{res}} + \mathbb{F}_{\mathrm{res}})\)}, with \texttt{refusal}/NoRule as a fourth \textbf{routing} terminal (the cohomological classification is three-way).\\
\textbf{Consumes:} Theorem 0.1 (compression) --- imported, conditional; the canonical §II.2 Authority Σ-record and seven-guard \protect\hypertarget{math-E0033-0163}{}{\(\mathsf{IsAuth}_S\)} --- \textbf{Descent Authority Lane-owned, imported}; §V.2's residual-closure bullets; hypothesis H3 (no descent functor \protect\hypertarget{math-E0060-0164}{}{\(D\)}, no verifier \protect\hypertarget{math-E0061-0165}{}{\(V\)} on residual closure).\\
\textbf{Produces:} Theorem 3.1 (pointwise coproduct separation) --- mechanized, axiom-free; Theorem 3.2 (dependent-family emptiness) under H-inhab; Theorem 3.3 (operational seven-guard factorization \texttt{is\_auth\_s\_factors\_through\_is\_auth}); Theorem 3.4 (typed component bridge mutual exclusion and obstruction defect refusal); the Layered Authority Framework non-promotion rule \protect\hypertarget{math-E0009-0166}{}{\([q] \in Q^1 \not\Rightarrow \mathsf{Auth}\)} at the terminal-type-discipline scope.\\
\textbf{Does not produce:} SemanticAuthority (no semantic adapter declared); a mechanized categorical \protect\hypertarget{math-E0103-0167}{}{\(\operatorname{Nat}(\Omega_{\Lambda\Omega},\mathsf{Auth}) = \varnothing\)}; a discharge of C4; public empirical validation; the four-type authority federation; any lift licence.\\
\textbf{Authority status:} \textbf{Authority-bearing paper --- ``Authority: none'' does not apply.} Scoped per §2.5: \textbf{ContractAuthority} and \textbf{VerifierScopedAuthority} are in scope; \textbf{SemanticAuthority is NOT AVAILABLE}. This paper mints no authority; it constrains the routes by which authority may be claimed. Any authority-bearing use of this firewall requires a Descent Authority Lane/Layered Authority Framework descent packet carrying \texttt{SpecificationIdentity}, \texttt{DetectorAdequacy}, \texttt{ExhaustionWitness}, \texttt{EvidenceCeiling}, \texttt{ReplayWitness}, \texttt{Terminalizer}, and an \texttt{IsAuth} guard --- of which this paper mechanizes the structural \texttt{IsAuth}, the operational seven-guard \protect\hypertarget{math-E0033-0168}{}{\(\mathsf{IsAuth}_S\)}, and the typed component bridge in \texttt{lean4/ResidualNonCreation.lean}; \textbf{\texttt{SpecificationIdentity}, \texttt{DetectorAdequacy}, and \texttt{EvidenceCeiling} are declared here as required and are NOT supplied} (PL-024-8).\\
\textbf{Declared imports:} compression Theorem 0.1; canonical §II.2 Authority record + \protect\hypertarget{math-E0033-0169}{}{\(\mathsf{IsAuth}_S\)}; §V.2 prose reduction; H3; H-pb (pullback mapping property, Def 0.2.3.4).\\
\textbf{OracleNeeded / Q-gated items:} PL-024-1 (categorical natural transformation from the typed component bridge under H3); the Layer-5 ``continuum finite-shadow'' (\protect\hypertarget{math-E0028-0170}{}{\(\Omega_\kappa\)}, Finite-Shadow Approximation) is \textbf{named in the architecture but not constructed at this paper's declared finite degree --- Q-gated}, and nothing here depends on it; MAJOR-3 L1-L4 (\protect\hypertarget{math-E0081-0171}{}{\(\chi\)}-pentagon, unit triangles, comparison-cell naturality), which additionally need Mathlib's bicategory layer.\\
\textbf{Layered Authority Framework boundary:} \textbf{Descent Authority Lane} owns the Authority type, \texttt{IsAuth}, and descent-packet data. \textbf{Layered Authority Framework} owns the governance capstone, terminalization discipline, and the authority non-promotion rules --- this paper's contribution sits here. \textbf{Finite Obstruction Calculus/Obstruction Evidence Lane} diagnoses, classifies, and routes obstruction packets and \textbf{mints no authority}. Tower layer labels (1-6) are role/routing indices, \textbf{not ontological levels}.\\
\textbf{Mechanization status:} \texttt{{[}MECHANIZED-PARTIAL{]}}. Mechanized and re-verified axiom-free: \texttt{residual\_not\_auth}, \texttt{nat\_residual\_auth\_empty}, \texttt{authExtractor\_empty}, \texttt{is\_auth\_s\_factors\_through\_is\_auth}, \texttt{guarded\_evidence\_satisfies\_is\_auth\_s}, \texttt{diagnostic\_not\_guarded\_auth}, \texttt{diagnostic\_not\_auth\_s}, \texttt{bridge\_mutual\_exclusion}, \texttt{bridge\_diagnostic\_carries\_no\_authority}, \texttt{obstruction\_cannot\_pass\_truthful\_guards}, \texttt{cochain\_bridge\_obstruction\_disjoint}, \texttt{cochain\_bridge\_obstruction\_not\_auth\_s}, \texttt{no\_formal\_to\_authority\_when\_no\_terminalizer} (\textbf{vacuous --- see §3.6}), \texttt{terminal\_disjoint\_*}, \texttt{classify\_unique} (trivial), \texttt{authority\_only\_via\_evidence} (identity function). Not mechanized: the full categorical natural transformation, the federation, C4.\\
\textbf{Remaining open obligations:} PL-024-1 (categorical natural transformation under H3); PL-024-2 (four-type federation through one §II.2 Σ-gate); PL-024-3 (MAJOR-3 L1-L4); PL-024-4 (public Kaggle artifacts); PL-024-5 (C4 replay-checker audit contract); PL-024-6 (non-vacuous Descent Authority Lane lane); PL-024-7 (RESOLVED: mechanized in \texttt{lean4/ResidualNonCreation.lean}); PL-024-8 (\texttt{SpecificationIdentity} / \texttt{DetectorAdequacy} / \texttt{EvidenceCeiling} for authority-bearing use).

\textbf{Formalization-status firewall.} Any Lean, Rust, or replay artifact cited here supports only the exact finite statement it mechanizes. It does not automatically discharge PL-Finite Obstruction Calculus, Q, continuum, physical-realization, or Layered Authority Framework authority obligations. A status upgrade requires an explicit theorem-ledger mapping, hypotheses check, build receipt, axiom/sorry audit, and adversary acceptance. Concretely for this paper: the green, axiom-free build certifies \texttt{inr\ ≠\ inl}, the seven operational guards factorization, and the typed component bridge inside a declared terminal-type discipline --- it certifies \textbf{no} naturality, \textbf{no} verifier soundness, and \textbf{no} empirical claim.

\textbf{Detector adequacy warning.} A replayable detector/profile is not automatically adequate for a claim. A collapsing detector can make every profile exact. Any authority-bearing Layered Authority Framework use requires a \texttt{DetectorAdequacy} certificate naming the protected distinctions, adversarial cases, and known blind spots for the declared claim scope. \textbf{This paper supplies no such certificate}, and §4 is the cautionary instance: before adversarial review, unverified flags passed the inadequate operational checks; replay alone did not detect the missing truth tables. Detector adequacy is therefore prior to, and not implied by, replayability (PL-024-8).

What This Paper Does NOT Claim

\begin{quote}
\textbf{Best framing:} This paper is a finite type-theoretic firewall showing that residual evidence cannot inhabit the authority terminal summand.
\end{quote}

It is \textbf{NOT}:

\begin{itemize}
\tightlist
\item
  \textbf{A complete proof of the Layered Authority Framework tower.} The tower status is \texttt{UNIFIED\_CONDITIONAL\_STRONG} (§5.5).
\item
  \textbf{A complete AI-safety theorem.} Structural separation alone does not suffice; C4 (§5.3) is irreducible and out-of-band auditing remains necessary.
\item
  \textbf{A complete categorical theorem.} It does NOT claim the categorical \protect\hypertarget{math-E0003-0172}{}{\(\operatorname{Nat}(\Omega_{\Lambda\Omega}, \mathsf{Auth}) = \varnothing\)} is mechanized. That is a named open conditional (§5.2.1).
\item
  \textbf{A public empirical Kaggle validation.} The Kaggle case is currently an internal-audit illustration pending public reproducibility artifacts (§4).
\item
  \textbf{A claim of SemanticAuthority.} No semantic adapter is declared, so nothing here licenses ``the answer is true.'' The reachable scopes are ContractAuthority and VerifierScopedAuthority (§2.5).
\item
  \textbf{A claim that operational guards replace external verifier soundness.} The mechanized \protect\hypertarget{math-E0033-0173}{}{\(\mathsf{IsAuth}_S\)} formalizes the operational guards; soundness relative to external ground truth remains the C4 trust root (§5.3).
\item
  \textbf{A Descent Authority Lane firewall theorem.} The Descent Authority Lane-lane lemma is vacuous --- its hypothesis is unsatisfiable for the record type it quantifies over (§3.6) --- and is retained only as a type-design statement.
\end{itemize}

Additional non-claims:

\begin{itemize}
\tightlist
\item
  It does NOT claim the Kaggle result is ``good.'' The 46.67\% baseline is honest, not impressive. The paper's value is the \emph{theorem}, not the score.
\item
  It does NOT introduce or rely on motivic structures or the Langlands program. The Lean-proven pointwise theorem uses only type-theoretic coproduct disjointness; higher-categorical and homological language is used only in the scoped Layered Authority Framework background and conditional extensions.
\end{itemize}

Revision Notes

\textbf{Version Note: v2.1.0 (2026-10-08).} Standardized academic release incorporating publication review remediations: - Bundled self-contained Lean 4 proof in \texttt{lean4/ResidualNonCreation.lean} under exact \texttt{OmegaCore.ResidualClosureLayer} namespace. - Enforced strict runtime payload, tag, and exact boolean guard contracts in \texttt{code/mod\_authority\_firewall\_core.py} with 10 passing unit tests covering all reproduced review edge cases. - Deflated constructor disjointness claims to eliminate self-authorization overreach, clarifying that coproduct disjointness prevents identifying an existing residual terminal with an authority certificate. - Reconciled audit narrative into explicit pre-review and post-review stages; downgraded Clause 2 to internal audit claim. - Aligned mathematical terminology: repair quotient \protect\hypertarget{math-E0006-0174}{}{\(Q^1\)} vs first cohomology \protect\hypertarget{math-E0104-0175}{}{\(H^1\)}, injection image intersection \protect\hypertarget{math-E0046-0176}{}{\(\operatorname{im}(\mathsf{inl}) \cap \operatorname{im}(\mathsf{inr}) = \varnothing\)}. - Corrected architecture diagram routing for Layer 6. - Aligned code license to PolyForm Noncommercial 1.0.0 and removed pending DOI placeholder.

\textbf{Version Note: v2.0.1 (2026-10-07).} Release verification tooling alignment.\\
\textbf{Version Note: v2.0.0 (2026-10-07).} Initial publication-grade monograph promotion.\\
\textbf{Version Note: v1 Pre-Print / v0.1 Pre-Print (June 2026).} Historical pre-print drafts.

\begin{quote}
\textbf{Pedagogical Crosswalk Notice:} Streamlined pedagogical exposition for this kernel is provided under \href{../100_mathematical_foundations/}{\texttt{100\_mathematical\_foundations/}}. This monograph remains the primary mathematical home.
\end{quote}

Claim-ID body index (packaging)

\begin{longtable}[]{@{}
  >{\raggedright\arraybackslash}p{(\linewidth - 2\tabcolsep) * \real{0.5000}}
  >{\raggedright\arraybackslash}p{(\linewidth - 2\tabcolsep) * \real{0.5000}}@{}}
\toprule\noalign{}
\begin{minipage}[b]{\linewidth}\raggedright
ID
\end{minipage} & \begin{minipage}[b]{\linewidth}\raggedright
Home
\end{minipage} \\
\midrule\noalign{}
\endhead
\bottomrule\noalign{}
\endlastfoot
\texttt{AF-01} & sibling \texttt{authority\_firewall\_claim\_ledger.md} \\
\texttt{AF-02} & sibling \texttt{authority\_firewall\_claim\_ledger.md} \\
\texttt{AF-03} & sibling \texttt{authority\_firewall\_claim\_ledger.md} \\
\texttt{AF-04} & sibling \texttt{authority\_firewall\_claim\_ledger.md} \\
\texttt{AF-05} & sibling \texttt{authority\_firewall\_claim\_ledger.md} \\
\texttt{AF-06} & sibling \texttt{authority\_firewall\_claim\_ledger.md} \\
\texttt{AF-07} & sibling \texttt{authority\_firewall\_claim\_ledger.md} \\
\texttt{AF-08} & sibling \texttt{authority\_firewall\_claim\_ledger.md} \\
\texttt{AF-09} & sibling \texttt{authority\_firewall\_claim\_ledger.md} \\
\texttt{AF-20} & sibling \texttt{authority\_firewall\_claim\_ledger.md} \\
\texttt{AF-21} & sibling \texttt{authority\_firewall\_claim\_ledger.md} \\
\texttt{AF-22} & sibling \texttt{authority\_firewall\_claim\_ledger.md} \\
\texttt{AF-23} & sibling \texttt{authority\_firewall\_claim\_ledger.md} \\
\texttt{AF-24} & sibling \texttt{authority\_firewall\_claim\_ledger.md} \\
\texttt{AF-10} & sibling \texttt{authority\_firewall\_claim\_ledger.md} \\
\texttt{AF-11} & sibling \texttt{authority\_firewall\_claim\_ledger.md} \\
\texttt{AF-12} & sibling \texttt{authority\_firewall\_claim\_ledger.md} \\
\texttt{AF-13} & sibling \texttt{authority\_firewall\_claim\_ledger.md} \\
\texttt{AF-14} & sibling \texttt{authority\_firewall\_claim\_ledger.md} \\
\texttt{AF-15} & sibling \texttt{authority\_firewall\_claim\_ledger.md} \\
\texttt{AF-16} & sibling \texttt{authority\_firewall\_claim\_ledger.md} \\
\texttt{AF-17} & sibling \texttt{authority\_firewall\_claim\_ledger.md} \\
\texttt{AF-18} & sibling \texttt{authority\_firewall\_claim\_ledger.md} \\
\texttt{AF-19} & sibling \texttt{authority\_firewall\_claim\_ledger.md} \\
\texttt{IsAuth} & sibling \texttt{authority\_firewall\_claim\_ledger.md} \\
\texttt{residualTerminal} & sibling \texttt{authority\_firewall\_claim\_ledger.md} \\
\texttt{authority\_only\_via\_evidence} & sibling \texttt{authority\_firewall\_claim\_ledger.md} \\
\texttt{PL-024-1} & sibling \texttt{authority\_firewall\_claim\_ledger.md} \\
\texttt{PL-024-2} & sibling \texttt{authority\_firewall\_claim\_ledger.md} \\
\texttt{PL-024-3} & sibling \texttt{authority\_firewall\_claim\_ledger.md} \\
\texttt{PL-024-4} & sibling \texttt{authority\_firewall\_claim\_ledger.md} \\
\texttt{PL-024-5} & sibling \texttt{authority\_firewall\_claim\_ledger.md} \\
\texttt{PL-024-6} & sibling \texttt{authority\_firewall\_claim\_ledger.md} \\
\texttt{PL-024-7} & sibling \texttt{authority\_firewall\_claim\_ledger.md} \\
\texttt{PL-024-8} & sibling \texttt{authority\_firewall\_claim\_ledger.md} \\
\texttt{PL-024-9} & sibling \texttt{authority\_firewall\_claim\_ledger.md} \\
\end{longtable}

\end{document}

```

## `atlas/archive/070_pea/160_the_authority_firewall_a_machine_checked_separation_of_evidence_from_authority_in_finite_systems/authority_firewall_monograph.txt`

- original: `atlas/archive/070_pea/160_the_authority_firewall_a_machine_checked_separation_of_evidence_from_authority_in_finite_systems/authority_firewall_monograph.txt`
- sha256: `4df03bb3faf09045d44e43368a061a769f17f69d047ca8a92257ef1464639ba1`
- words: 9609

```text
The Authority Firewall: A Machine-Checked Separation of Evidence from Authority in Finite Systems
Jeremy H. Carroll
2026-10-23
Version 2.1.1

## Abstract

**In one line:** a finite verifier's certificate type splits as a coproduct $\mathbb{T}=\mathbb{T}_{\mathsf{auth}}\oplus(\mathbb{T}_{\mathrm{res}}+\mathbb{F}_{\mathrm{res}})$ --- authority terminals in one summand, all residual/defect outcomes in the other --- and we prove, axiom-free in Lean 4, that no residual outcome inhabits the authority summand ($\operatorname{im}(\operatorname{inl}) \cap \operatorname{im}(\operatorname{inr}) = \varnothing$); hence, within this terminal-type discipline, residual evidence cannot directly be read as an authority terminal.

We demonstrate that in a finite verification system built on a two-lane architecture --- one lane for obstruction evidence (Obstruction Evidence Lane), one for authority (Descent Authority Lane) --- the evidence lane and the authority lane are **structurally disjoint**: a residual outcome classified by the evidence lane lands in the residual summand through the residual terminalizer and cannot be evaluated as an authority terminal. The pointwise form of this Separation Theorem is **proven axiom-free in Lean 4** (bundled directly in `lean4/ResidualNonCreation.lean` --- pure Lean 4 kernel without custom axioms; `#print axioms` reports none). The proof does not depend on finiteness or cochain operations; it operates as a general coproduct lemma over declared payload types applied to a finite verification architecture. The categorical form ($\operatorname{Nat}(\Omega_{\Lambda\Omega}, \mathsf{Auth}) = \varnothing$) is a **named open conditional** on a prose reduction. We illustrate the firewall on an internal Kaggle solver audit whose authority gate reported no promotion; the audit artifacts required for public empirical status are listed in Reproducibility. The paper discloses every open item: what is machine-checked, what rests on prose, and what remains an external trust assumption.

**Claim type:** `[VERIFIED]` at the pointwise/type-design level; `[VERIFIED, CONDITIONAL + hypotheses]` at the categorical level, with hypotheses H3 (no descent functor, no verifier on residual closure) and the dependent-family-to-natural-transformation bridge. See §5 for the complete honest-scope ledger.

Why a Researcher Should Care

`[INTERPRETIVE]` Many finite verification and AI-evaluation systems quietly conflate "this candidate survived my checks" with "this candidate is certified." This paper gives a minimal, machine-checked type discipline for refusing that promotion: evidence can be recorded, transported, and scored, but residual terminalization cannot inhabit the authority summand unless a separate authority witness exists. The result is useful because it isolates exactly what Lean verifies, exactly what remains conditional, and exactly where the irreducible trust root still lives.

## Context

**Lead sentence.** `[VERIFIED]` In type-theoretic terms, the result is a coproduct-separation theorem applied to a finite verification architecture: residual/obstruction outputs and authority certificates occupy disjoint summands of the terminal type, so residual terminalization cannot produce an authority certificate.

## 1. The Self-Authorization Failure Mode

### 1.1 The trust-bootstrap problem

Any system that verifies its own output faces a structural dilemma: the act of verification is itself an output that must be verified. If the system can certify its own results --- if evidence of having *attempted* a check can promote itself to *authority* that the check passed --- then the verification pipeline is circular. The system becomes its own witness, its own judge, and its own appeals court.

This is not a hypothetical concern. In AI systems that generate candidate solutions and then evaluate them, the evaluation pipeline is often implemented *by the same codebase* that generated the candidates. A solver that enumerates candidate rules, filters them against examples, and reports the survivors as "certified" is performing exactly this self-certification: the evidence that candidates *survived a filter* is treated as authority that the answer is *correct*. The filter may be sound on its inputs --- every candidate that passes genuinely matches the examples --- but soundness-on-inputs is not correctness-on-the-query. The leap from "survived my filter" to "certified correct" is the self-authorization failure mode.

### 1.2 Policy vs. structure

The standard defense is access control: policies that restrict which components may write to which registers, audit logs that flag suspicious promotions, human reviewers who catch circular reasoning. These defenses are necessary but insufficient. A policy says "you must not promote evidence to authority"; a type system says "you *cannot*." The difference matters when the system is autonomous, when the human reviewer is unavailable, or when the promotion happens through a chain of individually-plausible steps that no single policy check catches.

We propose a structural alternative: design the system so that the *types* of evidence-lane outputs and authority-lane inputs are **disjoint by construction**. Not "disjoint because a policy forbids mixing them" --- disjoint because the coproduct structure prevents an existing residual terminal from being identified with an authority terminal value. Within this terminal-type discipline, residual terminalization maps to the residual summand $\operatorname{inr}(r)$, which cannot be evaluated as an authority terminal $\operatorname{inl}(a)$. While this constructor disjointness prevents identifying a residual terminal value with an authority certificate, it does not by itself prevent callers from constructing separate, newly minted authority records; that boundary requires an explicit operational gate.

### 1.3 The Separation Theorem (preview)

This paper establishes that such a structural separation exists and is machine-checkable. In the Layered Authority Framework (General Theory of Layered Authority) tower, a six-layer architecture for finite verification systems:

- The **evidence lane** (Obstruction Evidence Lane: layers 1--3) detects defects, classifies them into a repair quotient $Q^1$, and records survivors.
- The **authority lane** (Descent Authority Lane: layers 4--5) certifies results via finite descent, compares them, and closes the verification.
- The **terminal layer** (Layer 6: $\Omega_{\Lambda\Omega}$, Residual Closure) classifies residual closures into $\mathbb{T}_{\mathrm{res}} + \mathbb{F}_{\mathrm{res}}$.
- The **firewall** between them enforces: $[q] \in Q^1 \not\Rightarrow \mathsf{Auth}$. Evidence is never authority.

The pointwise form of this separation --- that no residual outcome can inhabit the authority terminal type --- is proven in a small axiom-free Lean 4 kernel (bundled in `lean4/ResidualNonCreation.lean`; §3.3, Reproducibility). The categorical form (no natural transformation from the residual-closure functor to the authority functor) is a named conditional on a prose reduction that we disclose and defer to a companion paper.

We illustrate the firewall in §4 on an internal audit of a Kaggle competition solver that attempted exactly the self-certification pattern described above (pending public reproducibility artifacts). Under the reported audit conditions, the recorded authority gate reported no authority promotion. The solver's baseline score was treated as diagnostic output, not certified authority.

### 1.4 What this paper is not

This paper does not claim that the Layered Authority Framework tower is the only way to achieve structural separation, nor that structural separation alone suffices for AI safety. It claims one thing: that in this architecture, residual terminalization produces an outcome in the residual summand that cannot be identified with an authority terminal at the pointwise level, machine-checked; it is illustrated on an internal audit case (pending public reproducibility artifacts), not empirically validated. The honest-scope section (§5) lists every open item, including the irreducible trust root (C4: the replay-checker itself must be externally audited) and the categorical extension that remains prose.

## 2. Two-Lane Architecture: Evidence vs. Authority

### 2.1 Five primitives

The Layered Authority Framework tower is built from five primitive operations, each corresponding to a stage in the detection and resolution of defects in a finite system. We state them as definitions here; the compression theorem is an imported spine dependency typed `[VERIFIED, CONDITIONAL + hypotheses]` on the versioned canonical spine.

**Definition 2.1 (Five Primitives).** Let $(X, \partial)$ be a finite system with boundary operator $\partial$. The five primitives are:

1.  **Difference** $C^1$: the space of 1-cochains measuring local defects. A defect is a discrepancy between a direct computation and a pasted (composed) computation: $\delta_b := \text{direct}_b - \text{pasted}_b$ where defined. Definition, not a theorem.
2.  **Repair** $d^0$: the 0-coboundary operator. A defect in $\text{im}(d^0)$ is *exact* --- it can be repaired by adjusting a 0-cochain (a local gauge choice). Definition, not a theorem.
3.  **Quotient** $Q^1 := C^1 / \text{im}(d^0)$: the repair quotient. A class $[q] \in Q^1$ is a defect modulo repairs --- an obstruction modulo local gauge choice that may or may not be closed under $d^1$. (Only nonzero classes in first cohomology $H^1 = \ker d^1 / \text{im}\,d^0$ certify non-repairability). Definition, not a theorem.
4.  **Closure** $d^1$: the 1-coboundary operator. A 1-cochain $c$ with $d^1 c = 0$ is *closed* --- it satisfies the global consistency condition. The quotient of closed cochains by exact ones gives the first cohomology $H^1 = \ker d^1 / \text{im}\,d^0$. Definition, not a theorem.
5.  **Authority** $\Pi^\sharp$: the terminalizer. A terminalizer certificate is evidence that a finite descent process has converged --- that the system has been verified against all relevant checks and the result is stable. Authority requires *external* evidence (a verified replay, a descent witness), not the defect data itself. Definition at the structural level; realization remains conditional on C4 (§5).

**Theorem 0.1** (Compression). `[VERIFIED, CONDITIONAL + hypotheses]` Every operation in the Layered Authority Framework tower factors through these five primitives, assuming the versioned canonical spine proof of §0.1. The factorization is unique up to the equivalence induced by $Q^1$. This paper imports that theorem; it does not re-prove it.

### 2.2 The evidence lane (Obstruction Evidence Lane)

The first three primitives --- Difference, Repair, Quotient --- form the **evidence lane**, governed by the General Theory of Finite Obstruction Calculus (Obstruction Evidence Lane). This lane *detects and classifies* defects but grants no authority:

- **Layer 1** ($\Omega_\partial$, Obstruction Evidence Lane): Detect defects. Compute $C^1$, identify exact repairs ($\text{im}\,d^0$), form the quotient $Q^1$. Classify each defect into one of three cohomological terminals --- exact repair, stabilized survivor, or open obstruction --- with **refusal / NoRule as a fourth routing terminal** (a defect may be routed out rather than classified; the cohomological part is three-way, the routing outcome is not a fourth cohomology class).
- **Layer 2** ($\Omega_\chi$, Transition Invariant Reindexing): Transport defect classifications across certified transitions. If a system is modified (a code change, a parameter update), reindex the obstruction invariants.
- **Layer 3** ($\Omega_O$, Diagnostic Composition Layer): Compare and compose obstruction diagnostics. Build a complete picture from partial observations.

The output of the evidence lane is a **classified residual**: a defect class $[q] \in Q^1$ together with its terminal classification. This output is *evidence* --- it says what was found. It is not *authority* --- it does not say the system is correct.

### 2.3 The authority lane (Descent Authority Lane)

The last two primitives --- Closure and Authority --- form the **authority lane**, governed by the General Theory of Finite Descent Authority (Descent Authority Lane). This lane *certifies* results:

- **Layer 4** ($\Omega_A$, Descent Authority Lane): Certify via finite descent. A descent witness is a terminating chain of checks, each reducing the verification problem to a smaller one, bottoming out at a base case. The descent must be *external* to the evidence lane --- it cannot reuse the defect data as its own witness.
- **Layer 5** ($\Omega_\kappa$, Finite-Shadow Approximation): Continuum finite-shadow. Verify that the finite approximation faithfully represents the system.

The terminal layer ($\Omega_{\Lambda\Omega}$, Residual Closure Layer) classifies residual closures --- what remains after all detection and repair. Its output lands in $\mathbb{T}_{\mathrm{res}} + \mathbb{F}_{\mathrm{res}}$ (residual classes or typed failures), structurally disjoint from the authority terminal $\mathbb{T}_{\mathsf{auth}}$.

### 2.4 The firewall

The two-lane architecture:

``​` text
  EVIDENCE / RESIDUAL CLOSURE                         AUTHORITY / DESCENT
  ┌─────────────────────────────────────────┐         ┌─────────────────────────────────────────┐
  │ Layer 1: Ω_∂ (Obstruction Evidence)     │         │ Layer 4: Ω_A (Descent Authority Lane)   │
  │  Detect defects, compute C¹, Q¹         │         │  Finite descent, external witness       │
  ├─────────────────────────────────────────┤         ├─────────────────────────────────────────┤
  │ Layer 2: Ω_χ (Transition Reindexing)    │         │ Layer 5: Ω_κ (Finite-Shadow Approx.)    │
  │  Transport across transitions           │         │  Continuum shadow                       │
  ├─────────────────────────────────────────┤         └────────────────────┬────────────────────┘
  │ Layer 3: Ω_O (Diagnostic Composition)   │                              │
  │  Compare / compose diagnostics          │                              │
  ├─────────────────────────────────────────┤                              │
  │ Layer 6: Ω_ΛΩ (Residual Closure Layer)  │                              │
  │  Residual closure classification        │                              │
  └────────────────────┬────────────────────┘                              │
                       │                                                   │
                       ▼                                                   ▼
                𝕋_res + 𝔽_res                                           𝕋_auth
                (inr summand)                                           (inl summand)
                       │                                                   │
                       └───────────────── FIREWALL ────────────────────────┘
                                      [q] ∈ Q¹ ⇏ Auth
                                  Sum.inr ≠ Sum.inl
``​`

The boundary between evidence and authority is enforced by the **firewall invariant**:

**Definition 2.2 (Authority, canonical §II.2).** For a layer $S$ and object $x$:

$$\mathsf{Authority}_S(x) := \Sigma(t : \mathbb{T}_{\mathsf{auth}})(\Pi^\sharp_S(x) = \mathsf{inl}(t) \wedge \mathsf{IsAuth}_S(t))$$

where $\mathsf{IsAuth}_S$ is a seven-guard predicate requiring: (1) a verified replay hash, (2) matching replay, (3) terminalizer present, (4) exhaustive search ($\kappa = 0$), (5) zero defect ($\delta = 0$), (6) descent witness, and (7) replay freshness. This is a well-formed Σ-record definition, not a theorem. **Ownership (Descent Authority Lane/Layered Authority Framework split):** the Authority *type*, $\mathsf{IsAuth}$, and the descent-packet data are **Descent Authority Lane-owned and imported here** (canonical §II.2); this paper does not mint them. What this paper contributes is the Layered Authority Framework-side **non-promotion rule** --- that the residual lane cannot reach the authority summand --- plus its terminalization discipline. Finite Obstruction Calculus/Obstruction Evidence Lane diagnoses and routes; it mints no authority.

> **Guard-scope firewall --- $\mathsf{IsAuth}_S$ (seven guards) and the mechanized `IsGuardedAuth`.** The Lean kernel at `lean4/ResidualNonCreation.lean` formalizes both the raw coproduct separation (over freely inhabited `AuthEvidence`) and the full seven-guard operational predicate $\mathsf{IsAuth}_S$ (over `GuardedAuthEvidence` requiring proof of `AllGuardsPass`). Theorem `is_auth_s_factors_through_is_auth` mechanizes **PL-024-7**, proving that operational authority $\mathsf{IsAuth}_S$ factors through structural summand authority. Furthermore, the typed component bridge shows that any non-repairable obstruction in the discrete diagnostic cochain complex ($[c] \neq 0$ in $Q^1 = C^1 / \operatorname{im} d^0$) is mapped to a residual terminal that cannot inhabit the authority summand and strictly falsifies the truthful `deltaZero` guard.

The firewall invariant states:

> **No transport, realization, descent-repair, or feedback inhabits the authority summand.** (Canonical L932)

In particular, for any cohomology class $[q] \in Q^1$: $[q] \in Q^1 \not\Rightarrow \mathsf{Auth}$. Evidence is never authority. This is the Separation Theorem, proven pointwise in §3.

### 2.5 Which authority --- scoping $\mathsf{Auth}$ (Layered Authority Framework)

`[SCOPE FENCE]` "Authority" is not one thing, and this paper does not earn all of it. Every unqualified use of $\mathsf{Auth}$, "authority", or "certified" in this paper is to be read at exactly one of the following scopes:

  ---------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------
  Scope                         Meaning                                                                                                                                                                                    Status in this paper
  ----------------------------- ------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------ --------------------------------------------------------------------------------------------------------------------------------------------
  **ContractAuthority**         The declared contract/packet schema was satisfied: the terminal carries the fields the contract names.                                                                                     **In scope.** This is what $\mathbb{T}_{\mathsf{auth}}$ and the Def 2.2 Σ-record encode.

  **VerifierScopedAuthority**   The declared verifier, on its declared inputs and within its declared evidence ceiling, reports the seven guards met. Sound only relative to that verifier --- the C4 trust root (§5.3).   **In scope, and the strongest scope this paper reaches.**

  **SemanticAuthority**         The certified proposition is *true of the world* --- "the answer is correct."                                                                                                              **NOT AVAILABLE.** Requires a declared semantic adapter. **No semantic adapter is declared in this paper**, so no result here licenses it.
  ---------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------

This distinction is load-bearing for §1.1 and §4: the self-authorization failure mode is precisely a silent slide from VerifierScopedAuthority ("survived my filter") to SemanticAuthority ("certified correct"). The firewall of §3 blocks a *different*, narrower promotion --- residual → authority summand --- and blocks it *structurally*. It does **not** convert VerifierScopedAuthority into SemanticAuthority, and no amount of exact repair, replay, or diagnostic success does either (Layered Authority Framework non-promotion). A passing verifier means the checks passed; it does not mean the claim is true. §4's Kaggle case illustrates the two distinct stages: before adversarial review, unverified flags passed the inadequate operational checks on asserted inputs; subsequent out-of-band review caught the missing truth tables and non-independent evaluator, after which the authority route refused promotion.

## 3. The Separation Theorem (Pointwise)

### 3.1 Theorem statement

**Theorem 3.1 (Separation / Firewall, pointwise form).** `[VERIFIED]`

Let the terminal type split as $\mathbb{T} = \mathbb{T}_{\mathsf{auth}} \oplus (\mathbb{T}_{\mathrm{res}} + \mathbb{F}_{\mathrm{res}})$, where $\mathbb{T}_{\mathsf{auth}}$ is the authority terminal type carrying terminalizer evidence, and $\mathbb{T}_{\mathrm{res}} + \mathbb{F}_{\mathrm{res}}$ collects every residual outcome (classified residual cohomology classes and typed closure/absorption failures). Define:

- $\mathsf{IsAuth}(t) :\equiv \exists\, e : \mathbb{T}_{\mathsf{auth}},\ t = \mathsf{inl}\,e$
- $\mathrm{residualTerminal}(r) := \mathsf{inr}\,r$

Then for every residual outcome $r$:

$$\neg\,\mathsf{IsAuth}(\mathrm{residualTerminal}(r))$$

That is: no residual terminal is an authority terminal. The injection images within the ambient terminal type $\mathbb{T}$ have empty intersection: $\operatorname{im}(\mathsf{inl}) \cap \operatorname{im}(\mathsf{inr}) = \varnothing$.

This (the **Pointwise Coproduct Separation Theorem**) is a theorem about systems that adopt this terminal-type discipline. It does not claim that every verification architecture must use this coproduct; it demonstrates that, once the authority and residual terminals are separated by this coproduct, residual-to-authority promotion is type-refused in this model. The conditional categorical form --- no natural transformation $\Omega_{\Lambda\Omega}\Rightarrow\mathsf{Auth}$ under the functor category restriction and component factorization of §3.7 --- is the **Categorical Firewall Theorem**; this restriction is scoped as an interface routing policy on terminal types (noting that constructor disjointness alone without category restrictions does not exclude natural transformations between constant singleton functors).

### 3.2 Proof

The proof is a single application of **coproduct-constructor disjointness** --- the standard HoTT / type-theoretic fact that the two injections of a binary coproduct have disjoint images. In Lean 4, this is `Sum.noConfusion`: given `Sum.inr r = Sum.inl e`, derive `False`.

Suppose for contradiction that $\mathsf{IsAuth}(\mathrm{residualTerminal}(r))$ holds. Then there exists $e : \mathbb{T}_{\mathsf{auth}}$ such that $\mathrm{residualTerminal}(r) = \mathsf{inl}\,e$. But $\mathrm{residualTerminal}(r)$ is definitionally equal to $\mathsf{inr}\,r$, so we have $\mathsf{inr}\,r = \mathsf{inl}\,e$ --- a constructor clash. This is `False` by `Sum.noConfusion`. $\square$

**Consequence (Theorem 3.2).** `[VERIFIED, CONDITIONAL + hypotheses]` If the residual layer is inhabited (any residual outcome $r_0$ exists --- and residuals do exist), then the authority-extracting dependent family $\prod_r \mathsf{IsAuth}(\mathrm{residualTerminal}(r))$ is uninhabited:

$$\exists\, r_0 : \mathsf{ResidualOutcome} \implies \Big(\forall\, r,\ \mathsf{IsAuth}(\mathrm{residualTerminal}(r))\Big) \to \mathsf{False}$$

This is the immediate consequence of Theorem 3.1: instantiate the quantified statement at $r_0$.

### 3.3 Lean 4 kernel --- verbatim listing

The following is the self-contained Lean 4 kernel, bundled directly in this deposit under `lean4/ResidualNonCreation.lean` (and historically developed in `GTTA14_ResidualNonCreation.lean`). It compiles under standard Lean 4 with zero external dependencies and zero errors, and in-file `#print axioms` reports **no axioms** for every theorem --- the proofs are fully constructive, using only definitional equality and constructor disjointness. (Verified build and axiom report: see Reproducibility.)

``​` lean
/-!
## Residual Non-Creation and Terminal Disjointness

Formal verification of the Pointwise Coproduct Separation Theorem:
In a binary coproduct terminal type `Terminal := AuthEvidence ⊕ ResidualOutcome`,
residual terminals mapped via `Sum.inr` cannot inhabit the authority summand `Sum.inl`.

Namespace: `OmegaCore.ResidualClosureLayer`
Axioms: None (fully constructive, `#print axioms` reports no axioms).
-/

namespace OmegaCore.ResidualClosureLayer

/-- Authority terminal type `𝕋_auth`. An authority terminal carries terminalizer evidence. -/
structure AuthEvidence where
  packetId : String
  terminalizerId : String
  replayable : Bool
  deriving DecidableEq, Repr

/-- The residual terminalizer codomain `𝕋_res + 𝔽_res`: either a classified residual
    cohomology class (`residualClass`) or a typed closure/absorption failure (`residualFailure`).
    It contains no authority evidence by construction. -/
inductive ResidualOutcome where
  | residualClass : String → ResidualOutcome
  | residualFailure : String → ResidualOutcome
  deriving DecidableEq, Repr

/-- The global terminal type: authority terminals `⊕` residual outcomes.
    `inl` is the `𝕋_auth` summand, `inr` is the disjoint `𝕋_res + 𝔽_res` summand. -/
abbrev Terminal : Type := AuthEvidence ⊕ ResidualOutcome

/-- Authority predicate on a terminal: it lies in the `𝕋_auth` summand. -/
def IsAuth (t : Terminal) : Prop := ∃ e : AuthEvidence, t = Sum.inl e

/-- The residual terminalizer: every residual object terminalizes into the
    disjoint `inr` summand `𝕋_res + 𝔽_res`. -/
abbrev residualTerminal (r : ResidualOutcome) : Terminal := Sum.inr r

/-- Pointwise Coproduct Separation Theorem (Theorem 3.1):
    Residual terminalization produces a value in the residual summand and
    cannot identify that value with an authority terminal. -/
theorem residual_not_auth (r : ResidualOutcome) : ¬ IsAuth (residualTerminal r) := by
  intro h
  cases h with
  | intro e he =>
    have he' : (Sum.inr r : Terminal) = Sum.inl e := he
    contradiction

/-- Authority extractor dependent family over all residual outcomes. -/
abbrev AuthExtractor : Prop := ∀ (r : ResidualOutcome), IsAuth (residualTerminal r)

/-- Dependent-Family Emptiness (Theorem 3.2):
    Once the residual layer is inhabited (any residual object `r0` exists),
    the authority-extracting dependent family `AuthExtractor` is uninhabited. -/
theorem nat_residual_auth_empty (r0 : ResidualOutcome) : AuthExtractor → False := by
  intro α
  exact residual_not_auth r0 (α r0)

/-- Positive restatement: the only lawful inhabitant of `𝕋_auth` carries
    terminalizer evidence, never the residual terminalizer's output. -/
theorem authority_only_via_evidence (t : Terminal) (h : IsAuth t) :
    ∃ e : AuthEvidence, t = Sum.inl e := h

/-- Concrete finite witness proving inhabitation of `ResidualOutcome`. -/
def residualWitness : ResidualOutcome :=
  ResidualOutcome.residualClass "q42"

/-- Unconditional emptiness of the authority extractor family via concrete witness. -/
theorem authExtractor_empty : AuthExtractor → False :=
  nat_residual_auth_empty residualWitness

#print axioms residual_not_auth
#print axioms nat_residual_auth_empty
#print axioms authority_only_via_evidence
#print axioms authExtractor_empty

end OmegaCore.ResidualClosureLayer
``​`

### 3.4 Walkthrough

For readers unfamiliar with Lean 4, we annotate the key definitions:

  ----------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------
  Lean construct                          Mathematical object                                       Role in the proof
  --------------------------------------- --------------------------------------------------------- --------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------
  `structure AuthEvidence`                $\mathbb{T}_{\mathsf{auth}}$                              Authority terminal type. Carries `packetId`, `terminalizerId`, `replayable` --- terminalizer evidence fields.

  `inductive ResidualOutcome`             $\mathbb{T}_{\mathrm{res}} + \mathbb{F}_{\mathrm{res}}$   Residual terminalizer codomain. Two constructors: classified residual (`residualClass`) and typed failure (`residualFailure`). Contains no authority evidence.

  `abbrev Terminal`                       $\mathbb{T}$                                              The global terminal type: `AuthEvidence ⊕ ResidualOutcome`. The `⊕` is Lean's `Sum` type --- a binary coproduct with injections `Sum.inl` and `Sum.inr`.

  `def IsAuth`                            $\mathsf{IsAuth}(t)$                                      The authority predicate: $t$ lies in the `inl` (authority) summand.

  `abbrev residualTerminal`               $\mathrm{residualTerminal}(r)$                            Maps every residual into the `inr` summand. Declared `abbrev` (not `def`) so Lean can see through it during type-checking.

  `theorem residual_not_auth`             Theorem 3.1                                               **The co-inhabitation witness.** Proof: assume `IsAuth (residualTerminal r)`, obtain `e` and equality `inr r = inl e`, derive `False` by `contradiction` (constructor disjointness).

  `theorem nat_residual_auth_empty`       Theorem 3.2                                               **Firewall consequence.** Given any inhabitant `r0`, instantiate `residual_not_auth r0` at the quantified statement's witness.

  `theorem authority_only_via_evidence`   Positive form                                             The only inhabitants of $\mathsf{IsAuth}$ carry terminalizer evidence --- tautological but clarifying.
  ----------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------

**What `#print axioms` reports:** Nothing. All theorems depend on zero axioms --- not `propext`, not `Classical.choice`, not `Quot.sound`. The proof is fully constructive.

### 3.5 Worked reproducible finite example

`[VERIFIED]` The smallest concrete replay uses one authority packet and one residual class. In the global terminal type, the authority packet lands in `Sum.inl`; the residual class lands in `Sum.inr`. The theorem says the second row cannot be read as the first row.

  ---------------------------------------------------------------------------------------------------------------------------------------
  Row               Data                                                                         Terminal constructor   Authority?
  ----------------- ---------------------------------------------------------------------------- ---------------------- -----------------
  1                 `AuthEvidence(packetId = "A17", terminalizerId = "T3", replayable = true)`   `Sum.inl`              yes

  2                 `ResidualOutcome.residualClass "q42"`                                        `Sum.inr`              no
  ---------------------------------------------------------------------------------------------------------------------------------------

Reproducible Lean replay (executable against `lean4/ResidualNonCreation.lean`):

``​` lean
open OmegaCore.ResidualClosureLayer

#check residual_not_auth

example :
    ¬ IsAuth
      (residualTerminal
        (ResidualOutcome.residualClass "q42")) :=
  residual_not_auth
    (ResidualOutcome.residualClass "q42")

#print axioms residual_not_auth
``​`

Expected result: Lean accepts the `example`, and the axiom report for `residual_not_auth` is empty. This is the finite worked instance behind the informal firewall slogan: `q42` may be diagnostic evidence, but its terminal constructor is `Sum.inr`, not `Sum.inl`.

Expected result: Lean accepts the `example`, and the axiom report for `residual_not_auth` is empty. This is the finite worked instance behind the informal firewall slogan: `q42` may be diagnostic evidence, but its terminal constructor is `Sum.inr`, not `Sum.inl`.

### 3.6 Companion kernels

Two additional Lean files establish the same structural separation at other layers of the tower:

**`OmegaCosmology/Primitives/AuthorityNonPromotion.lean` (Descent Authority Lane lane, 109 lines).** `[VERIFIED, CONDITIONAL + H-noEv]` Models `FormalStructure` (five constructors: `structureDerived`, `formalModelValid`, `possibleTask`, `branchRepresentation`, `ruleGeneratesPatterns`) and `AuthorityTerminal` (single constructor `sealed : TerminalizerEvidence → AuthorityTerminal`). Verifies `no_formal_to_authority_when_no_terminalizer` (L77-82): under hypothesis **H-noEv** := `TerminalizerEvidence → False`, no function `FormalStructure → AuthorityTerminal` exists. This is a hypothesis-gated function-emptiness result over **separate types** (not a coproduct), modeling the Descent Authority Lane lane's requirement that authority demands external descent evidence.

> **Vacuity disclosure (scope of this lemma).** `TerminalizerEvidence` is the raw record `{packetId : String, terminalizerId : String, replayable : Bool}`, which is **trivially inhabited** (e.g. `⟨"", "", false⟩`). Hypothesis **H-noEv** is therefore **unsatisfiable for this record type**, and the lemma is **vacuously true**: it constrains no system that can actually be built. The kernel's own header records the same limitation ("the original `TerminalizerEvidence` record is raw and easily inhabited; the non-promotion lemmas over it are therefore hypothesis-gated"). We retain the lemma as a *type-design statement* --- it shows the intended shape of the Descent Authority Lane gate --- and explicitly **do not** read it as a firewall theorem. A non-vacuous Descent Authority Lane lemma requires a terminalizer-evidence type whose inhabitation is itself gated by verified replay/descent rather than by free strings and booleans; the file's `VerifiedTerminalizerEvidence` lane is a step toward that shape but is **not** yet non-vacuous either (its `Prop`-valued fields are inhabitable by `True`). Tracked as **PL-024-6**.

**`OmegaCosmology/Primitives/TerminalDisjointness.lean` (Obstruction Evidence Lane terminals, 24 lines).** `[VERIFIED]` Models the Obstruction Evidence Lane terminals: `exactRepair`, `stabilizedSurvivor`, `openObstruction`, `refusal`. Verifies disjointness of `exactRepair` from each other terminal (`exactRepair ≠ stabilizedSurvivor`, `exactRepair ≠ openObstruction`, `exactRepair ≠ refusal`) by `contradiction` (L14-16). Scope notes: (i) only the `exactRepair` boundary is checked --- the remaining pairs (`stabilizedSurvivor ≠ openObstruction`, etc.) are not proven; (ii) `classify_unique` is the trivial single-valuedness of a function (`rfl` plus `symm`, holding for *any* function into *any* type), **not** a substantive uniqueness-of-classification result; (iii) this kernel is terminal-**internal** --- it does not reference $\mathbb{T}_{\mathsf{auth}}$. The cross-lane separation is established by `GTTA14_ResidualNonCreation.lean`.

> **Trichotomy note (Finite Obstruction Calculus vocabulary).** The cohomological classification is three-way --- exact repair, stabilized survivor, open obstruction. `refusal` is a **fourth routing/terminal outcome** (NoRule), not a fourth cohomology class; the kernel above carries it as a fourth constructor accordingly. Where this paper says "trichotomy", it names the three-way cohomological part only.

### 3.7 Scope caveat

The Lean kernel models a **dependent family**, not a **categorical natural transformation**. It verifies that the family $\prod_r \mathsf{IsAuth}(\mathrm{residualTerminal}(r))$ is empty --- no function can extract authority from residual terminals. It does **not** formalize functors, object-maps, or naturality squares.

The categorical statement $\operatorname{Nat}(\Omega_{\Lambda\Omega}, \mathsf{Auth}) = \varnothing$ (no natural transformation from the residual-closure functor to the authority functor) follows by §V.2's **prose reduction**: the residual-closure layer carries no descent functor $D$ and no verifier $V$, so any would-be transformation must factor through the dependent family, which is empty. If a forgetful component map $U : \operatorname{Nat}(\Omega_{\Lambda\Omega}, \mathsf{Auth}) \to \prod_r \mathsf{IsAuth}(\mathrm{residualTerminal}(r))$ is constructed under H3, then the Lean-proven emptiness of the dependent family forces $\operatorname{Nat}(\Omega_{\Lambda\Omega}, \mathsf{Auth})$ empty (a total map into $\varnothing$ has empty domain). Constructing this reduction is the named conditional step **PL-024-1**; it is not mechanized here. The residual is the **named prose hypothesis H3** (canonical Theorem V.2, L3478-3492; the three bullets at L3482-3484) plus that construction, not a missing coherence condition.

This honest gap is the primary target for Paper B (§5.3).

### 3.8 Mechanization of the Seven Operational Guards and Typed Component Bridge

To discharge the open obligations **PL-024-7** and the typed bridge requirement of **PL-024-1**, `lean4/ResidualNonCreation.lean` formalizes:

1.  **The Seven Operational Guards ($\mathsf{IsAuth}_S$):**

    ``​` lean
    structure SevenGuards where
      validHash : Bool
      replayMatches : Bool
      terminalizerPresent : Bool
      kappaZero : Bool
      deltaZero : Bool
      descentWitness : Bool
      replayFresh : Bool

    def AllGuardsPass (g : SevenGuards) : Prop :=
      g.validHash = true ∧ g.replayMatches = true ∧ g.terminalizerPresent = true ∧
      g.kappaZero = true ∧ g.deltaZero = true ∧ g.descentWitness = true ∧ g.replayFresh = true
    ``​`

2.  **Guarded Evidence and Guard Factorization:** Authority evidence `GuardedAuthEvidence` requires a proof of `AllGuardsPass guards`, preventing unchecked construction. Theorem `is_auth_s_factors_through_is_auth` shows that operational authority $\mathsf{IsAuth}_S$ implies structural summand membership $\mathsf{IsGuardedAuth}$.

3.  **Discrete Diagnostic Cochain Complex:** Given a finite cell topology, 0-cochains $C^0 := V \to \mathbb{Z}$ (vertex potentials) and 1-cochains $C^1 := E \to \mathbb{Z}$ (edge transition discrepancies) are connected by the discrete coboundary $d^0 s(e) := s(\mathrm{tgt}(e)) - s(\mathrm{src}(e))$. Exact repair is defined by $\operatorname{IsCoboundary}(c) := \exists s, d^0 s = c$. Non-repairable obstructions are defined by non-zero classes in $Q^1 = C^1 / \operatorname{im} d^0$, i.e., $\operatorname{IsObstruction}(c) := \neg \operatorname{IsCoboundary}(c)$.

4.  **Typed Component Bridge Theorems:**

    - **Bridge Mutual Exclusion (`bridge_mutual_exclusion`):** The canonical diagnostic route $\mathcal{R}(c)$ into $\operatorname{Sum.inr}$ and the guarded authority route $\Pi^\sharp(e)$ into $\operatorname{Sum.inl}$ have strictly disjoint images.
    - **Zero Authority on Diagnostic Route (`bridge_diagnostic_carries_no_authority`):** Diagnostic terminals carry zero authority under both $\mathsf{IsGuardedAuth}$ and $\mathsf{IsAuth}_S$.
    - **Obstruction Guard Refusal (`obstruction_cannot_pass_truthful_guards`):** For any non-repairable obstruction cochain, no evidence whose `deltaZero` guard is truthful can satisfy `AllGuardsPass`.
    - **Cochain Bridge Disjointness (`cochain_bridge_obstruction_disjoint`, `cochain_bridge_obstruction_not_auth_s`):** Obstructed cochains mapped via the diagnostic bridge cannot inhabit the authority summand or satisfy $\mathsf{IsAuth}_S$.

All theorems are verified axiom-free in Lean 4 without custom axioms (`#print axioms` empty).

## 4. Worked Negative Instance: The Laundered Survivor (Internal Audit --- Pending Public Reproducibility)

### 4.1 Setup: a Kaggle solver claims certification

We illustrate the firewall on a live internal system (an internal audit, not a public empirical validation --- see the section title and §5): a Kaggle competition solver for Boolean function identification. The solver (`BitwiseSolver`) enumerates candidate rules as AST (abstract syntax tree) expressions up to a declared bound (depth $\leq 4$, nodes $\leq 8$), deduplicates by truth table, filters candidates against training examples, and reports survivors. The solver's internal theorem --- the `AstShiftExprBoundedReplayKernelTheorem` --- claims four properties:

1.  Canonical survivor enumeration is complete.
2.  Replay checks all examples.
3.  Singleton query output is preserved by the certificate.
4.  The independent replay kernel evaluates the same normal forms as the candidate enumerator.

If all four held, the solver's output could plausibly be promoted to authority: "the answer is certified because the enumeration is exhaustive, the replay is complete, the output is determinate, and an independent evaluator agrees." This is exactly the self-certification pipeline that the firewall is designed to block.

### 4.2 The adversarial review

An adversarial code review (the "CC1" review, conducted against the shipped source) attacked all four clauses. Two are reported by internal audit as refuted, pending public artifacts:

**Clause 4 --- INTERNAL-AUDIT CLAIM, OPEN UNTIL ARTIFACT ATTACHED (no independent evaluator).** `OPEN` The "public replay boundary" `candidate_rules_for_replay` is reported by the internal audit as a one-line delegate to `_candidate_rules` --- the same internal method, hitting the same process-global singleton rule library. There is no second code path. An "independent verifier" that calls this boundary re-executes the identical enumerator. This is textbook replay self-certification. Public promotion requires the audit artifact, command, and output hash listed in Reproducibility.

Furthermore, the "normal form" is never evaluated. `AnfAstRule.apply` is `self.tt_bytes[value & 0xFF]` --- a truth-table lookup, not a tree evaluation. The composite expression types (`UnaryExpr`, `BinaryExpr`, `TernaryExpr`) define no `eval` method. The canonical s-expression is decorative: a bug in the vectorized truth-table computation (`op_shl`, `op_shr`, `op_xor`) would silently desync the printed expression from the applied function, and nothing in the pipeline can detect it.

**Clause 1 --- INTERNAL-AUDIT CLAIM, OPEN UNTIL ARTIFACT ATTACHED (incomplete enumeration).** `OPEN` The enumerator `build_expr8_library` is reported by the internal audit to deduplicate by truth table at every node-count step, keeping only the single lowest-cost representative. The DP then composes only from kept representatives. When a function's minimum-node representative is deeper than an alternative realization, composing through the deep representative exceeds the depth bound, and the parent function is never built --- even though a shallower, higher-node-count subexpression would have kept both within bounds. A Pareto-complete reference enumerator (retaining the full `(node_count, depth)` frontier per truth table) finds **233 in-bound truth tables missing from the shipped library** (25,535 shipped vs. 25,768 Pareto-complete), of which **213 have shift-realizable in-bound expressions**. `search_exhaustive = True` is therefore false for this family. Public promotion requires the audit artifact, command, and output hash listed in Reproducibility.

**Clause 2 --- UNATTACKED IN AUDIT.** The example-filtering loop genuinely checks all supplied examples under the internal audit protocol. `[INTERNAL-AUDIT CLAIM]`

**Clause 3 --- MISLEADING.** `[INTERPRETIVE]` Query determinacy (the survivors agree on the query input) is internal consistency, not correctness. The audit's own `verdict()` returns NO-GO when label mismatches occur, proving determinate-but-wrong is a live possibility.

Additionally, membership in the `ast_shift_expr` class is a **cost-tiebreak artifact**: the class is defined by string-matching `shl:1`/`shr:1` on the canonical s-expression, but which spelling wins the tiebreak depends on lexicographic ordering (`"rotl" < "shl"`). Functions with genuine in-bound shift realizations are evicted when a rotation spelling wins. The class is not **quotient-saturated** --- it is not closed under the truth-table equivalence the pipeline quotients by.

### 4.3 What the firewall did

Under the reported audit conditions, the authority gate reported `authority_certifiable = 0` for the bit family --- and for several others (unit, gravity) where similar defects were found. The 46.67% baseline accuracy was reported as honest diagnostic output, not as a certified result. No row was promoted to `ExactRuleDerived` or `UniqueOutputDerived`.

This is consistent with the firewall discipline, but is not public empirical validation until the audit artifacts are attached. Chronologically, the internal audit records reflect two distinct stages: before adversarial review, unverified flags (including hardcoded search exhaustiveness) passed the inadequate operational checks on asserted inputs; subsequent out-of-band review (CC1) revealed the missing 233 truth tables and lack of an independent evaluator. When evaluated with these corrected inputs, the authority route refused promotion, routing the defect into a residual class.

### 4.4 The counterfactual

A system without the firewall --- where evidence can promote itself to authority --- would have:

1.  Accepted `search_exhaustive = True` at face value (it is a field on solver output, not independently verified).
2.  Treated the determinate query output as certified.
3.  Shipped a 46.67% accuracy result as "verified."
4.  Never detected the 233 missing truth tables, the absent evaluator, or the tiebreak-dependent class membership.

The firewall converts this from an informal assumption to a structural distinction: residual terminalization produces an outcome in the residual summand, which cannot be identified with an authority terminal under constructor disjointness.

### 4.5 The repeated-demotion pattern

The bit family's ast_shift_expr is not an isolated case. The same firewall blocked authority promotion for the unit family and the gravity family, where analogous defects were found (the underlying math was wrong in each case, and the evidence lane correctly classified the defects as unresolved). The pattern is: **the firewall holds precisely where it should --- on families where the solver's claims do not survive adversarial review**. `[INTERPRETIVE]` Under the reported audit conditions this is consistent with the separation being operationally load-bearing; it is not a public demonstration of it, since the two load-bearing clause refutations (clauses 1 and 4) remain `OPEN` pending the artifacts listed in Reproducibility.

## 5. Honest Scope

This section is the paper's integrity anchor. We state precisely what is proven, what is conditional, and what is irreducible. Every item corresponds to a finding in the adversarial synthesis that attacked this paper's claims (16-agent swarm, `firewall_separation_attack.md`).

### 5.1 What is proven (axiom-free)

Pointwise separation: $\neg\,\mathsf{IsAuth}(\mathrm{residualTerminal}(r))$ --- where `IsAuth` is **summand membership**, not Def 2.2's seven guards

Status: `[VERIFIED]`. Lean file (current path): `lean4/ResidualNonCreation.lean`. Theorem: `residual_not_auth`.

Dependent-family emptiness: $(\forall r,\ \mathsf{IsAuth}(\mathrm{residualTerminal}(r))) \to \mathsf{False}$

Status: `[VERIFIED, CONDITIONAL + H-inhab]`. Lean file (current path): same. Theorem: `nat_residual_auth_empty`; **H-inhab**: residual layer inhabited (discharged concretely in-file by `authExtractor_empty` via `residualWitness`).

Descent Authority Lane lane, type-design statement: no `FormalStructure → AuthorityTerminal` under **H-noEv**

Status: `[VERIFIED, CONDITIONAL + H-noEv]` --- **vacuous: H-noEv is unsatisfiable** (see §3.6). Lean file (current path): `lean4/` (historical). Theorem: `no_formal_to_authority_when_no_terminalizer`; **H-noEv**: `TerminalizerEvidence → False`, unsatisfiable because the record is freely inhabited.

Obstruction Evidence Lane terminal disjointness at the `exactRepair` boundary: `exactRepair ≠ stabilizedSurvivor`, `≠ openObstruction`, `≠ refusal` (other pairs not proven)

Status: `[VERIFIED]`. Lean file (current path): `lean4/` (historical). Theorem: `terminal_disjoint_*`.

Positive form: an `IsAuth` inhabitant unpacks to a `Sum.inl` witness

Status: `[DEFINITION]`. Lean file (current path): `lean4/ResidualNonCreation.lean`. Theorem: `authority_only_via_evidence`; proved by the identity function (`:= h`) --- record unpacking, not an independent structural result.

All five are axiom-free: `#print axioms` reports no axioms for any theorem. **Bundled and verified in `lean4/ResidualNonCreation.lean`** (see Reproducibility for current instructions).

*Note on the Descent Authority Lane lane statement:* this does **not** prove that formal structures cannot promote to authority when terminalizer evidence is constructible --- and, because `TerminalizerEvidence` is freely inhabited, its hypothesis can never be discharged, so the lemma is vacuously true and carries **no** firewall force. It is retained as a statement of the *intended shape* of the Descent Authority Lane gate. The load-bearing separation in this paper is the coproduct result in row 1, which is not vacuous. Making the Descent Authority Lane lane non-vacuous is **PL-024-6**.

### 5.2 What is conditional

**5.2.1 --- Categorical $\operatorname{Nat}(\Omega_{\Lambda\Omega}, \mathsf{Auth}) = \varnothing$.** `[VERIFIED, CONDITIONAL + hypotheses]`

The categorical form --- no natural transformation from the residual-closure functor to the authority functor --- rests on the prose reduction of §V.2 (canonical Theorem V.2, L3478-3492): the residual-closure layer carries no descent functor $D$ and no verifier $V$, so any would-be transformation must factor through the dependent family (which is empty by Theorem 3.2). Note the spine states V.2 as `[CONDITIONAL (GTTA-14)]` --- "*subject to the co-inhabitation witness clause recorded in GTTA-14, this gives* $\operatorname{Nat}(\Omega_{\Lambda\Omega}, \mathsf{Auth}) = \emptyset$". This paper's Lean kernel discharges **exactly that witness clause** and no more; we additionally require the bridge $U$ below, so the position taken here is strictly more conservative than the spine's. The **naturality-square** portion reduces *conditional on constructing* the forgetful component map $U$ under H3 --- the named step **PL-024-1**, not mechanized here: given such $U$, the Lean-proven emptiness of the dependent family forces the domain empty. The gap is the named hypothesis **H3** (no $D$, no $V$) together with that construction, not a missing coherence condition. Dischargeable; primary target for Paper B.

**5.2.2 --- Four separately declared Lean authority encodings.** `OPEN`

The tower carries four separately declared encodings, with no verified common adapter:

- `ResidualClosureLayer.AuthEvidence` = `String × String × Bool` (many inhabitants)
- `QM.AuthorityTerminal.sealed` over `TerminalizerEvidence` = `String × String × Bool` (no declared adapter to `AuthEvidence`)
- `Diagnostic Composition Layer.Terminal.AuthBranch` (nullary constructor --- a singleton)
- `Layered Authority Framework.TerminalStatus.ExactAuthority` (nullary constructor --- a singleton)

A common four-way type-isomorphism is unverified (the two string/string/bool encodings are isomorphic via record wrapping, and the two singletons are isomorphic to each other, but a uniform adapter across all four is unavailable). The separation holds **per-type** (each local `IsAuth` is proven disjoint from the corresponding residual type). The **cross-type federation** --- that each local `IsAuth` factors through §II.2's single $\Sigma$-gate (canonical L1560) --- is currently carried in prose, not mechanized. This is an engineering gap, not a mathematical one: the separation theorem holds at each layer independently.

**5.2.3 --- MAJOR-3 lossy $\chi$-pentagon.** `OPEN`

The strict-pullback reindexing core of the $\mathsf{Inv}$ pseudofunctor is discharged by the pullback mapping property (hypothesis **H-pb**, Def 0.2.3.4). The lossy remainder --- the **D2 content-carrying 2-cell** for non-pullback transport --- has four missing lemmas:

- **L1:** comparison-cell well-definedness (non-identity $\gamma_{u,v}$)
- **L2:** pentagon for content-carrying $\chi$ (Def II.8.1, canonical L1778-1784)
- **L3a/L3b:** unit triangles (canonical L1789)
- **L4:** comparison-cell **naturality** --- absent from Def II.8.1 entirely; must be added before it can be discharged

At the existence level, this is irreducible-by-design: un-witnessed transitions are "not arrows of $\mathcal{L}_\Omega$" by definition (canonical L489). At the verification level, L1-L4 are a bounded open follow-on requiring Mathlib's bicategory layer. MAJOR-3 concerns the diagnostic $\mathsf{Inv}$ fibration and is **orthogonal to the firewall** --- it touches no arrow into $\mathsf{Auth}$. Paper B territory.

### 5.3 What is irreducible

**C4 --- Verifier-soundness.** `OPEN`

The replay-checker kernel --- the component that recomputes $\Pi^\sharp$ and compares replay hashes --- must be externally audited. Verifier soundness is an assumption of this development and has not been derived from the listed replay/cochain premises; C4 is **not derivable** from finite-replay determinism + terminalization totality + $d^1 d^0 = 0$ (canonical L1714-1716). It can only be **shrunk** to a small, audited replay-checker kernel whose correctness is the system's irreducible trust root.

The Kaggle case study (§4) illustrates C4 concretely: `search_exhaustive = True` was a field on solver output, not independently recomputed. The forgery was in the verifier *input*; the type-level firewall still held; the laundering was blocked by out-of-band review (the CC1 adversarial audit), **not** by the `IsAuth` guards themselves (which passed on the asserted inputs, such as the hardcoded `search_exhaustive = True`, leaving CC1 to catch the false premise). This is C4 working exactly as theorized: the type system catches category errors (evidence ≠ authority), but the correctness of what counts as evidence is the trust root.

### 5.4 Falsifiability

**Falsifiability line.** The pointwise theorem is falsified by any Lean term inhabiting `IsAuth (residualTerminal r)` for some residual `r`; the categorical theorem is falsified by a valid construction bypassing H3 or by a faithful model of the tower in which residual closure carries an authority-producing route.

This paper's central claim fails if:

- A Lean term of type `IsAuth (residualTerminal r)` can be constructed for any `r : ResidualOutcome`. (This would require a proof of `Sum.inr r = Sum.inl e`, which is `False` by constructor disjointness.)
- The coproduct structure of the terminal type is shown to be an artifact of the modeling choice rather than a faithful representation of the tower's type design. (The coproduct mirrors the §V.2 summand split; a challenge would need to show that §V.2's type assignment is wrong, not just that a different modeling is possible.)

### 5.5 Tower status

**`UNIFIED_CONDITIONAL_STRONG`** --- not `PROVED`, not `UNIFIED_EXCEPT_C4`.

`UNIFIED_EXCEPT_C4` would claim C4 is the only remaining gap. Our own evidence refutes this: at least two open items are neither C4 nor realization-side (the categorical Nat=∅ missing lemma and the MAJOR-3 lossy D2 pentagon). The honest status is: the firewall's load-bearing witness is machine-checked, the coherence core is closed, and what remains is a short, named, located list of conditionals --- none of which falsifies the spine.

## 6. Related Work and Implications

### 6.1 Related work

**Proof-carrying code (Necula, 1997).** `[STANDARD + citation]` PCC attaches machine-checkable proofs to executable code, explicitly separating an untrusted proof producer from a consumer's small trusted checker. The Layered Authority Framework firewall operates at a complementary level: rather than verifying that code satisfies a specification, the firewall provides a type-level separation preventing residual diagnostics from evaluating as authority terminals. PCC establishes "does this candidate satisfy the specification relative to the checker?"; the firewall establishes that residual terminalization lands strictly in the residual summand.

**Certified compilation (CompCert, CakeML).** `[STANDARD + citation]` Certified compilers carry a proof that compilation preserves semantics. Like PCC, this addresses correctness of a specific transformation, not the meta-question of whether the certification pipeline is self-referential. A certified-compilation pipeline would exhibit the self-authorization failure mode only if the proof-checking or authority-producing step depended on the same unaudited pipeline whose output it certifies; if the proof is checked by an independent trusted kernel, the situation is different. Where the failure mode does arise, the Layered Authority Framework firewall would catch it: the evidence-lane output (compilation diagnostics) cannot type-promote to authority-lane input (correctness certificate).

**Byzantine fault tolerance (Lamport, 1982; Castro & Liskov, 1999).** `[STANDARD + citation]` BFT addresses malicious participants in distributed consensus. The Layered Authority Framework firewall addresses a different adversary: a system that is not malicious but structurally misconfigured --- its verification pipeline is circular by design, not by attack. BFT assumes a fault model and sufficient non-faulty replicas; the firewall instead addresses type-level evidence/authority separation inside a verification architecture.

**Self-verification limits (Gödel's second incompleteness; Löb's theorem; MIRI "tiling agents" / Vingean reflection).** `[STANDARD + citation]` *Differs:* these establish that a sufficiently strong system cannot prove its own consistency/soundness; the firewall does not evade this --- it *localizes* it as the irreducible trust root C4 (§5.3) and type-isolates everything else. (Yudkowsky & Herreshoff 2013; Fallenstein & Soares 2015)

**AI alignment verification (Christiano et al., 2018; Irving et al., 2018).** `[STANDARD + citation]` AI safety proposals often invoke "debate" or "amplification" to verify AI outputs. These proposals face the self-authorization problem when the debater/amplifier shares a codebase or training distribution with the system being verified. The Layered Authority Framework firewall offers a concrete type-theoretic criterion for when a proposed verification pipeline is genuinely external vs. self-referential.

### 6.2 What is different

`[INTERPRETIVE]` Three properties distinguish the Layered Authority Framework firewall from prior work:

1.  **Structural, not policy.** The separation is enforced by constructor disjointness ($\operatorname{im}(\mathsf{inl}) \cap \operatorname{im}(\mathsf{inr}) = \varnothing$), not by access-control lists or runtime flags. Residual terminalization cannot evaluate to an authority certificate.
2.  **Machine-checked.** The pointwise form is proven in a small axiom-free Lean 4 kernel (bundled in `lean4/ResidualNonCreation.lean`; §3.3). The proof is auditable, replayable, and carries no hidden dependencies.
3.  **Honest about its trust root.** The paper explicitly names C4 (verifier-soundness) as an irreducible axiom. No finite system escapes this; we disclose it rather than hiding it behind a stronger claim.

### 6.3 Implications

`[INTERPRETIVE]` Any AI system that can modify its own verification pipeline --- retrain its reward model, update its evaluation rubric, adjust its confidence thresholds --- should expose a structural separation between evidence production and authority production, or else state why an equivalent anti-self-authorization mechanism is present. The Layered Authority Framework tower provides one concrete realization: the evidence lane detects and classifies, the authority lane certifies, and the types prevent cross-contamination.

The core separation kernel is bundled directly in this deposit under `lean4/ResidualNonCreation.lean` (with historical development in `GTTA14_ResidualNonCreation.lean`). The categorical extension --- formalizing the natural-transformation emptiness and the MAJOR-3 full discharge --- is an open research target (Paper B).

References

- Necula, G. C. (1997). *Proof-Carrying Code*. POPL '97, 106--119.
- Leroy, X. (2009). *Formal verification of a realistic compiler* (CompCert). Communications of the ACM, 52(7), 107--115.
- Kumar, R., Myreen, M. O., Norrish, M., & Owens, S. (2014). *CakeML: A Verified Implementation of ML*. POPL '14, 179--191.
- Lamport, L., Shostak, R., & Pease, M. (1982). *The Byzantine Generals Problem*. ACM TOPLAS, 4(3), 382--401.
- Castro, M., & Liskov, B. (1999). *Practical Byzantine Fault Tolerance*. OSDI '99.
- Irving, G., Christiano, P., & Amodei, D. (2018). *AI Safety via Debate*. arXiv:1805.00899.
- Christiano, P., Shlegeris, B., & Amodei, D. (2018). *Supervising Strong Learners by Amplifying Weak Experts* (iterated amplification). arXiv:1810.08575.
- Yudkowsky, E., & Herreshoff, M. (2013). *Tiling Agents for Self-Modifying AI, and the Löbian Obstacle*. MIRI.
- Fallenstein, B., & Soares, N. (2015). *Vingean Reflection: Reliable Reasoning for Self-Improving Agents*. MIRI Technical Report.

Notation

  -----------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------
  Symbol                                        Definition                                                                                                          First use
  --------------------------------------------- ------------------------------------------------------------------------------------------------------------------- -----------------------
  $C^1$                                         Space of 1-cochains (defect measurements)                                                                           §2.1

  $d^0$                                         0-coboundary operator (repair)                                                                                      §2.1

  $Q^1 = C^1 / \mathrm{im}\,d^0$                Repair quotient (obstructions modulo exact repairs)                                                                 §2.1

  $H^1 = \ker d^1 / \mathrm{im}\,d^0$           First cohomology (non-repairable obstruction cycles)                                                                §2.1

  $d^1$                                         1-coboundary operator (closure)                                                                                     §2.1

  $\Pi^\sharp$                                  Terminalizer (authority)                                                                                            §2.1

  $\mathbb{T}$                                  Global terminal type: $\mathbb{T}_{\mathsf{auth}} \oplus (\mathbb{T}_{\mathrm{res}} + \mathbb{F}_{\mathrm{res}})$   §3.1

  $\mathsf{IsAuth}(t)$                          Authority predicate: $\exists\,e,\ t = \mathsf{inl}\,e$                                                             §3.1

  $\mathrm{residualTerminal}(r)$                $\mathsf{inr}\,r$ (maps residuals into the disjoint summand)                                                        §3.1

  $\operatorname{Nat}(F, G)$                    Set of natural transformations $F \Rightarrow G$                                                                    §3.6

  $\Omega_{\Lambda\Omega}$                      Residual-closure layer (Residual Closure Layer, layer 6)                                                            §2.3

  $\mathsf{Auth}$                               Authority functor / $\Sigma$-record (§II.2)                                                                         §2.4

  $[q] \in Q^1 \not\Rightarrow \mathsf{Auth}$   The Separation Theorem (evidence ≠ authority)                                                                       §1.3
  -----------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------

Claim Ledger

Per the paper hygiene standard, every substantive claim is typed with the fixed tags `[DEFINITION]`, `[VERIFIED]`, `[PROVEN, CONDITIONAL + H1...Hn]`, `[STANDARD + citation]`, `[MECHANIZED-PARTIAL]`, `[WORKED EXAMPLE]`, `[IMPLEMENTATION CONTRACT]`, `[SCOPE FENCE]`, `[CONJECTURE]`, `[INTERPRETIVE]`, or `OPEN`. A standalone companion ledger is also provided in `authority_firewall_claim_ledger.md`.

  ---------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------
  Claim                                                                                                                                                                                    Type                                     Location
  ---------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------- ---------------------------------------- -----------------------------------------------------------------------------------------------
  Five primitives compress the tower                                                                                                                                                       `[VERIFIED, CONDITIONAL + hypotheses]`   Theorem 0.1, §2.1; imported from the versioned canonical spine

  Five primitives and Authority Σ-record                                                                                                                                                   `[DEFINITION]`                           Definition 2.1, §2.1; Definition 2.2, §2.4

  Authority type / `IsAuth` / descent-packet data are **Descent Authority Lane-owned and imported**; the non-promotion rule is this paper's Layered Authority Framework contribution       `[SCOPE FENCE]`                          Definition 2.2, §2.4; Finite Obstruction Calculus/Layered Authority Framework Compliance Note

  Pointwise separation: $\neg\,\mathsf{IsAuth}(\mathrm{residualTerminal}(r))$, at the **zero-guard** `IsAuth` scope                                                                        `[VERIFIED]`                             Theorem 3.1, §3.2

  Mechanized `IsAuth` carries **none** of Def 2.2's seven guards; `AuthEvidence` is freely inhabited                                                                                       `[SCOPE FENCE]`                          §2.4 guard-scope firewall; PL-024-7

  ContractAuthority / VerifierScopedAuthority in scope; **SemanticAuthority NOT AVAILABLE** (no semantic adapter declared)                                                                 `[SCOPE FENCE]`                          §2.5

  Dependent-family emptiness                                                                                                                                                               `[VERIFIED, CONDITIONAL + H-inhab]`      Theorem 3.2, §3.2; H-inhab: residual layer inhabited

  Descent Authority Lane-lane non-promotion under H-noEv --- **vacuous, H-noEv unsatisfiable**                                                                                             `[VERIFIED, CONDITIONAL + H-noEv]`       §3.6 vacuity disclosure; §5.1; PL-024-6

  Obstruction Evidence Lane terminal disjointness at the `exactRepair` boundary (other pairs unproven); `refusal`/NoRule is a fourth **routing** terminal, not a fourth cohomology class   `[VERIFIED]`                             §3.6; §2.2

  `classify_unique` is trivial single-valuedness of a function, not substantive classification uniqueness                                                                                  `[DEFINITION]`                           §3.6

  `authority_only_via_evidence` is the identity function (`:= h`) --- record unpacking                                                                                                     `[DEFINITION]`                           §5.1

  Worked `q42` replay                                                                                                                                                                      `[WORKED EXAMPLE]`                       §3.5

  Bundled Lean kernel in `lean4/ResidualNonCreation.lean`                                                                                                                                  `[IMPLEMENTATION CONTRACT]`              Reproducibility

  Clause 4 refuted (no independent evaluator)                                                                                                                                              `OPEN`                                   §4.2; internal audit claim pending public artifact

  Clause 1 refuted (233 missing truth tables)                                                                                                                                              `OPEN`                                   §4.2; internal audit claim pending public artifact

  Clause 2 unattacked in audit                                                                                                                                                             `[INTERNAL-AUDIT CLAIM]`                 §4.2

  Clause 3 (determinacy ≠ correctness)                                                                                                                                                     `[INTERPRETIVE]`                         §4.2

  Categorical $\operatorname{Nat} = \varnothing$                                                                                                                                           `[VERIFIED, CONDITIONAL + hypotheses]`   §5.2.1; hypotheses H3 and dependent-family-to-Nat bridge

  Four-type authority federation                                                                                                                                                           `OPEN`                                   §5.2.2

  MAJOR-3 D2 content-carrying 2-cell                                                                                                                                                       `OPEN`                                   §5.2.3

  C4 verifier-soundness                                                                                                                                                                    `OPEN`                                   §5.3

  Related-work positioning                                                                                                                                                                 `[STANDARD + citation]`                  §6.1

  Firewall blocks self-authorization in practice                                                                                                                                           `[INTERPRETIVE]`                         §4.3; artifact-dependent

  Any autonomous AI needs structural firewall                                                                                                                                              `[INTERPRETIVE]`                         §6.3
  ---------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------

**Definition audit.** The five primitives, the Authority Σ-record, `IsAuth`, and `residualTerminal` are definitions. The theorem-level claims begin only when the paper establishes disjointness or derives an uninhabited family from those definitions.

Reproducibility

**Lean --- Bundled kernel verification:**

The primary mathematical kernel is bundled directly within this package at `lean4/ResidualNonCreation.lean`:

- **Source:** `lean4/ResidualNonCreation.lean` (108 lines, pure Lean 4, no Mathlib required).

- **Command:**

  ``​` bash
  lean lean4/ResidualNonCreation.lean
  ``​`

- **Axiom report:** `#print axioms` is executed in-file for `residual_not_auth`, `nat_residual_auth_empty`, `authority_only_via_evidence`, and `authExtractor_empty`. Each prints: `'OmegaCore.ResidualClosureLayer.<theorem>' does not depend on any axioms`.

- **Scope reminder:** an axiom-free green build certifies only the exact statements listed in §5.1 at the strength stated there --- in particular the zero-guard reading of `IsAuth` (§2.4). It does not discharge PL-024-1 ... PL-024-8.

**Python reference implementation & tests:**

- **Tests (11 passed):**

  ``​` bash
  py -3.12 -m pytest code/tests/test_authority_firewall.py
  ``​`

- **Deposit verification:**

  ``​` bash
  py -3.12 verify_deposit.py --test code/tests/test_authority_firewall.py
  ``​`

**Kaggle CC1 (internal audit --- pending public reproducibility; tracked as PL-024-4):** The §4 negative instance is an internal-audit claim. The following public artifacts are required before it carries empirical status and are **not yet attached**:

- **Commit:** *(pending)*
- **Command:** *(pending)*
- **Missing-table report hash:** *(pending)*
- **Baseline-score report hash:** *(pending)*

**Audit Companions:**

- The Omega Sweeper structure-sweep synthesis: `omega_engine/research/omega_sweeper/04_model_runs/run_024_authority_firewall/final_synthesis.md`.
- The 16-agent adversarial synthesis: `omega_engine/.product_development/initial_planning_docs/firewall_separation_attack.md`.

Finite Obstruction Calculus / Layered Authority Framework Compliance Note

**Role:** Layered Authority Framework-side authority **non-promotion** paper. It states and mechanizes (pointwise) the rule that the Obstruction Evidence Lane evidence lane cannot reach the Descent Authority Lane authority summand. It is a constraint *on* authority, not a source of it.\
**Degree:** Finite, degree-1 obstruction regime. $C^0 \xrightarrow{d^0} C^1 \xrightarrow{d^1} C^2$; $Q^1 := C^1/\operatorname{im} d^0$; $H^1 = \ker d^1/\operatorname{im} d^0$. Separation is proven at the **pointwise type level** (terminal-type discipline), not the categorical level.\
**Obstruction regime / Finite Obstruction Calculus data:** $\mathrm{ObstructionRegime}(k{=}1)$; cochains $C^0, C^1, C^2$; differentials $d^0, d^1$; $d^1 \circ d^0 = 0$ is a **declared/imported axiom** (canonical L1714-1716), not re-proven here. ZeroRel / local sameness: exactness at $C^1$ iff $H^1 = 0$ (the exact-repair case $\operatorname{im} d^0 = \ker d^1$). Gauge/observer: repair = adjustment by a 0-cochain ($\operatorname{im} d^0$); no observer norm is declared in this paper. **Lift policy: no lift is claimed or licensed here.** **Terminal policy:** $\mathbb{T} = \mathbb{T}_{\mathsf{auth}} \oplus (\mathbb{T}_{\mathrm{res}} + \mathbb{F}_{\mathrm{res}})$, with `refusal`/NoRule as a fourth **routing** terminal (the cohomological classification is three-way).\
**Consumes:** Theorem 0.1 (compression) --- imported, conditional; the canonical §II.2 Authority Σ-record and seven-guard $\mathsf{IsAuth}_S$ --- **Descent Authority Lane-owned, imported**; §V.2's residual-closure bullets; hypothesis H3 (no descent functor $D$, no verifier $V$ on residual closure).\
**Produces:** Theorem 3.1 (pointwise coproduct separation) --- mechanized, axiom-free; Theorem 3.2 (dependent-family emptiness) under H-inhab; Theorem 3.3 (operational seven-guard factorization `is_auth_s_factors_through_is_auth`); Theorem 3.4 (typed component bridge mutual exclusion and obstruction defect refusal); the Layered Authority Framework non-promotion rule $[q] \in Q^1 \not\Rightarrow \mathsf{Auth}$ at the terminal-type-discipline scope.\
**Does not produce:** SemanticAuthority (no semantic adapter declared); a mechanized categorical $\operatorname{Nat}(\Omega_{\Lambda\Omega},\mathsf{Auth}) = \varnothing$; a discharge of C4; public empirical validation; the four-type authority federation; any lift licence.\
**Authority status:** **Authority-bearing paper --- "Authority: none" does not apply.** Scoped per §2.5: **ContractAuthority** and **VerifierScopedAuthority** are in scope; **SemanticAuthority is NOT AVAILABLE**. This paper mints no authority; it constrains the routes by which authority may be claimed. Any authority-bearing use of this firewall requires a Descent Authority Lane/Layered Authority Framework descent packet carrying `SpecificationIdentity`, `DetectorAdequacy`, `ExhaustionWitness`, `EvidenceCeiling`, `ReplayWitness`, `Terminalizer`, and an `IsAuth` guard --- of which this paper mechanizes the structural `IsAuth`, the operational seven-guard $\mathsf{IsAuth}_S$, and the typed component bridge in `lean4/ResidualNonCreation.lean`; **`SpecificationIdentity`, `DetectorAdequacy`, and `EvidenceCeiling` are declared here as required and are NOT supplied** (PL-024-8).\
**Declared imports:** compression Theorem 0.1; canonical §II.2 Authority record + $\mathsf{IsAuth}_S$; §V.2 prose reduction; H3; H-pb (pullback mapping property, Def 0.2.3.4).\
**OracleNeeded / Q-gated items:** PL-024-1 (categorical natural transformation from the typed component bridge under H3); the Layer-5 "continuum finite-shadow" ($\Omega_\kappa$, Finite-Shadow Approximation) is **named in the architecture but not constructed at this paper's declared finite degree --- Q-gated**, and nothing here depends on it; MAJOR-3 L1-L4 ($\chi$-pentagon, unit triangles, comparison-cell naturality), which additionally need Mathlib's bicategory layer.\
**Layered Authority Framework boundary:** **Descent Authority Lane** owns the Authority type, `IsAuth`, and descent-packet data. **Layered Authority Framework** owns the governance capstone, terminalization discipline, and the authority non-promotion rules --- this paper's contribution sits here. **Finite Obstruction Calculus/Obstruction Evidence Lane** diagnoses, classifies, and routes obstruction packets and **mints no authority**. Tower layer labels (1-6) are role/routing indices, **not ontological levels**.\
**Mechanization status:** `[MECHANIZED-PARTIAL]`. Mechanized and re-verified axiom-free: `residual_not_auth`, `nat_residual_auth_empty`, `authExtractor_empty`, `is_auth_s_factors_through_is_auth`, `guarded_evidence_satisfies_is_auth_s`, `diagnostic_not_guarded_auth`, `diagnostic_not_auth_s`, `bridge_mutual_exclusion`, `bridge_diagnostic_carries_no_authority`, `obstruction_cannot_pass_truthful_guards`, `cochain_bridge_obstruction_disjoint`, `cochain_bridge_obstruction_not_auth_s`, `no_formal_to_authority_when_no_terminalizer` (**vacuous --- see §3.6**), `terminal_disjoint_*`, `classify_unique` (trivial), `authority_only_via_evidence` (identity function). Not mechanized: the full categorical natural transformation, the federation, C4.\
**Remaining open obligations:** PL-024-1 (categorical natural transformation under H3); PL-024-2 (four-type federation through one §II.2 Σ-gate); PL-024-3 (MAJOR-3 L1-L4); PL-024-4 (public Kaggle artifacts); PL-024-5 (C4 replay-checker audit contract); PL-024-6 (non-vacuous Descent Authority Lane lane); PL-024-7 (RESOLVED: mechanized in `lean4/ResidualNonCreation.lean`); PL-024-8 (`SpecificationIdentity` / `DetectorAdequacy` / `EvidenceCeiling` for authority-bearing use).

**Formalization-status firewall.** Any Lean, Rust, or replay artifact cited here supports only the exact finite statement it mechanizes. It does not automatically discharge PL-Finite Obstruction Calculus, Q, continuum, physical-realization, or Layered Authority Framework authority obligations. A status upgrade requires an explicit theorem-ledger mapping, hypotheses check, build receipt, axiom/sorry audit, and adversary acceptance. Concretely for this paper: the green, axiom-free build certifies `inr ≠ inl`, the seven operational guards factorization, and the typed component bridge inside a declared terminal-type discipline --- it certifies **no** naturality, **no** verifier soundness, and **no** empirical claim.

**Detector adequacy warning.** A replayable detector/profile is not automatically adequate for a claim. A collapsing detector can make every profile exact. Any authority-bearing Layered Authority Framework use requires a `DetectorAdequacy` certificate naming the protected distinctions, adversarial cases, and known blind spots for the declared claim scope. **This paper supplies no such certificate**, and §4 is the cautionary instance: before adversarial review, unverified flags passed the inadequate operational checks; replay alone did not detect the missing truth tables. Detector adequacy is therefore prior to, and not implied by, replayability (PL-024-8).

What This Paper Does NOT Claim

> **Best framing:** This paper is a finite type-theoretic firewall showing that residual evidence cannot inhabit the authority terminal summand.

It is **NOT**:

- **A complete proof of the Layered Authority Framework tower.** The tower status is `UNIFIED_CONDITIONAL_STRONG` (§5.5).
- **A complete AI-safety theorem.** Structural separation alone does not suffice; C4 (§5.3) is irreducible and out-of-band auditing remains necessary.
- **A complete categorical theorem.** It does NOT claim the categorical $\operatorname{Nat}(\Omega_{\Lambda\Omega}, \mathsf{Auth}) = \varnothing$ is mechanized. That is a named open conditional (§5.2.1).
- **A public empirical Kaggle validation.** The Kaggle case is currently an internal-audit illustration pending public reproducibility artifacts (§4).
- **A claim of SemanticAuthority.** No semantic adapter is declared, so nothing here licenses "the answer is true." The reachable scopes are ContractAuthority and VerifierScopedAuthority (§2.5).
- **A claim that operational guards replace external verifier soundness.** The mechanized $\mathsf{IsAuth}_S$ formalizes the operational guards; soundness relative to external ground truth remains the C4 trust root (§5.3).
- **A Descent Authority Lane firewall theorem.** The Descent Authority Lane-lane lemma is vacuous --- its hypothesis is unsatisfiable for the record type it quantifies over (§3.6) --- and is retained only as a type-design statement.

Additional non-claims:

- It does NOT claim the Kaggle result is "good." The 46.67% baseline is honest, not impressive. The paper's value is the *theorem*, not the score.
- It does NOT introduce or rely on motivic structures or the Langlands program. The Lean-proven pointwise theorem uses only type-theoretic coproduct disjointness; higher-categorical and homological language is used only in the scoped Layered Authority Framework background and conditional extensions.

Revision Notes

**Version Note: v2.1.0 (2026-10-08).** Standardized academic release incorporating publication review remediations: - Bundled self-contained Lean 4 proof in `lean4/ResidualNonCreation.lean` under exact `OmegaCore.ResidualClosureLayer` namespace. - Enforced strict runtime payload, tag, and exact boolean guard contracts in `code/mod_authority_firewall_core.py` with 10 passing unit tests covering all reproduced review edge cases. - Deflated constructor disjointness claims to eliminate self-authorization overreach, clarifying that coproduct disjointness prevents identifying an existing residual terminal with an authority certificate. - Reconciled audit narrative into explicit pre-review and post-review stages; downgraded Clause 2 to internal audit claim. - Aligned mathematical terminology: repair quotient $Q^1$ vs first cohomology $H^1$, injection image intersection $\operatorname{im}(\mathsf{inl}) \cap \operatorname{im}(\mathsf{inr}) = \varnothing$. - Corrected architecture diagram routing for Layer 6. - Aligned code license to PolyForm Noncommercial 1.0.0 and removed pending DOI placeholder.

**Version Note: v2.0.1 (2026-10-07).** Release verification tooling alignment.\
**Version Note: v2.0.0 (2026-10-07).** Initial publication-grade monograph promotion.\
**Version Note: v1 Pre-Print / v0.1 Pre-Print (June 2026).** Historical pre-print drafts.

> **Pedagogical Crosswalk Notice:** Streamlined pedagogical exposition for this kernel is provided under [`100_mathematical_foundations/`](../100_mathematical_foundations/). This monograph remains the primary mathematical home.

Claim-ID body index (packaging)

  ----------------------------------------------------------------------------------
  ID                                  Home
  ----------------------------------- ----------------------------------------------
  `AF-01`                             sibling `authority_firewall_claim_ledger.md`

  `AF-02`                             sibling `authority_firewall_claim_ledger.md`

  `AF-03`                             sibling `authority_firewall_claim_ledger.md`

  `AF-04`                             sibling `authority_firewall_claim_ledger.md`

  `AF-05`                             sibling `authority_firewall_claim_ledger.md`

  `AF-06`                             sibling `authority_firewall_claim_ledger.md`

  `AF-07`                             sibling `authority_firewall_claim_ledger.md`

  `AF-08`                             sibling `authority_firewall_claim_ledger.md`

  `AF-09`                             sibling `authority_firewall_claim_ledger.md`

  `AF-20`                             sibling `authority_firewall_claim_ledger.md`

  `AF-21`                             sibling `authority_firewall_claim_ledger.md`

  `AF-22`                             sibling `authority_firewall_claim_ledger.md`

  `AF-23`                             sibling `authority_firewall_claim_ledger.md`

  `AF-24`                             sibling `authority_firewall_claim_ledger.md`

  `AF-10`                             sibling `authority_firewall_claim_ledger.md`

  `AF-11`                             sibling `authority_firewall_claim_ledger.md`

  `AF-12`                             sibling `authority_firewall_claim_ledger.md`

  `AF-13`                             sibling `authority_firewall_claim_ledger.md`

  `AF-14`                             sibling `authority_firewall_claim_ledger.md`

  `AF-15`                             sibling `authority_firewall_claim_ledger.md`

  `AF-16`                             sibling `authority_firewall_claim_ledger.md`

  `AF-17`                             sibling `authority_firewall_claim_ledger.md`

  `AF-18`                             sibling `authority_firewall_claim_ledger.md`

  `AF-19`                             sibling `authority_firewall_claim_ledger.md`

  `IsAuth`                            sibling `authority_firewall_claim_ledger.md`

  `residualTerminal`                  sibling `authority_firewall_claim_ledger.md`

  `authority_only_via_evidence`       sibling `authority_firewall_claim_ledger.md`

  `PL-024-1`                          sibling `authority_firewall_claim_ledger.md`

  `PL-024-2`                          sibling `authority_firewall_claim_ledger.md`

  `PL-024-3`                          sibling `authority_firewall_claim_ledger.md`

  `PL-024-4`                          sibling `authority_firewall_claim_ledger.md`

  `PL-024-5`                          sibling `authority_firewall_claim_ledger.md`

  `PL-024-6`                          sibling `authority_firewall_claim_ledger.md`

  `PL-024-7`                          sibling `authority_firewall_claim_ledger.md`

  `PL-024-8`                          sibling `authority_firewall_claim_ledger.md`

  `PL-024-9`                          sibling `authority_firewall_claim_ledger.md`
  ----------------------------------------------------------------------------------

```

## `atlas/archive/070_pea/160_the_authority_firewall_a_machine_checked_separation_of_evidence_from_authority_in_finite_systems/MANIFEST.sha256`

- original: `atlas/archive/070_pea/160_the_authority_firewall_a_machine_checked_separation_of_evidence_from_authority_in_finite_systems/MANIFEST.sha256`
- sha256: `05cc6686f79193579d43023946df8ae0757b48b11f4aeb42704d3612ccecfa8f`
- words: 66

```text
9e5f1b3c610b9c2da5c313bf81d577a7d1acec686bdb0384edefa6df0f90cd94  LICENSE
fdc1b580085fb2812b93559cd3d5568149dc027d2616b6c636eaee6126a82bb4  LICENSE-CODE
8c3bd65b72052a1b6ff503f1be992c695cba5f3a9e924c30db05b67c136f264b  README.md
4f57a9a8bc799b40c5a2e4f6efc863d786dc444b2d75def6b4e418e36de8ba4d  authority_firewall_claim_ledger.md
efc7cf2352e1b17051fee16c69cfeec76bcfd1fbca5de94ea1768922dbc19b79  authority_firewall_math_spine.json
4793bca876a41b42fe26aa5e563da48d7cc157ea5e0acdf329bd13249f705350  authority_firewall_math_spine.md
39dc21a60264b525296d1ff3485205524d6fc3b556451b424ad2b15d0042d59f  authority_firewall_monograph.md
78dbead83916323d7a031bd2a3f77fb1658bfecc41c61cbf0ff3fdf017634ba7  authority_firewall_monograph.pdf
51c7bde1a647544f827eb8e87eac2c03d95d603fc0de7393a78088cba5a9733e  authority_firewall_monograph.tex
4df03bb3faf09045d44e43368a061a769f17f69d047ca8a92257ef1464639ba1  authority_firewall_monograph.txt
37c4f3b5da608d38bffd5315ef73a79e066d2fd96b219325e818941e1b3dac62  code/deposit_paths.py
8bc0f449d104234da92781e1793915c16eac6831849f244f040698f4e3d055cc  code/mod_authority_firewall_core.py
3654541c2376eeed671f387678cc815c45ad1f05a6065e446dfbedc5b3aece32  code/tests/test_authority_firewall.py
100c7085c9d40fa329e3d112c0f406690c1e22ad6dc090a5b2c4db54575845a3  docs/descriptions.md
5ff3db750683b5a6f804d71b498d601b072c1502595ab8fdecf0445365a63e49  docs/equation_locations.json
c2321ab8662c8a2cff40c446f7c8e5b9dfb019223dd4f19c8f3fddb9958638c0  docs/references.md
c0db0990780a04c6185d88d7683ec84f0b3553b9ff066c4e9cb6dfd1ab350400  docs/render_receipt.json
ac9f17696a000aeb0756e72db7b2724aa34a6f0c4ef898774be3a52abf7d277a  docs/rendered_text.txt
eb7379a643b049b09d01c59f085b7de54897744420d819d4090ca2086fec40c4  lean4/Census.lean
cfa5690056db7af1d5a08d3312088eb297bb8a2ee2a9c43deb9f3fc717891d40  lean4/ResidualNonCreation.lean
0f91cd550b93decb342937037d0141529bd64b75ba25b344a09abd96587fea07  lean4/axiom_report.txt
987b3870e3d3b6652227832a6c32a43442cea2d51c9a07e78e4413ea53222f94  lean4/lake-manifest.json
f0ebd2d367d3e3078e8c19c704e8d8e4fe8b96c90f6a4f3d23dec98d48c424b8  lean4/lakefile.lean
ca5f1f601d34c49079e38d7e7041eb0f2a9c227fbc1df0f404820069a052330c  lean4/lean-toolchain
4ab067631a47789137301083030ab4687bd7b769aef2b45ee6293d74d06a84dd  pyproject.toml
91e390fcd15c1617e7940c744ed37e10b817a243a25daf75ab86e208c2e49c27  scripts/build_pdf.py
6a84cb5c9b615b71fbb657a6abdffe030db34bafeef389460560351282e7794d  scripts/obstruction-preamble.tex
d3928c3be21b8b92439a3070a7346ea8916e16dbd15966022249776c9d37f33f  scripts/paper_spine.py
2ec060492be0f7af01f4bf2b719da5076af7e3a0858182282c274fbaefb0731f  scripts/regen_sha256sums.py
90be0db12de145c38e92a5abebaa0a5b4924cdce7723e706afb7528d68b76f27  the_authority_firewall_a_machine_checked_separation_of_evidence_from_authority_in_finite_systems_change_log.md
564e80cb1e693826d48bec7c0568b3bad7bb2b8c3546d3f20f34c5404e6b4771  tools/rebuild_release.py
614c72bef8a468361f85e93b0b8e33b09f802f9c1af1c49afbc9e950f99a3cd8  verify_deposit.py
19e915f2f9ee70382839e1a587a1b85368e58aa71eca89acad0aef2b18ccb25e  zenodo_metadata.json

```

## `atlas/archive/070_pea/160_the_authority_firewall_a_machine_checked_separation_of_evidence_from_authority_in_finite_systems/pyproject.toml`

- original: `atlas/archive/070_pea/160_the_authority_firewall_a_machine_checked_separation_of_evidence_from_authority_in_finite_systems/pyproject.toml`
- sha256: `4ab067631a47789137301083030ab4687bd7b769aef2b45ee6293d74d06a84dd`
- words: 83

```text
[build-system]
requires = ["setuptools>=61.0"]
build-backend = "setuptools.build_meta"

[project]
name = "the-authority-firewall-a-machine-checked-separation-of-evidence-from-authority-in-finite-systems"
version = "2.1.1"
description = "The Authority Firewall: A Machine-Checked Separation of Evidence from Authority in Finite Systems"
readme = "authority_firewall_monograph.md"
requires-python = ">=3.10"
dependencies = []

[project.optional-dependencies]
dev = [
    "pytest>=7.0.0",
    "pytest-cov>=4.0.0",
]

[tool.setuptools]
package-dir = {"" = "code"}

[tool.pytest.ini_options]
testpaths = ["code/tests"]
pythonpath = ["code", "."]
addopts = "-p no:debugging"

[tool.ruff]
line-length = 100
target-version = "py312"

[tool.mypy]
mypy_path = ["code"]
warn_unused_configs = true
warn_redundant_casts = true
warn_unused_ignores = true

```

## `atlas/archive/070_pea/160_the_authority_firewall_a_machine_checked_separation_of_evidence_from_authority_in_finite_systems/README.md`

- original: `atlas/archive/070_pea/160_the_authority_firewall_a_machine_checked_separation_of_evidence_from_authority_in_finite_systems/README.md`
- sha256: `8c3bd65b72052a1b6ff503f1be992c695cba5f3a9e924c30db05b67c136f264b`
- words: 499

```markdown
# The Authority Firewall: A Machine-Checked Separation of Evidence from Authority in Finite Systems

Prepared republication edition 2.1.1 · 2026-10-23. No new public deposit or DOI is asserted.

PDF regeneration: `py -3.12 scripts/build_pdf.py`. This uses the canonical math-spine renderer and requires Pandoc, XeLaTeX, PyMuPDF, and the Times New Roman, Cascadia Mono, Cambria Math and Latin Modern Math fonts. The shipped PDF is already rendered. The standalone proofs remain pinned to Lean 4.35.0.

**Live status:** The F004 floor status for family 001 is Open. "Machine-checked" in this title is not that floor status.

**Pointwise Coproduct Separation, Zero-Guard Summand Disjointness, and Fail-Closed Verification Gates**

Author: Jeremy H. Carroll  
Series: `001_finite_obstruction_calculus`  
Paper Key: `001_finite_obstruction_calculus/027_the_authority_firewall_a_machine_checked_separation_of_evidence_from_authority_in_finite_systems`  
Version: 2.1.1 (2026-10-23)  
License: Creative Commons Attribution 4.0 International (CC-BY-4.0) / PolyForm Noncommercial 1.0.0 (Code)  

---

## Nonclaims and Scope

This monograph assigns no authorization and changes no jurisdiction. It carries no operational authority or institutional standing. All computational claims are demonstrated over finite discrete complexes with exact rational arithmetic. No claim of continuum dynamics or empirical realism is asserted.

---

## Overview

This research package formalizes the Authority Firewall:
1. **Coproduct Summand Separation**: The terminal type decomposes into a disjoint binary coproduct $\mathbb{T} = \mathbb{T}_{\mathsf{auth}} \oplus (\mathbb{T}_{\mathrm{res}} + \mathbb{F}_{\mathrm{res}})$. Residual evidence occupies the right injection (`Sum.inr`), while authority certificates occupy the left injection (`Sum.inl`).
2. **Pointwise Separation Theorem**: Lean 4 machine-checked verification that no residual outcome can inhabit the authority terminal summand: $\neg\,\mathsf{IsAuth}(\mathrm{residualTerminal}(r))$.
3. **Constructor Disjointness**: Relies solely on type-theoretic constructor disjointness (`Sum.noConfusion`) without extra axioms.
4. **Seven-Guard Authority Predicate**: Operational requirements (verified replay hash, matching replay, terminalizer present, exhaustive search $\kappa = 0$, zero defect $\delta = 0$, descent witness, replay freshness) necessary for operational certification.
5. **Audited Solver Case Study**: Demonstration on an adversarial solver audit showing how incomplete search and non-independent evaluation fail authority promotion and are structurally confined to diagnostic residuals.

---

## Directory Structure

``​`text
.
├── README.md                                          # Package overview
├── LICENSE                                            # Creative Commons Attribution 4.0
├── LICENSE-CODE                                       # PolyForm Noncommercial 1.0.0
├── MANIFEST.sha256                                    # Release checksum manifest
├── SHA256SUMS                                         # Full tree cryptographic checksums
├── pyproject.toml                                     # Python configuration
├── zenodo_metadata.json                               # Zenodo deposit metadata
├── verify_deposit.py                                  # Deterministic verification runner
├── authority_firewall_monograph.md                    # Canonical monograph
├── the_authority_firewall_a_machine_checked_separation_of_evidence_from_authority_in_finite_systems_change_log.md # Revision history
├── authority_firewall_claim_ledger.md                 # Claim registry
├── code/
│   ├── deposit_paths.py                               # Safe path traversal
│   ├── mod_authority_firewall_core.py                 # Core exact rational model and evaluator
│   └── tests/
│       └── test_authority_firewall.py                 # Pytest test suite (10 unit tests)
├── docs/
│   ├── descriptions.md                                # Single-Version Unicode Word documentation
│   └── references.md                                  # Bibliography & citation register
├── lean4/
│   └── ResidualNonCreation.lean                       # Self-contained bundled Lean 4 verification
├── scripts/
│   └── regen_sha256sums.py                            # Checksum generator
└── tools/
    └── rebuild_release.py                             # Deterministic zip builder
``​`

---

## Verification

To verify this package locally:

``​`bash
# 1. Run unit test suite
py -3.12 -m pytest code/tests/test_authority_firewall.py

# 2. Run deposit verifier
py -3.12 verify_deposit.py --test code/tests/test_authority_firewall.py --lean

# 3. Verify bundled Lean 4 proof (if lean is installed)
lean lean4/ResidualNonCreation.lean
``​`

```

## `atlas/archive/070_pea/160_the_authority_firewall_a_machine_checked_separation_of_evidence_from_authority_in_finite_systems/SHA256SUMS`

- original: `atlas/archive/070_pea/160_the_authority_firewall_a_machine_checked_separation_of_evidence_from_authority_in_finite_systems/SHA256SUMS`
- sha256: `097e02343b6629238cfbdd01e734d09259c3ae33d9fd6e267c5ea0e5fc225b71`
- words: 68

```text
9e5f1b3c610b9c2da5c313bf81d577a7d1acec686bdb0384edefa6df0f90cd94  LICENSE
fdc1b580085fb2812b93559cd3d5568149dc027d2616b6c636eaee6126a82bb4  LICENSE-CODE
05cc6686f79193579d43023946df8ae0757b48b11f4aeb42704d3612ccecfa8f  MANIFEST.sha256
8c3bd65b72052a1b6ff503f1be992c695cba5f3a9e924c30db05b67c136f264b  README.md
4f57a9a8bc799b40c5a2e4f6efc863d786dc444b2d75def6b4e418e36de8ba4d  authority_firewall_claim_ledger.md
efc7cf2352e1b17051fee16c69cfeec76bcfd1fbca5de94ea1768922dbc19b79  authority_firewall_math_spine.json
4793bca876a41b42fe26aa5e563da48d7cc157ea5e0acdf329bd13249f705350  authority_firewall_math_spine.md
39dc21a60264b525296d1ff3485205524d6fc3b556451b424ad2b15d0042d59f  authority_firewall_monograph.md
78dbead83916323d7a031bd2a3f77fb1658bfecc41c61cbf0ff3fdf017634ba7  authority_firewall_monograph.pdf
51c7bde1a647544f827eb8e87eac2c03d95d603fc0de7393a78088cba5a9733e  authority_firewall_monograph.tex
4df03bb3faf09045d44e43368a061a769f17f69d047ca8a92257ef1464639ba1  authority_firewall_monograph.txt
37c4f3b5da608d38bffd5315ef73a79e066d2fd96b219325e818941e1b3dac62  code/deposit_paths.py
8bc0f449d104234da92781e1793915c16eac6831849f244f040698f4e3d055cc  code/mod_authority_firewall_core.py
3654541c2376eeed671f387678cc815c45ad1f05a6065e446dfbedc5b3aece32  code/tests/test_authority_firewall.py
100c7085c9d40fa329e3d112c0f406690c1e22ad6dc090a5b2c4db54575845a3  docs/descriptions.md
5ff3db750683b5a6f804d71b498d601b072c1502595ab8fdecf0445365a63e49  docs/equation_locations.json
c2321ab8662c8a2cff40c446f7c8e5b9dfb019223dd4f19c8f3fddb9958638c0  docs/references.md
c0db0990780a04c6185d88d7683ec84f0b3553b9ff066c4e9cb6dfd1ab350400  docs/render_receipt.json
ac9f17696a000aeb0756e72db7b2724aa34a6f0c4ef898774be3a52abf7d277a  docs/rendered_text.txt
eb7379a643b049b09d01c59f085b7de54897744420d819d4090ca2086fec40c4  lean4/Census.lean
cfa5690056db7af1d5a08d3312088eb297bb8a2ee2a9c43deb9f3fc717891d40  lean4/ResidualNonCreation.lean
0f91cd550b93decb342937037d0141529bd64b75ba25b344a09abd96587fea07  lean4/axiom_report.txt
987b3870e3d3b6652227832a6c32a43442cea2d51c9a07e78e4413ea53222f94  lean4/lake-manifest.json
f0ebd2d367d3e3078e8c19c704e8d8e4fe8b96c90f6a4f3d23dec98d48c424b8  lean4/lakefile.lean
ca5f1f601d34c49079e38d7e7041eb0f2a9c227fbc1df0f404820069a052330c  lean4/lean-toolchain
4ab067631a47789137301083030ab4687bd7b769aef2b45ee6293d74d06a84dd  pyproject.toml
91e390fcd15c1617e7940c744ed37e10b817a243a25daf75ab86e208c2e49c27  scripts/build_pdf.py
6a84cb5c9b615b71fbb657a6abdffe030db34bafeef389460560351282e7794d  scripts/obstruction-preamble.tex
d3928c3be21b8b92439a3070a7346ea8916e16dbd15966022249776c9d37f33f  scripts/paper_spine.py
2ec060492be0f7af01f4bf2b719da5076af7e3a0858182282c274fbaefb0731f  scripts/regen_sha256sums.py
90be0db12de145c38e92a5abebaa0a5b4924cdce7723e706afb7528d68b76f27  the_authority_firewall_a_machine_checked_separation_of_evidence_from_authority_in_finite_systems_change_log.md
564e80cb1e693826d48bec7c0568b3bad7bb2b8c3546d3f20f34c5404e6b4771  tools/rebuild_release.py
614c72bef8a468361f85e93b0b8e33b09f802f9c1af1c49afbc9e950f99a3cd8  verify_deposit.py
19e915f2f9ee70382839e1a587a1b85368e58aa71eca89acad0aef2b18ccb25e  zenodo_metadata.json

```

## `atlas/archive/070_pea/160_the_authority_firewall_a_machine_checked_separation_of_evidence_from_authority_in_finite_systems/the_authority_firewall_a_machine_checked_separation_of_evidence_from_authority_in_finite_systems_change_log.md`

- original: `atlas/archive/070_pea/160_the_authority_firewall_a_machine_checked_separation_of_evidence_from_authority_in_finite_systems/the_authority_firewall_a_machine_checked_separation_of_evidence_from_authority_in_finite_systems_change_log.md`
- sha256: `90be0db12de145c38e92a5abebaa0a5b4924cdce7723e706afb7528d68b76f27`
- words: 595

```markdown
# Change Log: The Authority Firewall (Paper 027)

## Version 2.1.1 — 2026-10-23

- Prepared republication metadata and reader-facing artifacts for this date.
- Retained mathematical claims, proof scope and the Lean 4.35.0 pin.
- Preserved the pre-preparation package outside the new deposit. No upload or new DOI is asserted.

All notable changes to this research paper package are documented in this file.

The format is based on Keep a Changelog, and this project adheres to Semantic Versioning.

---

## Repair record (2026-10-09)

Marked AF-01, AF-02, and AF-20 `[PROVED]` on the theorems in `lean4/ResidualNonCreation.lean`, and added a Lake package so `verify_deposit.py --lean` elaborates them. The Lake trace path inside this package is 260 characters, so the verifier copies those same sources to a short directory before `lake build`. Marked AF-03, AF-04, AF-05, and AF-06 `[NEGATIVE BOUNDARY]`: their cited kernels are not in this deposit, or the stated hypothesis is vacuous. Version 2.1.0 and publication date 2026-10-08 are unchanged. `test_af02_witness_blocks_total_auth_extractor` calls `residual_not_auth` on the residual witness.

## [2.1.0] - 2026-10-08

### Added
- Bundled self-contained Lean 4 proof file `lean4/ResidualNonCreation.lean` under namespace `OmegaCore.ResidualClosureLayer` providing an immediately reproducible, zero-axiom verification trail.
- Strict runtime contract enforcement in `code/mod_authority_firewall_core.py` rejecting malformed coproducts (empty payloads, mismatched classes, non-boolean guard truth values, blank identifiers, unreplayable evidence).
- Conformance regression tests in `code/tests/test_authority_firewall.py` verifying strict runtime contract enforcement.

### Changed
- Standardized release identity to Version 2.1.0 (2026-10-08) across monograph, ledgers, metadata, and packaging.
- Aligned software license declarations to PolyForm Noncommercial 1.0.0; removed placeholder `10.5281/zenodo.pending` DOI.
- Scoped constructor disjointness claims: constructor disjointness prevents an existing residual terminal from being identified with an authority certificate, but does not prohibit external functions from constructing new authority records; removed overbroad self-authorization claims.
- Reconciled audit narrative into explicit pre-adversarial review (asserted flags passed inadequate detector) and post-adversarial review (corrected inputs refused promotion) stages; downgraded Clause 2 to internal audit claim.
- Corrected mathematical formulations: injection image intersection $\operatorname{im}(\mathsf{inl}) \cap \operatorname{im}(\mathsf{inr}) = \varnothing$, distinguished repair quotient $Q^1 = C^1 / \operatorname{im} d^0$ from first cohomology $H^1 = \ker d^1 / \operatorname{im} d^0$, and characterized authority types as four separately declared encodings without a common adapter.
- Corrected Layer 6 routing in the architecture diagram to terminalize into $\mathbb{T}_{\mathrm{res}} + \mathbb{F}_{\mathrm{res}}$.
- Updated claim ledger heading from Paper 024 to Paper 027 and repaired body index links.

## [2.0.1] - 2026-10-07

### Changed
- `verify_deposit.py` no longer requires a `*_claim_ledger.md` (aligned with the paper template); `scripts/regen_sha256sums.py` is the template version and shares the deposit walker and exclusion sets with `verify_deposit.py` and `tools/rebuild_release.py`; `tools/rebuild_release.py` registers `deposit_paths` in `sys.modules` before executing it.
- Import blocks sorted and unused imports removed (ruff F401/F841/I).

## [2.0.0] - 2026-10-07

### Added
- Standardized academic research package layout conforming to local local-first verification standards.
- Sovereign reference implementation `code/mod_authority_firewall_core.py` modeling the coproduct separation $\mathbb{T} = \mathbb{T}_{\mathsf{auth}} \oplus (\mathbb{T}_{\mathrm{res}} + \mathbb{F}_{\mathrm{res}})$, 7-guard verification, and solver audit simulation in exact rational arithmetic.
- Full test suite `code/tests/test_authority_firewall.py` covering constructor disjointness, promotion refusal, and adversarial audit scenarios.
- Comprehensive 8-section Unicode documentation standard `docs/descriptions.md`.
- Formatted bibliography in `docs/references.md`.
- Automated manifest generator `scripts/regen_sha256sums.py`, release builder `tools/rebuild_release.py`, and fail-closed deposit verifier `verify_deposit.py`.

### Changed
- Promoted pre-print manuscript to publication-grade monograph `authority_firewall_monograph.md`.
- Purged internal house jargon and replaced with canonical mathematical terminology (Obstruction Evidence Lane, Descent Authority Lane, Layered Authority Framework).
- Enforced strict claim hygiene (`RULE[user_global]`): eliminated forbidden promotional language.
- Clarified distinction between zero-guard type-level summand separation and semantic truth certification.

## [1.0.0] - 2026-07-24

### Added
- Initial pre-print registration and Lean 4 kernel verification for coproduct constructor disjointness.

```

## `atlas/archive/070_pea/160_the_authority_firewall_a_machine_checked_separation_of_evidence_from_authority_in_finite_systems/zenodo_metadata.json`

- original: `atlas/archive/070_pea/160_the_authority_firewall_a_machine_checked_separation_of_evidence_from_authority_in_finite_systems/zenodo_metadata.json`
- sha256: `19e915f2f9ee70382839e1a587a1b85368e58aa71eca89acad0aef2b18ccb25e`
- words: 292

```json
{
  "title": "The Authority Firewall: A Machine-Checked Separation of Evidence from Authority in Finite Systems",
  "upload_type": "publication",
  "publication_type": "preprint",
  "publication_date": "2026-10-23",
  "version": "2.1.1",
  "language": "eng",
  "access_right": "open",
  "license": "cc-by-4.0",
  "creators": [
    {
      "name": "Carroll, Jeremy H."
    }
  ],
  "description": "A finite verifier's certificate type splits as a coproduct T = T_auth + (T_res + F_res) — authority terminals in one summand, all residual/defect outcomes in the other. We establish, axiom-free in Lean 4, that no residual outcome inhabits the authority summand; within this terminal-type discipline, residual evidence cannot directly be interpreted as an authority terminal. In a finite verification system structured around a two-lane architecture — an evidence lane for obstruction diagnostics and a separate lane for authority certification — the evidence lane and the authority lane are structurally disjoint: a residual outcome classified by the evidence lane cannot be read as an authority terminal through the residual terminalizer. Any authority promotion must pass through a separately declared authority route. The pointwise form of this Separation Theorem is verified axiom-free in Lean 4 without custom axioms. The categorical formulation (Nat(Omega_LambdaOmega, Auth) = empty) is formulated as an open conditional upon a prose reduction. We illustrate the firewall via an adversarial review of a solver whose authority gate refused promotion. This monograph assigns no authorization and changes no jurisdiction. It carries no operational authority or institutional standing.",
  "keywords": [
    "authority firewall",
    "coproduct separation",
    "finite obstruction calculus",
    "type-theoretic verification",
    "lean 4",
    "terminal disjointness",
    "self-authorization failure mode",
    "constructor disjointness",
    "exact rational arithmetic"
  ],
  "notes": "Manuscript and documentation: CC-BY-4.0. Python reference implementation and tests: PolyForm Noncommercial 1.0.0. To verify the deposit locally, run 'py -3.12 -m pytest code/tests/test_authority_firewall.py' followed by 'py -3.12 verify_deposit.py'. Prepared republication edition dated 2026-10-23; not a new public deposit or DOI."
}

```

## `atlas/archive/070_pea/160_the_authority_firewall_a_machine_checked_separation_of_evidence_from_authority_in_finite_systems/docs/descriptions.md`

- original: `atlas/archive/070_pea/160_the_authority_firewall_a_machine_checked_separation_of_evidence_from_authority_in_finite_systems/docs/descriptions.md`
- sha256: `100c7085c9d40fa329e3d112c0f406690c1e22ad6dc090a5b2c4db54575845a3`
- words: 779

```markdown
# Scientific Description: The Authority Firewall

This deposit contains the complete research package for The Authority Firewall: A Machine-Checked Separation of Evidence from Authority in Finite Systems, authored by Jeremy H. Carroll.

Series: 001_finite_obstruction_calculus  
Paper ID: 001_finite_obstruction_calculus/027_the_authority_firewall_a_machine_checked_separation_of_evidence_from_authority_in_finite_systems  
Version: 2.1.1 (2026-10-23)  

---

## 1. Context and Problem Statement

Automated reasoning and verification systems face a structural hazard: the trust-bootstrap failure mode, in which the evidence of having evaluated or filtered candidate outputs is circularly interpreted as normative certification that the candidate is correct. In self-certifying architectures, candidates that survive local syntactic filters are promoted to certified solutions without independent evaluation. This monograph establishes the Authority Firewall, demonstrating how type-theoretic constructor disjointness strictly separates diagnostic evidence from operational authority in finite verification architectures.

---

## 2. Core Mathematical Contributions

1. Coproduct Summand Decomposition: Formalization of the terminal type as a binary coproduct T = T_auth + (T_res + F_res), isolating authority terminals in the left injection (Sum.inl) and all residual/defect outcomes in the right injection (Sum.inr).
2. Pointwise Separation Theorem: Axiom-free machine-checked verification in Lean 4 proving that no residual terminal inhabits the authority summand: not IsAuth(residualTerminal(r)). The proof relies solely on constructor disjointness (Sum.noConfusion).
3. Dependent Family Emptiness: Derivation that the authority-extracting dependent family Pi_r IsAuth(residualTerminal(r)) is uninhabited whenever any residual outcome exists.
4. Seven-Guard Operational Specification: Formulation of the seven-guard authority predicate (IsAuthGuards) requiring verified replay hash, matching replay, terminalizer presence, exhaustive search (kappa = 0), zero defect (delta = 0), descent witness, and replay freshness.
5. Worked Negative Instance: Analysis of an audited solver showing how missing Pareto-optimal truth tables and unseparated evaluator boundaries trigger firewall refusal, confining solver output to diagnostic residuals.
6. Mechanization of Seven Operational Guards: Machine-checked verification in Lean 4 proving that operational authority IsAuth_S factors through structural coproduct authority (is_auth_s_factors_through_is_auth).
7. Typed Component Bridge: Formalization of the discrete diagnostic cochain complex (C⁰, C¹, d⁰) and proof that non-repairable obstruction classes map to diagnostic terminals strictly disjoint from authority terminals and falsify truthful delta guards.

---

## 3. Mathematical Framework

- Two-Lane Architecture: The verification topology divides into an Obstruction Evidence Lane (defect detection, transition reindexing, and diagnostic composition) and a Descent Authority Lane (finite descent verification, finite-shadow evaluation, and residual closure).
- Constructor Disjointness: Enforcement of [q] in Q^1 does not imply Auth via the structural impossibility of Sum.inr = Sum.inl.
- Scoped Authority Boundaries: Explicit demarcation between ContractAuthority (schema fulfillment), VerifierScopedAuthority (rule satisfaction under a declared verifier), and SemanticAuthority (real-world truth, declared unavailable without a semantic adapter).

---

## 4. Computational Implementation and Conformance

The package includes an audited Python reference implementation under `code/mod_authority_firewall_core.py` and a unit test suite under `code/tests/`:
- Exact Rational Arithmetic: Exact representation of defect mass using `fractions.Fraction`.
- Strict Coproduct Sum Type: Strict runtime enforcement of binary coproduct contract requiring exactly one non-null tag-consistent payload of valid class (`AuthEvidence`, `ResidualClass`, or `ResidualFailure`), rejecting empty payloads, mismatched classes, and invalid tags.
- Seven-Guard Conjunction Validator: Strict runtime evaluation requiring actual boolean values for all seven certification flags (verified replay hash, matching replay, terminalizer presence, exhaustive search $\kappa = 0$, zero defect $\delta = 0$, descent witness, replay freshness), rejecting string-encoded flags or blank evidence IDs. The boolean flags represent externally verified certificate attributes rather than an in-band re-execution engine.
- Solver Audit Simulation: Simulation of the Section 4 adversarial audit scenario demonstrating fail-closed rejection of self-certification for stipulated inputs.

---

## 5. Evaluator Soundness and Non-Claims

This monograph assigns no authorization, changes no jurisdiction, and confers no institutional standing. It does not establish semantic truth or empirical realism. The Lean 4 theorem establishes structural coproduct disjointness within a declared type discipline; it does not claim to eliminate the irreducible trust root (C4: external verifier audit).

---

## 6. Scope Boundaries and Falsifiability

- Bounded Discrete Complexes: Formal results apply to finite type systems and discrete verification complexes.
- Categorical Conditional: The categorical form Nat(Omega_LambdaOmega, Auth) = empty remains conditional on a prose reduction and component bridge.
- Falsifiability: The framework is falsified if any valid term of type IsAuth(residualTerminal(r)) can be constructed, or if residual diagnostic evidence can directly trigger an authority gate without external descent evidence.

---

## 7. Deposit Contents

- `authority_firewall_monograph.md`: Canonical monograph manuscript.
- `authority_firewall_claim_ledger.md`: Claim status register.
- `the_authority_firewall_a_machine_checked_separation_of_evidence_from_authority_in_finite_systems_change_log.md`: Package version log.
- `code/mod_authority_firewall_core.py`: Python reference implementation.
- `code/tests/test_authority_firewall.py`: Unit test suite (11 tests).
- `docs/descriptions.md`: Scientific description register.
- `docs/references.md`: Bibliography and citation register.
- `lean4/ResidualNonCreation.lean`: Self-contained bundled Lean 4 verification kernel.
- `pyproject.toml`, `zenodo_metadata.json`, `LICENSE`, `LICENSE-CODE`: Metadata and packaging.
- `verify_deposit.py`, `scripts/regen_sha256sums.py`, `tools/rebuild_release.py`: Deterministic verification and release tooling.

---

## 8. Citation and Verification Notice

To verify the deposit:
``​`bash
py -3.12 -m pytest code/tests/test_authority_firewall.py
py -3.12 verify_deposit.py --test code/tests/test_authority_firewall.py
``​`

```

## `atlas/archive/070_pea/160_the_authority_firewall_a_machine_checked_separation_of_evidence_from_authority_in_finite_systems/docs/equation_locations.json`

- original: `atlas/archive/070_pea/160_the_authority_firewall_a_machine_checked_separation_of_evidence_from_authority_in_finite_systems/docs/equation_locations.json`
- sha256: `5ff3db750683b5a6f804d71b498d601b072c1502595ab8fdecf0445365a63e49`
- words: 9

```json
{"locations":[{"destination":{"page":0,"to":[342.12,585.55],"zoom":0.0},"equation_id":"ca7c107c-e3d0-587c-933f-60efb5cc8ded","equation_key":"E0001","expression_sha256":"eb7707b3e22f3b22fab2c7aaa26c17e7ed02e01f062a85e7c0af316b20ed574e","marker":"math-E0001-0001","occurrence":1},{"destination":{"page":0,"to":[239.65,561.64],"zoom":0.0},"equation_id":"6f4fd89d-94bb-5be7-a61f-76405704c7c4","equation_key":"E0002","expression_sha256":"d50620d0d524cde98ddbe8c75c3d475f80b7d324dcc7445c79c373cc871f01de","marker":"math-E0002-0002","occurrence":2},{"destination":{"page":0,"to":[143.22,448.06],"zoom":0.0},"equation_id":"3b4b1a9f-0c2e-566e-950a-b3109412879f","equation_key":"E0003","expression_sha256":"61b7c21c53b0b341efce65ac4440547ae59dd395e65eaa163a6a8d5661aeacb5","marker":"math-E0003-0003","occurrence":3},{"destination":{"page":1,"to":[406.31,515.52],"zoom":0.0},"equation_id":"20f5cd8c-8927-57b0-86be-15827baa170c","equation_key":"E0004","expression_sha256":"4e7aaec9c1d916a0340189a17d8faa7a25b8b9bc9241b15129f6823b514e71a7","marker":"math-E0004-0004","occurrence":4},{"destination":{"page":1,"to":[168.8,503.57],"zoom":0.0},"equation_id":"313bd817-a41e-5da9-bebc-97070a75d301","equation_key":"E0005","expression_sha256":"2f8bafe84e1c035e07ebe4959b37ab3734be03fdf4af2846ea0bce6d536a5523","marker":"math-E0005-0005","occurrence":5},{"destination":{"page":1,"to":[85.95,392.74],"zoom":0.0},"equation_id":"bfa12a0f-3828-5a8c-9295-ee8bf7e348eb","equation_key":"E0006","expression_sha256":"1c045b4a50d02fa461a6c554042a7cf0d9f60847561520f63bbb660db6bad01b","marker":"math-E0006-0006","occurrence":6},{"destination":{"page":1,"to":[206.8,356.87],"zoom":0.0},"equation_id":"b6d854f8-2fca-5c88-9b3e-24c7d5d66789","equation_key":"E0007","expression_sha256":"01983fbf35a04c1dc53db9f9c377834bfef90748513a176be64f48481158dd00","marker":"math-E0007-0007","occurrence":7},{"destination":{"page":1,"to":[431.63,356.87],"zoom":0.0},"equation_id":"81957d99-c7df-56b2-924d-b1bf887bfdee","equation_key":"E0008","expression_sha256":"13de19520e9083c35b3b8c8fc92b2060fea144b2e75fb8d2b4c0218572045d89","marker":"math-E0008-0008","occurrence":8},{"destination":{"page":1,"to":[236.49,344.92],"zoom":0.0},"equation_id":"fe7f3e10-fb93-5f97-bfff-4f65c1774eab","equation_key":"E0009","expression_sha256":"6a0aef0400efa3b54fcd0c830d4322fda484c173c6bbe24cd9bbe3e9d87110e8","marker":"math-E0009-0009","occurrence":9},{"destination":{"page":2,"to":[224.72,630.92],"zoom":0.0},"equation_id":"5c13b503-e9e7-5793-8087-bb9f56bce3c6","equation_key":"E0010","expression_sha256":"072d4064f08fdce8c6433f03e2519a165dcdcb2bdbb58efc1bfcdf138f766442","marker":"math-E0010-0010","occurrence":10},{"destination":{"page":2,"to":[423.57,630.92],"zoom":0.0},"equation_id":"678d57fb-1484-50cd-94e5-4887dc7def1a","equation_key":"E0011","expression_sha256":"196f36799a0279836bb7352875399ea4463d9b6d060548dfa11877e400f2f0a9","marker":"math-E0011-0011","occurrence":11},{"destination":{"page":2,"to":[132.7,612.98],"zoom":0.0},"equation_id":"0b3fae60-23f3-53db-bfc6-03041bbee92a","equation_key":"E0012","expression_sha256":"bb4b39a0fa3e20d13fd3b2d3e37ff32d88391732a62a8f97f980b39c4a0809a3","marker":"math-E0012-0012","occurrence":12},{"destination":{"page":2,"to":[278.23,601.03],"zoom":0.0},"equation_id":"313da1e0-f0b9-5b44-a51d-9b6c90ad3d20","equation_key":"E0013","expression_sha256":"b1027a33b58bb4f9f1bb454300be44560fee99056aa450d5d0e1f1d0f54b82b3","marker":"math-E0013-0013","occurrence":13},{"destination":{"page":2,"to":[117.89,587.82],"zoom":0.0},"equation_id":"e2cc2c10-6007-52b9-bc5a-dda57acc4f4b","equation_key":"E0014","expression_sha256":"63963f1cc71314e6f476de8dedfa6145e4cf4ecb9c6a6500732f55e1ad66ff69","marker":"math-E0014-0014","occurrence":14},{"destination":{"page":2,"to":[293.08,587.82],"zoom":0.0},"equation_id":"89a034ef-4390-55e4-86af-67f21351e6aa","equation_key":"E0015","expression_sha256":"ee88a2216c22257b395761e29977c59466389160705fa86198e79d85d2cff356","marker":"math-E0015-0015","occurrence":15},{"destination":{"page":2,"to":[126.37,563.91],"zoom":0.0},"equation_id":"62aa936e-b071-580e-9879-af6b98a5b7c7","equation_key":"E0016","expression_sha256":"8cc4aef5f8aa90ea7a257d4acf1d688ae3a0a5d2a6aca8c54dffa563b7483492","marker":"math-E0016-0016","occurrence":16},{"destination":{"page":2,"to":[323.03,563.91],"zoom":0.0},"equation_id":"825d6924-af25-5af5-aa42-32a194c68a1a","equation_key":"E0017","expression_sha256":"e1f4c187dce9da53523bd6cc49b52b8e08f3ca3dd3a0070f360c21596bf052ca","marker":"math-E0017-0017","occurrence":17},{"destination":{"page":2,"to":[350.38,551.96],"zoom":0.0},"equation_id":"7e86208b-5d13-5203-be7a-647528b73829","equation_key":"E0018","expression_sha256":"f8b4bdd2d3f99db67cb756bd49e8534a81f5cb2d74c5abac25a110d0b9639ad8","marker":"math-E0018-0018","occurrence":18},{"destination":{"page":2,"to":[85.95,540.0],"zoom":0.0},"equation_id":"92cf4c9c-fb5f-5fd0-bcf4-6f2231770bb5","equation_key":"E0019","expression_sha256":"2021f3b227b321cad762ee904fe072381bdf1e066364997ff9f96204183eba77","marker":"math-E0019-0019","occurrence":19},{"destination":{"page":2,"to":[122.07,528.05],"zoom":0.0},"equation_id":"7e86208b-5d13-5203-be7a-647528b73829","equation_key":"E0018","expression_sha256":"f8b4bdd2d3f99db67cb756bd49e8534a81f5cb2d74c5abac25a110d0b9639ad8","marker":"math-E0018-0020","occurrence":20},{"destination":{"page":2,"to":[306.19,528.05],"zoom":0.0},"equation_id":"f3b6796f-3ca0-53b0-9a0f-5eca2a9d41e2","equation_key":"E0020","expression_sha256":"2e7d2c03a9507ae265ecf5b5356885a53393a2029d241394997265a1a25aefc6","marker":"math-E0020-0021","occurrence":21},{"destination":{"page":2,"to":[334.82,528.05],"zoom":0.0},"equation_id":"070471c0-1c67-568b-b20d-ddba303981be","equation_key":"E0021","expression_sha256":"a37fb7564a30d0ff96bed4c3fa7eb2b11a7e54ae26593d022c3f384ea3e6c621","marker":"math-E0021-0022","occurrence":22},{"destination":{"page":2,"to":[456.72,516.09],"zoom":0.0},"equation_id":"92cf4c9c-fb5f-5fd0-bcf4-6f2231770bb5","equation_key":"E0019","expression_sha256":"2021f3b227b321cad762ee904fe072381bdf1e066364997ff9f96204183eba77","marker":"math-E0019-0023","occurrence":23},{"destination":{"page":2,"to":[130.78,492.18],"zoom":0.0},"equation_id":"e4097e2f-b599-5cef-a163-d49b442f1dd1","equation_key":"E0022","expression_sha256":"9b68cd6c79e7e766a081393dc326ead53268944f04a9cf1d89c8430ed9f8e998","marker":"math-E0022-0024","occurrence":24},{"destination":{"page":2,"to":[343.18,414.47],"zoom":0.0},"equation_id":"bfa12a0f-3828-5a8c-9295-ee8bf7e348eb","equation_key":"E0006","expression_sha256":"1c045b4a50d02fa461a6c554042a7cf0d9f60847561520f63bbb660db6bad01b","marker":"math-E0006-0025","occurrence":25},{"destination":{"page":2,"to":[125.23,315.6],"zoom":0.0},"equation_id":"94210f5a-f348-5973-9501-fde75d29c973","equation_key":"E0023","expression_sha256":"7043c3683ac65a52faeeb4a5de4e8c063b161a2105b80d0e5ccf7327fd256425","marker":"math-E0023-0026","occurrence":26},{"destination":{"page":2,"to":[365.75,315.6],"zoom":0.0},"equation_id":"0b3fae60-23f3-53db-bfc6-03041bbee92a","equation_key":"E0012","expression_sha256":"bb4b39a0fa3e20d13fd3b2d3e37ff32d88391732a62a8f97f980b39c4a0809a3","marker":"math-E0012-0027","occurrence":27},{"destination":{"page":2,"to":[474.57,315.6],"zoom":0.0},"equation_id":"e6dc7075-d31b-5474-8d51-05b5610f272f","equation_key":"E0024","expression_sha256":"72bfc61a51531ba9b94c4e7ada2e97cdd6eeb8828e4e981fac9a99bcc7f482bc","marker":"math-E0024-0028","occurrence":28},{"destination":{"page":2,"to":[120.95,303.64],"zoom":0.0},"equation_id":"bfa12a0f-3828-5a8c-9295-ee8bf7e348eb","equation_key":"E0006","expression_sha256":"1c045b4a50d02fa461a6c554042a7cf0d9f60847561520f63bbb660db6bad01b","marker":"math-E0006-0029","occurrence":29},{"destination":{"page":2,"to":[125.88,267.78],"zoom":0.0},"equation_id":"568a1f60-0628-553f-b1eb-0e1f262ed58b","equation_key":"E0025","expression_sha256":"b7deae48977857d647033385c02268301d558488108f6b88759c3c954e3e0fb6","marker":"math-E0025-0030","occurrence":30},{"destination":{"page":2,"to":[125.17,243.87],"zoom":0.0},"equation_id":"b774bbcc-28e6-585e-8b74-e2dfd84a0ea0","equation_key":"E0026","expression_sha256":"1d3896b06924d547a3bed174880fe0c929dfb48aaf36204217f3ef65d44c8206","marker":"math-E0026-0031","occurrence":31},{"destination":{"page":2,"to":[347.38,213.98],"zoom":0.0},"equation_id":"825d6924-af25-5af5-aa42-32a194c68a1a","equation_key":"E0017","expression_sha256":"e1f4c187dce9da53523bd6cc49b52b8e08f3ca3dd3a0070f360c21596bf052ca","marker":"math-E0017-0032","occurrence":32},{"destination":{"page":2,"to":[126.18,127.06],"zoom":0.0},"equation_id":"6818b91d-2b12-506c-a907-35835518d20e","equation_key":"E0027","expression_sha256":"65fee4ff82813ea3b024bd5cc3973bc80dde197ee892732bd07439784eeb730b","marker":"math-E0027-0033","occurrence":33},{"destination":{"page":2,"to":[127.17,91.19],"zoom":0.0},"equation_id":"6de053f9-2719-51e8-95cd-63d1d9ec3ad7","equation_key":"E0028","expression_sha256":"e3ca2036b01e6cada18192b56820778dfcf4340bb9eb946de239739cca4f03d4","marker":"math-E0028-0034","occurrence":34},{"destination":{"page":3,"to":[151.34,710.04],"zoom":0.0},"equation_id":"b6d854f8-2fca-5c88-9b3e-24c7d5d66789","equation_key":"E0007","expression_sha256":"01983fbf35a04c1dc53db9f9c377834bfef90748513a176be64f48481158dd00","marker":"math-E0007-0035","occurrence":35},{"destination":{"page":3,"to":[172.73,698.08],"zoom":0.0},"equation_id":"81957d99-c7df-56b2-924d-b1bf887bfdee","equation_key":"E0008","expression_sha256":"13de19520e9083c35b3b8c8fc92b2060fea144b2e75fb8d2b4c0218572045d89","marker":"math-E0008-0036","occurrence":36},{"destination":{"page":3,"to":[72.0,686.13],"zoom":0.0},"equation_id":"8f81fac6-472b-5d96-8b2b-dc366c841fa7","equation_key":"E0029","expression_sha256":"3a05b82054da514b2cc12dc587f4363633dbe0b728131903fa4136a7d9c9c3e3","marker":"math-E0029-0037","occurrence":37},{"destination":{"page":3,"to":[299.74,357.35],"zoom":0.0},"equation_id":"a8b4bd43-9c23-5174-9fa8-8a11591bdc9d","equation_key":"E0030","expression_sha256":"8de0b3c47f112c59745f717a626932264c422a7563954872e237b223af4ad643","marker":"math-E0030-0038","occurrence":38},{"destination":{"page":3,"to":[352.9,357.35],"zoom":0.0},"equation_id":"5f99b3b8-6a0d-52b4-ac12-5b3df616f038","equation_key":"E0031","expression_sha256":"2d711642b726b04401627ca9fbac32f5c8530fb1903cc4db02258717921a4881","marker":"math-E0031-0039","occurrence":39},{"destination":{"page":3,"to":[72.0,355.2],"zoom":0.0},"equation_id":"0828d550-cfc8-5299-8460-c0606e2c7b71","equation_key":"E0032","expression_sha256":"278031676e1d25694aeb9202d145a5a12b3b2a63e27c8e1e663ae5f0b8d33850","marker":"math-E0032-0040","occurrence":40},{"destination":{"page":3,"to":[99.63,303.55],"zoom":0.0},"equation_id":"ea2d75cd-1e31-516d-b581-bfe98449a248","equation_key":"E0033","expression_sha256":"dd87c312dd6ddac845c9c7c0ec1f908b42d6e79e0a91091c2c34b0e89555fb09","marker":"math-E0033-0041","occurrence":41},{"destination":{"page":3,"to":[217.53,291.6],"zoom":0.0},"equation_id":"b1864650-e2ff-5012-ac45-34e0a79bbab1","equation_key":"E0034","expression_sha256":"a68a73a180484a0ce9262cd5104913e58aa842db9ca47d5a699e3d28e26d8d00","marker":"math-E0034-0042","occurrence":42},{"destination":{"page":3,"to":[321.23,291.6],"zoom":0.0},"equation_id":"1667e5bf-56fd-5342-8b19-fa489adb35d4","equation_key":"E0035","expression_sha256":"5235caab4fa32c568b24c4af5a28aa0bcbaa3e376dfeed2b11c7bfe2a452d4ad","marker":"math-E0035-0043","occurrence":43},{"destination":{"page":3,"to":[230.21,267.69],"zoom":0.0},"equation_id":"f4b8b00f-47e0-56e8-8c76-69d3ab87024e","equation_key":"E0036","expression_sha256":"944b443fe07ae44be48989b1fc1860af5dea093214b041cade83d38408633ee5","marker":"math-E0036-0044","occurrence":44},{"destination":{"page":3,"to":[179.76,207.66],"zoom":0.0},"equation_id":"ea2d75cd-1e31-516d-b581-bfe98449a248","equation_key":"E0033","expression_sha256":"dd87c312dd6ddac845c9c7c0ec1f908b42d6e79e0a91091c2c34b0e89555fb09","marker":"math-E0033-0045","occurrence":45},{"destination":{"page":3,"to":[162.9,185.74],"zoom":0.0},"equation_id":"ea2d75cd-1e31-516d-b581-bfe98449a248","equation_key":"E0033","expression_sha256":"dd87c312dd6ddac845c9c7c0ec1f908b42d6e79e0a91091c2c34b0e89555fb09","marker":"math-E0033-0046","occurrence":46},{"destination":{"page":3,"to":[345.08,174.79],"zoom":0.0},"equation_id":"ea2d75cd-1e31-516d-b581-bfe98449a248","equation_key":"E0033","expression_sha256":"dd87c312dd6ddac845c9c7c0ec1f908b42d6e79e0a91091c2c34b0e89555fb09","marker":"math-E0033-0047","occurrence":47},{"destination":{"page":3,"to":[87.64,152.87],"zoom":0.0},"equation_id":"08b51fb8-2a46-56cf-ac08-d8cc2b0cdd81","equation_key":"E0037","expression_sha256":"0ee484e8501a7aadf01e7d9f5f0abe29a5ae0a6a02b5d2ed3b4be549dd998ccd","marker":"math-E0037-0048","occurrence":48},{"destination":{"page":3,"to":[127.17,152.87],"zoom":0.0},"equation_id":"bfdcd123-4797-5f86-b435-7d756c1eb44a","equation_key":"E0038","expression_sha256":"d0a9c2c644e749dd1629186c2acbfce21090bb8e0c5666bf2a1f907e63222a62","marker":"math-E0038-0049","occurrence":49},{"destination":{"page":3,"to":[236.82,89.97],"zoom":0.0},"equation_id":"825d6924-af25-5af5-aa42-32a194c68a1a","equation_key":"E0017","expression_sha256":"e1f4c187dce9da53523bd6cc49b52b8e08f3ca3dd3a0070f360c21596bf052ca","marker":"math-E0017-0050","occurrence":50},{"destination":{"page":3,"to":[285.62,89.97],"zoom":0.0},"equation_id":"fe7f3e10-fb93-5f97-bfff-4f65c1774eab","equation_key":"E0009","expression_sha256":"6a0aef0400efa3b54fcd0c830d4322fda484c173c6bbe24cd9bbe3e9d87110e8","marker":"math-E0009-0051","occurrence":51},{"destination":{"page":4,"to":[207.06,710.04],"zoom":0.0},"equation_id":"2e51cfd5-5922-546d-80b3-61216d1b702f","equation_key":"E0039","expression_sha256":"c714218dd4336db3941796a90100bb08a426f57d23ec67f46031c0d6f57707c6","marker":"math-E0039-0052","occurrence":52},{"destination":{"page":4,"to":[518.21,691.4],"zoom":0.0},"equation_id":"2e51cfd5-5922-546d-80b3-61216d1b702f","equation_key":"E0039","expression_sha256":"c714218dd4336db3941796a90100bb08a426f57d23ec67f46031c0d6f57707c6","marker":"math-E0039-0053","occurrence":53},{"destination":{"page":4,"to":[472.25,635.32],"zoom":0.0},"equation_id":"8f81fac6-472b-5d96-8b2b-dc366c841fa7","equation_key":"E0029","expression_sha256":"3a05b82054da514b2cc12dc587f4363633dbe0b728131903fa4136a7d9c9c3e3","marker":"math-E0029-0054","occurrence":54},{"destination":{"page":4,"to":[192.49,307.97],"zoom":0.0},"equation_id":"848718cb-be87-521f-99a3-de37b5f475f7","equation_key":"E0040","expression_sha256":"51e96217a00a924d904a4659a40e43e34bfae33be855b371e860f7ad206b8aff","marker":"math-E0040-0055","occurrence":55},{"destination":{"page":4,"to":[335.86,307.97],"zoom":0.0},"equation_id":"8f81fac6-472b-5d96-8b2b-dc366c841fa7","equation_key":"E0029","expression_sha256":"3a05b82054da514b2cc12dc587f4363633dbe0b728131903fa4136a7d9c9c3e3","marker":"math-E0029-0056","occurrence":56},{"destination":{"page":4,"to":[160.75,296.02],"zoom":0.0},"equation_id":"81957d99-c7df-56b2-924d-b1bf887bfdee","equation_key":"E0008","expression_sha256":"13de19520e9083c35b3b8c8fc92b2060fea144b2e75fb8d2b4c0218572045d89","marker":"math-E0008-0057","occurrence":57},{"destination":{"page":4,"to":[72.0,275.95],"zoom":0.0},"equation_id":"c0d04643-f7e8-5c09-ac63-98ffc610f5d9","equation_key":"E0041","expression_sha256":"7044a2f0ae9ac52334a1c6ac0f7effb42f0707748a272e66f3dcba63ccf31ac7","marker":"math-E0041-0058","occurrence":58},{"destination":{"page":4,"to":[72.0,263.51],"zoom":0.0},"equation_id":"74cb3f22-e9c6-58bd-bbb6-ce8f00cb2a3c","equation_key":"E0042","expression_sha256":"d0871a95829742bae020e686b8fc9589810a736afcc7d862a5ea96d6c5754a8a","marker":"math-E0042-0059","occurrence":59},{"destination":{"page":4,"to":[204.2,236.24],"zoom":0.0},"equation_id":"b17ab58f-ce35-5e02-a0f7-31986542be2f","equation_key":"E0043","expression_sha256":"454349e422f05297191ead13e21d3db520e5abef52055e4964b82fb213f593a1","marker":"math-E0043-0060","occurrence":60},{"destination":{"page":4,"to":[72.0,234.09],"zoom":0.0},"equation_id":"229ed1cc-e9de-5f5d-9779-1b99168e2452","equation_key":"E0044","expression_sha256":"7268f4f49f2ee4840986747b7f44f828779f02954b13d2743288ba435a011fdc","marker":"math-E0044-0061","occurrence":61},{"destination":{"page":4,"to":[512.01,182.44],"zoom":0.0},"equation_id":"11faa48c-e044-5014-b497-d9d156532549","equation_key":"E0045","expression_sha256":"933aa9b9ebc2dee4a15782e27d5877a8c300e2a0afbdd404096b919b17d72ffa","marker":"math-E0045-0062","occurrence":62},{"destination":{"page":4,"to":[151.96,170.49],"zoom":0.0},"equation_id":"20f782bc-dd7a-5e6f-a7df-2971539ec128","equation_key":"E0046","expression_sha256":"608b760df9a5fa856b0d8cc2991183900588c0ae63ebef204846f34cfa637c3f","marker":"math-E0046-0063","occurrence":63},{"destination":{"page":4,"to":[373.25,116.69],"zoom":0.0},"equation_id":"b09cf7c8-b4ca-510f-9a35-18aed57c5eec","equation_key":"E0047","expression_sha256":"0652b22f2dd24de569a37ede49da5e995cf9434326916c2dfc74e9ee1b9b9f8a","marker":"math-E0047-0064","occurrence":64},{"destination":{"page":5,"to":[207.64,649.56],"zoom":0.0},"equation_id":"d1b1040d-abfe-5f78-991f-39b91c25f3ea","equation_key":"E0048","expression_sha256":"4e72d1dcc41c6adab4befd28f40c96e83e2b5310f85b7af7d4b8b8a70324d8d0","marker":"math-E0048-0065","occurrence":65},{"destination":{"page":5,"to":[446.53,649.56],"zoom":0.0},"equation_id":"7629264b-0c32-51d4-a46c-ca46afaa5297","equation_key":"E0049","expression_sha256":"363171b663efddf66984b14aa22f6c8ad6c6e5967d27fcf71d596d8fab75ee31","marker":"math-E0049-0066","occurrence":66},{"destination":{"page":5,"to":[72.0,637.6],"zoom":0.0},"equation_id":"be49f9fa-3e2b-54cf-86cd-bd1643ff6228","equation_key":"E0050","expression_sha256":"a033c569c8718742c5b9fa341a780dbc759736e06e067d4df1ebf6927e4c20b6","marker":"math-E0050-0067","occurrence":67},{"destination":{"page":5,"to":[214.39,637.6],"zoom":0.0},"equation_id":"09bfbcca-e0e6-5146-a794-fe3905250cbc","equation_key":"E0051","expression_sha256":"84ba869df135cd4a2eb2aed1922a0a7cb2b3a7ca9b05117e555f9c41c627cbd0","marker":"math-E0051-0068","occurrence":68},{"destination":{"page":5,"to":[402.35,637.6],"zoom":0.0},"equation_id":"5ef18873-c6d6-591a-80dd-31f268ef1802","equation_key":"E0052","expression_sha256":"763313bce11905112353dc5dc83ff2d516d0ab647f111e135d0ed5da92bf3fea","marker":"math-E0052-0069","occurrence":69},{"destination":{"page":5,"to":[475.76,637.6],"zoom":0.0},"equation_id":"affe6dbd-f1ed-57fa-bbec-4658b73afd44","equation_key":"E0053","expression_sha256":"515c924b564ede60cf58edc35ad662538bbe740a412b26bd539376c04caad45e","marker":"math-E0053-0070","occurrence":70},{"destination":{"page":5,"to":[295.1,625.64],"zoom":0.0},"equation_id":"928762d7-abc6-5b8c-927c-2888d732f8c9","equation_key":"E0054","expression_sha256":"d51be8ddc0d648b9f9e1ab2ddc6a9b5921bdcffc5ff78712f128304a4fd56a5e","marker":"math-E0054-0071","occurrence":71},{"destination":{"page":5,"to":[199.11,595.76],"zoom":0.0},"equation_id":"75cd6bda-d11c-5d18-b2b5-5a5638bc9864","equation_key":"E0055","expression_sha256":"a6be10a383c0ff110430a7d843148d1bb94c688d96c59b636611155e95a71ad8","marker":"math-E0055-0072","occurrence":72},{"destination":{"page":5,"to":[72.0,583.8],"zoom":0.0},"equation_id":"c0401f2f-d9fa-5017-aa78-3e00f901db01","equation_key":"E0056","expression_sha256":"45abab70630d51ff20c7bf047879d0e48a614b14c9de175b289fa3f53c5df6af","marker":"math-E0056-0073","occurrence":73},{"destination":{"page":5,"to":[72.0,579.7],"zoom":0.0},"equation_id":"aea1c881-e9a1-5094-ac04-f272bb707a76","equation_key":"E0057","expression_sha256":"9052604cb95dd7558f2204bdc01e7b072088ed00fbca7f9b6e71fbdeb4120a56","marker":"math-E0057-0074","occurrence":74},{"destination":{"page":5,"to":[432.72,527.36],"zoom":0.0},"equation_id":"75cd6bda-d11c-5d18-b2b5-5a5638bc9864","equation_key":"E0055","expression_sha256":"a6be10a383c0ff110430a7d843148d1bb94c688d96c59b636611155e95a71ad8","marker":"math-E0055-0075","occurrence":75},{"destination":{"page":6,"to":[230.66,149.6],"zoom":0.0},"equation_id":"8f81fac6-472b-5d96-8b2b-dc366c841fa7","equation_key":"E0029","expression_sha256":"3a05b82054da514b2cc12dc587f4363633dbe0b728131903fa4136a7d9c9c3e3","marker":"math-E0029-0076","occurrence":76},{"destination":{"page":6,"to":[230.66,115.08],"zoom":0.0},"equation_id":"81957d99-c7df-56b2-924d-b1bf887bfdee","equation_key":"E0008","expression_sha256":"13de19520e9083c35b3b8c8fc92b2060fea144b2e75fb8d2b4c0218572045d89","marker":"math-E0008-0077","occurrence":77},{"destination":{"page":7,"to":[230.66,689.98],"zoom":0.0},"equation_id":"11faa48c-e044-5014-b497-d9d156532549","equation_key":"E0045","expression_sha256":"933aa9b9ebc2dee4a15782e27d5877a8c300e2a0afbdd404096b919b17d72ffa","marker":"math-E0045-0078","occurrence":78},{"destination":{"page":7,"to":[230.66,633.54],"zoom":0.0},"equation_id":"c6143bc4-cec3-5c22-8234-89a724c71c4b","equation_key":"E0058","expression_sha256":"acc4caec41fdbeb542b5b4d5559581e0cebd9c4120a5c7630be45a7a5121f537","marker":"math-E0058-0079","occurrence":79},{"destination":{"page":7,"to":[478.43,633.54],"zoom":0.0},"equation_id":"2f0f8c98-42af-5a70-83be-51c988f1ec40","equation_key":"E0059","expression_sha256":"e3b98a4da31a127d4bde6e43033f66ba274cab0eb7eb1c70ec41402bf6273dd8","marker":"math-E0059-0080","occurrence":80},{"destination":{"page":7,"to":[230.66,609.98],"zoom":0.0},"equation_id":"09bfbcca-e0e6-5146-a794-fe3905250cbc","equation_key":"E0051","expression_sha256":"84ba869df135cd4a2eb2aed1922a0a7cb2b3a7ca9b05117e555f9c41c627cbd0","marker":"math-E0051-0081","occurrence":81},{"destination":{"page":7,"to":[474.97,462.58],"zoom":0.0},"equation_id":"f4b8b00f-47e0-56e8-8c76-69d3ab87024e","equation_key":"E0036","expression_sha256":"944b443fe07ae44be48989b1fc1860af5dea093214b041cade83d38408633ee5","marker":"math-E0036-0082","occurrence":82},{"destination":{"page":8,"to":[111.53,306.12],"zoom":0.0},"equation_id":"8f81fac6-472b-5d96-8b2b-dc366c841fa7","equation_key":"E0029","expression_sha256":"3a05b82054da514b2cc12dc587f4363633dbe0b728131903fa4136a7d9c9c3e3","marker":"math-E0029-0083","occurrence":83},{"destination":{"page":8,"to":[72.0,202.07],"zoom":0.0},"equation_id":"c0401f2f-d9fa-5017-aa78-3e00f901db01","equation_key":"E0056","expression_sha256":"45abab70630d51ff20c7bf047879d0e48a614b14c9de175b289fa3f53c5df6af","marker":"math-E0056-0084","occurrence":84},{"destination":{"page":8,"to":[178.61,172.18],"zoom":0.0},"equation_id":"3b4b1a9f-0c2e-566e-950a-b3109412879f","equation_key":"E0003","expression_sha256":"61b7c21c53b0b341efce65ac4440547ae59dd395e65eaa163a6a8d5661aeacb5","marker":"math-E0003-0085","occurrence":85},{"destination":{"page":8,"to":[513.5,160.23],"zoom":0.0},"equation_id":"fde58fa7-8d27-5efe-9320-56ddb58df634","equation_key":"E0060","expression_sha256":"3f39d5c348e5b79d06e842c114e6cc571583bbf44e4b0ebfda1a01ec05745d43","marker":"math-E0060-0086","occurrence":86},{"destination":{"page":8,"to":[117.86,148.27],"zoom":0.0},"equation_id":"281d71a3-ed8a-5536-9dea-5cab525a043a","equation_key":"E0061","expression_sha256":"de5a6f78116eca62d7fc5ce159d23ae6b889b365a1739ad2cf36f925a140d0cc","marker":"math-E0061-0087","occurrence":87},{"destination":{"page":8,"to":[165.72,136.32],"zoom":0.0},"equation_id":"afc1ed2f-b31b-5103-8259-8110bdb5f00f","equation_key":"E0062","expression_sha256":"1b64d77e0ef736604c1310ccd038f1ac45516a67e98e63aa2409992d0584603f","marker":"math-E0062-0088","occurrence":88},{"destination":{"page":8,"to":[291.17,123.23],"zoom":0.0},"equation_id":"a6f72dcc-4d0d-5a72-bb34-0b02bd6e39af","equation_key":"E0063","expression_sha256":"3d6da081bf68bdb2516b7f1d3e690e96149f00ffd60740d98c9a9ef654fc80e4","marker":"math-E0063-0089","occurrence":89},{"destination":{"page":8,"to":[455.55,123.23],"zoom":0.0},"equation_id":"bd2f5bf2-dc63-583b-a012-37f06bb68015","equation_key":"E0064","expression_sha256":"4bab02d584adcb84b9085a639e81224beef78fecce796a8e3110029c7da33a13","marker":"math-E0064-0090","occurrence":90},{"destination":{"page":9,"to":[224.33,635.07],"zoom":0.0},"equation_id":"ea2d75cd-1e31-516d-b581-bfe98449a248","equation_key":"E0033","expression_sha256":"dd87c312dd6ddac845c9c7c0ec1f908b42d6e79e0a91091c2c34b0e89555fb09","marker":"math-E0033-0091","occurrence":91},{"destination":{"page":9,"to":[189.14,470.69],"zoom":0.0},"equation_id":"ea2d75cd-1e31-516d-b581-bfe98449a248","equation_key":"E0033","expression_sha256":"dd87c312dd6ddac845c9c7c0ec1f908b42d6e79e0a91091c2c34b0e89555fb09","marker":"math-E0033-0092","occurrence":92},{"destination":{"page":9,"to":[389.51,470.69],"zoom":0.0},"equation_id":"c877ffa8-4e3c-5232-bd7a-d9672a764ca2","equation_key":"E0065","expression_sha256":"e52a5caaf1ddcd31a232512781845b703ee90f03eaad0358fd7b768067226651","marker":"math-E0065-0093","occurrence":93},{"destination":{"page":9,"to":[406.18,458.73],"zoom":0.0},"equation_id":"6eb4b2c3-54d6-5fa9-8a20-3daa23f55eac","equation_key":"E0066","expression_sha256":"e73d352b76efcc27abe5d64ba2447f3fdf5a2e2227c19007a1e0b93940cd1904","marker":"math-E0066-0094","occurrence":94},{"destination":{"page":9,"to":[147.61,446.78],"zoom":0.0},"equation_id":"6c05d2f2-8515-5d68-afe6-acb599e7be98","equation_key":"E0067","expression_sha256":"1feae820e8dbf23a6ecad66f7b803da1f9f867c67abc9721cbb71d8d27aad050","marker":"math-E0067-0095","occurrence":95},{"destination":{"page":9,"to":[498.26,446.78],"zoom":0.0},"equation_id":"d6422d39-cdf6-583b-b90f-bff65d2307e8","equation_key":"E0068","expression_sha256":"86057eb695ff12af9331d62245499e6dedc3eb2a28d8026c307560907a39d153","marker":"math-E0068-0096","occurrence":96},{"destination":{"page":9,"to":[285.07,434.82],"zoom":0.0},"equation_id":"8bf08793-b1ca-5c9a-94b1-225ddb1aa557","equation_key":"E0069","expression_sha256":"6f1348c159970317f86319fad69ea6f9188190549fc8254a1bde22b158a98691","marker":"math-E0069-0097","occurrence":97},{"destination":{"page":9,"to":[223.71,422.87],"zoom":0.0},"equation_id":"bfdcd123-4797-5f86-b435-7d756c1eb44a","equation_key":"E0038","expression_sha256":"d0a9c2c644e749dd1629186c2acbfce21090bb8e0c5666bf2a1f907e63222a62","marker":"math-E0038-0098","occurrence":98},{"destination":{"page":9,"to":[314.56,422.87],"zoom":0.0},"equation_id":"85ae446d-696f-5f14-be0d-d03c9f3dff52","equation_key":"E0070","expression_sha256":"f6be22a2f4afcb6cc3f3aedbe563cfd9831586d478144978b5049debf1263fff","marker":"math-E0070-0099","occurrence":99},{"destination":{"page":9,"to":[447.86,398.96],"zoom":0.0},"equation_id":"f2ea6ea4-0227-523e-9578-ff9c0f34dae8","equation_key":"E0071","expression_sha256":"3fc3db60c4618916575f61935a9c1c3f1d20455a071871b4227ace12164edacb","marker":"math-E0071-0100","occurrence":100},{"destination":{"page":9,"to":[489.39,398.96],"zoom":0.0},"equation_id":"b3675336-a7ab-546f-8217-48b639fe7f1b","equation_key":"E0072","expression_sha256":"306d38fb9179d9752d81b8e16601652eac6246ef2f48e8b2aa3454fd8c17d528","marker":"math-E0072-0101","occurrence":101},{"destination":{"page":9,"to":[210.55,387.0],"zoom":0.0},"equation_id":"782a16c4-49a0-5b08-acdb-98bc058ad38b","equation_key":"E0073","expression_sha256":"67eef4f4b223dadb9404fd1a7648a8079d02836be18507345c12400784e5b3c0","marker":"math-E0073-0102","occurrence":102},{"destination":{"page":9,"to":[254.96,387.0],"zoom":0.0},"equation_id":"0ed0f2ce-f10c-52e9-b75a-dfe9f20d7c0b","equation_key":"E0074","expression_sha256":"31e432d5029761a8cb029a7d062e395759395248182425dad688873df3bec842","marker":"math-E0074-0103","occurrence":103},{"destination":{"page":9,"to":[203.36,363.09],"zoom":0.0},"equation_id":"c877ffa8-4e3c-5232-bd7a-d9672a764ca2","equation_key":"E0065","expression_sha256":"e52a5caaf1ddcd31a232512781845b703ee90f03eaad0358fd7b768067226651","marker":"math-E0065-0104","occurrence":104},{"destination":{"page":9,"to":[284.58,363.09],"zoom":0.0},"equation_id":"ea2d75cd-1e31-516d-b581-bfe98449a248","equation_key":"E0033","expression_sha256":"dd87c312dd6ddac845c9c7c0ec1f908b42d6e79e0a91091c2c34b0e89555fb09","marker":"math-E0033-0105","occurrence":105},{"destination":{"page":9,"to":[99.9,303.32],"zoom":0.0},"equation_id":"ea2d75cd-1e31-516d-b581-bfe98449a248","equation_key":"E0033","expression_sha256":"dd87c312dd6ddac845c9c7c0ec1f908b42d6e79e0a91091c2c34b0e89555fb09","marker":"math-E0033-0106","occurrence":106},{"destination":{"page":9,"to":[419.61,181.82],"zoom":0.0},"equation_id":"5216aebe-e595-56dc-b808-03de14f2ade1","equation_key":"E0075","expression_sha256":"e9095dbea2d6787b166f2f765eab51969540ef4ad92fbf52a67123f57362404f","marker":"math-E0075-0107","occurrence":107},{"destination":{"page":9,"to":[466.0,181.82],"zoom":0.0},"equation_id":"2ab780db-7516-5c71-b06c-32585518b0ed","equation_key":"E0076","expression_sha256":"59e2c984ce494952d3cb444733daa47cfe213770140dca07ead946b4bd5ada91","marker":"math-E0076-0108","occurrence":108},{"destination":{"page":11,"to":[160.1,374.85],"zoom":0.0},"equation_id":"229ed1cc-e9de-5f5d-9779-1b99168e2452","equation_key":"E0044","expression_sha256":"7268f4f49f2ee4840986747b7f44f828779f02954b13d2743288ba435a011fdc","marker":"math-E0044-0109","occurrence":109},{"destination":{"page":11,"to":[192.9,327.03],"zoom":0.0},"equation_id":"e8a4bbda-ae5c-5945-b46c-1fe4a5d38270","equation_key":"E0077","expression_sha256":"c72a12f5bb5fe35160a56eaf1c9963e2aad4cf1c71209ba3e4ae9e8100bfbc3c","marker":"math-E0077-0110","occurrence":110},{"destination":{"page":12,"to":[158.6,641.05],"zoom":0.0},"equation_id":"3b4b1a9f-0c2e-566e-950a-b3109412879f","equation_key":"E0003","expression_sha256":"61b7c21c53b0b341efce65ac4440547ae59dd395e65eaa163a6a8d5661aeacb5","marker":"math-E0003-0111","occurrence":111},{"destination":{"page":12,"to":[104.27,599.21],"zoom":0.0},"equation_id":"fde58fa7-8d27-5efe-9320-56ddb58df634","equation_key":"E0060","expression_sha256":"3f39d5c348e5b79d06e842c114e6cc571583bbf44e4b0ebfda1a01ec05745d43","marker":"math-E0060-0112","occurrence":112},{"destination":{"page":12,"to":[180.51,599.21],"zoom":0.0},"equation_id":"281d71a3-ed8a-5536-9dea-5cab525a043a","equation_key":"E0061","expression_sha256":"de5a6f78116eca62d7fc5ce159d23ae6b889b365a1739ad2cf36f925a140d0cc","marker":"math-E0061-0113","occurrence":113},{"destination":{"page":12,"to":[263.59,575.3],"zoom":0.0},"equation_id":"58f35d76-7307-5c90-9053-a46930cb3718","equation_key":"E0078","expression_sha256":"7ec11c1cc29d56f4b459c4725eca2dd15d748e3a7425c45804bff83aeb2dfad3","marker":"math-E0078-0114","occurrence":114},{"destination":{"page":12,"to":[354.12,563.34],"zoom":0.0},"equation_id":"935e55ee-b572-50f3-8666-9bf97e94738e","equation_key":"E0079","expression_sha256":"a25513c7e0f6eaa80a3337ee18081b9e2ed09e00af8531c8f7bb2542764027e7","marker":"math-E0079-0115","occurrence":115},{"destination":{"page":12,"to":[140.52,539.43],"zoom":0.0},"equation_id":"935e55ee-b572-50f3-8666-9bf97e94738e","equation_key":"E0079","expression_sha256":"a25513c7e0f6eaa80a3337ee18081b9e2ed09e00af8531c8f7bb2542764027e7","marker":"math-E0079-0116","occurrence":116},{"destination":{"page":12,"to":[458.94,539.43],"zoom":0.0},"equation_id":"935e55ee-b572-50f3-8666-9bf97e94738e","equation_key":"E0079","expression_sha256":"a25513c7e0f6eaa80a3337ee18081b9e2ed09e00af8531c8f7bb2542764027e7","marker":"math-E0079-0117","occurrence":117},{"destination":{"page":12,"to":[500.57,527.48],"zoom":0.0},"equation_id":"fde58fa7-8d27-5efe-9320-56ddb58df634","equation_key":"E0060","expression_sha256":"3f39d5c348e5b79d06e842c114e6cc571583bbf44e4b0ebfda1a01ec05745d43","marker":"math-E0060-0118","occurrence":118},{"destination":{"page":12,"to":[529.11,527.48],"zoom":0.0},"equation_id":"281d71a3-ed8a-5536-9dea-5cab525a043a","equation_key":"E0061","expression_sha256":"de5a6f78116eca62d7fc5ce159d23ae6b889b365a1739ad2cf36f925a140d0cc","marker":"math-E0061-0119","occurrence":119},{"destination":{"page":12,"to":[336.93,360.1],"zoom":0.0},"equation_id":"be8747b2-a2be-5087-8128-4f16a7b42b46","equation_key":"E0080","expression_sha256":"d65d75b1e6562713a3936bb38fdfe6832fb5b96c946de58f7ce0992057665aa8","marker":"math-E0080-0120","occurrence":120},{"destination":{"page":12,"to":[177.16,318.26],"zoom":0.0},"equation_id":"46195f60-0ae1-5a12-b501-4229c7d295e2","equation_key":"E0081","expression_sha256":"8d50b5beb7fe1e79d493a28bd7b5833f3403ebe867c4ac17d3967b67cfa06141","marker":"math-E0081-0121","occurrence":121},{"destination":{"page":12,"to":[234.92,300.33],"zoom":0.0},"equation_id":"1abbad36-e737-5006-a0df-7ffac347e020","equation_key":"E0082","expression_sha256":"8ad5c063d3bd598ee7b61ff8c2aa4454930a09afc958c1fb160a93fb5a42538d","marker":"math-E0082-0122","occurrence":122},{"destination":{"page":12,"to":[295.38,258.49],"zoom":0.0},"equation_id":"c2c31a44-ef8a-5d3e-981b-261dcb915a57","equation_key":"E0083","expression_sha256":"99dc4577151b5d9b38fd6f0765b1a33547ca36062bffb5f9a026dfa7a157c375","marker":"math-E0083-0123","occurrence":123},{"destination":{"page":12,"to":[225.65,246.53],"zoom":0.0},"equation_id":"46195f60-0ae1-5a12-b501-4229c7d295e2","equation_key":"E0081","expression_sha256":"8d50b5beb7fe1e79d493a28bd7b5833f3403ebe867c4ac17d3967b67cfa06141","marker":"math-E0081-0124","occurrence":124},{"destination":{"page":12,"to":[465.9,204.69],"zoom":0.0},"equation_id":"65c0effe-f1b3-5af7-8e25-1e78e5526259","equation_key":"E0084","expression_sha256":"2b05366bdd5b9ebcc70e8d1a63bcb7880419ec818c99b65bca0264352432bff1","marker":"math-E0084-0125","occurrence":125},{"destination":{"page":12,"to":[214.4,180.78],"zoom":0.0},"equation_id":"1abbad36-e737-5006-a0df-7ffac347e020","equation_key":"E0082","expression_sha256":"8ad5c063d3bd598ee7b61ff8c2aa4454930a09afc958c1fb160a93fb5a42538d","marker":"math-E0082-0126","occurrence":126},{"destination":{"page":12,"to":[518.71,180.78],"zoom":0.0},"equation_id":"2e51cfd5-5922-546d-80b3-61216d1b702f","equation_key":"E0039","expression_sha256":"c714218dd4336db3941796a90100bb08a426f57d23ec67f46031c0d6f57707c6","marker":"math-E0039-0127","occurrence":127},{"destination":{"page":12,"to":[315.82,105.81],"zoom":0.0},"equation_id":"e4097e2f-b599-5cef-a163-d49b442f1dd1","equation_key":"E0022","expression_sha256":"9b68cd6c79e7e766a081393dc326ead53268944f04a9cf1d89c8430ed9f8e998","marker":"math-E0022-0128","occurrence":128},{"destination":{"page":13,"to":[426.98,710.04],"zoom":0.0},"equation_id":"80c29140-58aa-519a-886c-6f2cfca80b2e","equation_key":"E0085","expression_sha256":"f052628c3ee98d981f451b3e93884c535eb304f31ee1fc08d0ab117e033c26e4","marker":"math-E0085-0129","occurrence":129},{"destination":{"page":14,"to":[411.87,545.41],"zoom":0.0},"equation_id":"20f782bc-dd7a-5e6f-a7df-2971539ec128","equation_key":"E0046","expression_sha256":"608b760df9a5fa856b0d8cc2991183900588c0ae63ebef204846f34cfa637c3f","marker":"math-E0046-0130","occurrence":130},{"destination":{"page":14,"to":[72.02,111.52],"zoom":0.0},"equation_id":"0b3fae60-23f3-53db-bfc6-03041bbee92a","equation_key":"E0012","expression_sha256":"bb4b39a0fa3e20d13fd3b2d3e37ff32d88391732a62a8f97f980b39c4a0809a3","marker":"math-E0012-0131","occurrence":131},{"destination":{"page":14,"to":[72.02,87.96],"zoom":0.0},"equation_id":"e2cc2c10-6007-52b9-bc5a-dda57acc4f4b","equation_key":"E0014","expression_sha256":"63963f1cc71314e6f476de8dedfa6145e4cf4ecb9c6a6500732f55e1ad66ff69","marker":"math-E0014-0132","occurrence":132},{"destination":{"page":15,"to":[72.02,689.98],"zoom":0.0},"equation_id":"cb75a961-b953-5db0-834f-92b618b5de5c","equation_key":"E0086","expression_sha256":"2d3303e39d01f821d55527ac513a0a2b97221067b62023841576633256dbe518","marker":"math-E0086-0133","occurrence":133},{"destination":{"page":15,"to":[72.02,666.42],"zoom":0.0},"equation_id":"19ada606-44bb-5003-8fe7-c8789121d9b6","equation_key":"E0087","expression_sha256":"a133f05eeb639d66552c00d6b0af149a8da08af6e24ee3462690965109ab7478","marker":"math-E0087-0134","occurrence":134},{"destination":{"page":15,"to":[72.02,642.86],"zoom":0.0},"equation_id":"7e86208b-5d13-5203-be7a-647528b73829","equation_key":"E0018","expression_sha256":"f8b4bdd2d3f99db67cb756bd49e8534a81f5cb2d74c5abac25a110d0b9639ad8","marker":"math-E0018-0135","occurrence":135},{"destination":{"page":15,"to":[72.02,621.43],"zoom":0.0},"equation_id":"e4097e2f-b599-5cef-a163-d49b442f1dd1","equation_key":"E0022","expression_sha256":"9b68cd6c79e7e766a081393dc326ead53268944f04a9cf1d89c8430ed9f8e998","marker":"math-E0022-0136","occurrence":136},{"destination":{"page":15,"to":[72.02,600.01],"zoom":0.0},"equation_id":"11faa48c-e044-5014-b497-d9d156532549","equation_key":"E0045","expression_sha256":"933aa9b9ebc2dee4a15782e27d5877a8c300e2a0afbdd404096b919b17d72ffa","marker":"math-E0045-0137","occurrence":137},{"destination":{"page":15,"to":[309.72,600.01],"zoom":0.0},"equation_id":"d004858d-2646-53d9-87d5-b8b364ac5e3c","equation_key":"E0088","expression_sha256":"26e915e946df106a10695925fc9719db02bf4f48f9d3f8b48dedc907fc7f20f9","marker":"math-E0088-0138","occurrence":138},{"destination":{"page":15,"to":[72.02,578.58],"zoom":0.0},"equation_id":"c6143bc4-cec3-5c22-8234-89a724c71c4b","equation_key":"E0058","expression_sha256":"acc4caec41fdbeb542b5b4d5559581e0cebd9c4120a5c7630be45a7a5121f537","marker":"math-E0058-0139","occurrence":139},{"destination":{"page":15,"to":[306.11,578.58],"zoom":0.0},"equation_id":"4349ccce-a9a8-5c4e-b686-b47b06840cb9","equation_key":"E0089","expression_sha256":"017a25a9758cea18c4ed058a606c66a9f2e83dddfb4d63dd7d529cbb8b968770","marker":"math-E0089-0140","occurrence":140},{"destination":{"page":15,"to":[72.02,557.16],"zoom":0.0},"equation_id":"09bfbcca-e0e6-5146-a794-fe3905250cbc","equation_key":"E0051","expression_sha256":"84ba869df135cd4a2eb2aed1922a0a7cb2b3a7ca9b05117e555f9c41c627cbd0","marker":"math-E0051-0141","occurrence":141},{"destination":{"page":15,"to":[230.66,557.16],"zoom":0.0},"equation_id":"5ef18873-c6d6-591a-80dd-31f268ef1802","equation_key":"E0052","expression_sha256":"763313bce11905112353dc5dc83ff2d516d0ab647f111e135d0ed5da92bf3fea","marker":"math-E0052-0142","occurrence":142},{"destination":{"page":15,"to":[72.02,524.78],"zoom":0.0},"equation_id":"d45526df-742d-5219-a1ff-c9c08827e506","equation_key":"E0090","expression_sha256":"3c1ccbd07e5edc1cb4583a808f9374001dc4e40ffcb0ecf7d0fbde1c884d6f66","marker":"math-E0090-0143","occurrence":143},{"destination":{"page":15,"to":[339.73,524.78],"zoom":0.0},"equation_id":"49088633-91a3-5c14-a712-4fcc5bbf0565","equation_key":"E0091","expression_sha256":"18655be05856a14728c8423aa3b545317adad5378e401337e22f6ac312982be3","marker":"math-E0091-0144","occurrence":144},{"destination":{"page":15,"to":[72.02,503.35],"zoom":0.0},"equation_id":"b6d854f8-2fca-5c88-9b3e-24c7d5d66789","equation_key":"E0007","expression_sha256":"01983fbf35a04c1dc53db9f9c377834bfef90748513a176be64f48481158dd00","marker":"math-E0007-0145","occurrence":145},{"destination":{"page":15,"to":[72.02,479.79],"zoom":0.0},"equation_id":"2e51cfd5-5922-546d-80b3-61216d1b702f","equation_key":"E0039","expression_sha256":"c714218dd4336db3941796a90100bb08a426f57d23ec67f46031c0d6f57707c6","marker":"math-E0039-0146","occurrence":146},{"destination":{"page":15,"to":[300.64,479.79],"zoom":0.0},"equation_id":"be8747b2-a2be-5087-8128-4f16a7b42b46","equation_key":"E0080","expression_sha256":"d65d75b1e6562713a3936bb38fdfe6832fb5b96c946de58f7ce0992057665aa8","marker":"math-E0080-0147","occurrence":147},{"destination":{"page":15,"to":[72.02,458.37],"zoom":0.0},"equation_id":"fe7f3e10-fb93-5f97-bfff-4f65c1774eab","equation_key":"E0009","expression_sha256":"6a0aef0400efa3b54fcd0c830d4322fda484c173c6bbe24cd9bbe3e9d87110e8","marker":"math-E0009-0148","occurrence":148},{"destination":{"page":15,"to":[72.02,209.74],"zoom":0.0},"equation_id":"229ed1cc-e9de-5f5d-9779-1b99168e2452","equation_key":"E0044","expression_sha256":"7268f4f49f2ee4840986747b7f44f828779f02954b13d2743288ba435a011fdc","marker":"math-E0044-0149","occurrence":149},{"destination":{"page":16,"to":[115.59,421.49],"zoom":0.0},"equation_id":"afcd3e09-d7d8-5faf-abe8-b15e444acb16","equation_key":"E0092","expression_sha256":"45e3a67f75be268440e9252cc0d10166e0acc390095e84b70bfe3ce7248ca547","marker":"math-E0092-0150","occurrence":150},{"destination":{"page":17,"to":[256.94,431.64],"zoom":0.0},"equation_id":"d8ff247d-f993-5b29-b999-654d17e4c463","equation_key":"E0093","expression_sha256":"7e0cd65b615453386b17855fd487ff0205fb26b7572d23cc5e8cfbe4c46e3f41","marker":"math-E0093-0151","occurrence":151},{"destination":{"page":17,"to":[342.95,431.64],"zoom":0.0},"equation_id":"c9a5b5bd-e388-544a-8816-4dea71e42b56","equation_key":"E0094","expression_sha256":"4b1b70f437d7f4de1449e9016618c69a332f2134f4fbbefdbf3eab4791f6c3fa","marker":"math-E0094-0152","occurrence":152},{"destination":{"page":17,"to":[421.48,431.64],"zoom":0.0},"equation_id":"c05f774b-c06d-58df-8013-4a24c996e2e6","equation_key":"E0095","expression_sha256":"bae7a88e6c806a23a0fbfb20789a872c945afa56d0ea2af7b550d1e8f62e14ed","marker":"math-E0095-0153","occurrence":153},{"destination":{"page":17,"to":[307.47,407.73],"zoom":0.0},"equation_id":"f9d89467-b318-50dc-8c33-93a2be0296d2","equation_key":"E0096","expression_sha256":"9ee94371601115b25dc3a364b79c226d75d801699ebab26ba314be43adc2873f","marker":"math-E0096-0154","occurrence":154},{"destination":{"page":17,"to":[454.44,407.73],"zoom":0.0},"equation_id":"3ba08637-a3bb-5039-aaf9-39d8711f7c55","equation_key":"E0097","expression_sha256":"e059a09ffeda70e2b296f05b020846615e0003cd7aae2e690bc9616e9e9dc952","marker":"math-E0097-0155","occurrence":155},{"destination":{"page":17,"to":[91.17,395.78],"zoom":0.0},"equation_id":"dbb65d90-4e93-51b8-90fb-ca0ed0228240","equation_key":"E0098","expression_sha256":"538ccddbc71e2757b72485a6b9348b964363a1cdd801e8fc2ec3ef747ab481df","marker":"math-E0098-0156","occurrence":156},{"destination":{"page":17,"to":[121.61,395.78],"zoom":0.0},"equation_id":"75993c4e-db22-564e-ab49-ed6f391ce3d2","equation_key":"E0099","expression_sha256":"730a5bae57bf1f2938367a81dc4d2d04054db7a6d48e5f3b1fac5a9102d10d92","marker":"math-E0099-0157","occurrence":157},{"destination":{"page":17,"to":[167.14,383.82],"zoom":0.0},"equation_id":"0b3fae60-23f3-53db-bfc6-03041bbee92a","equation_key":"E0012","expression_sha256":"bb4b39a0fa3e20d13fd3b2d3e37ff32d88391732a62a8f97f980b39c4a0809a3","marker":"math-E0012-0158","occurrence":158},{"destination":{"page":17,"to":[194.64,383.82],"zoom":0.0},"equation_id":"12de8f87-cc93-524d-b096-5445c1804fbb","equation_key":"E0100","expression_sha256":"642f90063d369d1ceef93328c87b4f07c39d63ecedf55e3304218a958cd7e28f","marker":"math-E0100-0159","occurrence":159},{"destination":{"page":17,"to":[320.09,383.82],"zoom":0.0},"equation_id":"fad23cc2-31e3-5502-8e94-b504a25e0e46","equation_key":"E0101","expression_sha256":"cb371eb53beaa143946b115f3dab1d3c0bf3406ac10fe614530ead318e91cca8","marker":"math-E0101-0160","occurrence":160},{"destination":{"page":17,"to":[137.4,371.87],"zoom":0.0},"equation_id":"a5eed349-026d-5647-8d7d-5de177650ca9","equation_key":"E0102","expression_sha256":"d06e03a59e0bdbe55e72bbc562b3a5909cc5ce87f21e32a381dbfa83e33cb888","marker":"math-E0102-0161","occurrence":161},{"destination":{"page":17,"to":[146.76,359.91],"zoom":0.0},"equation_id":"848718cb-be87-521f-99a3-de37b5f475f7","equation_key":"E0040","expression_sha256":"51e96217a00a924d904a4659a40e43e34bfae33be855b371e860f7ad206b8aff","marker":"math-E0040-0162","occurrence":162},{"destination":{"page":17,"to":[98.24,324.05],"zoom":0.0},"equation_id":"ea2d75cd-1e31-516d-b581-bfe98449a248","equation_key":"E0033","expression_sha256":"dd87c312dd6ddac845c9c7c0ec1f908b42d6e79e0a91091c2c34b0e89555fb09","marker":"math-E0033-0163","occurrence":163},{"destination":{"page":17,"to":[135.62,312.09],"zoom":0.0},"equation_id":"fde58fa7-8d27-5efe-9320-56ddb58df634","equation_key":"E0060","expression_sha256":"3f39d5c348e5b79d06e842c114e6cc571583bbf44e4b0ebfda1a01ec05745d43","marker":"math-E0060-0164","occurrence":164},{"destination":{"page":17,"to":[193.46,312.09],"zoom":0.0},"equation_id":"281d71a3-ed8a-5536-9dea-5cab525a043a","equation_key":"E0061","expression_sha256":"de5a6f78116eca62d7fc5ce159d23ae6b889b365a1739ad2cf36f925a140d0cc","marker":"math-E0061-0165","occurrence":165},{"destination":{"page":17,"to":[174.85,264.27],"zoom":0.0},"equation_id":"fe7f3e10-fb93-5f97-bfff-4f65c1774eab","equation_key":"E0009","expression_sha256":"6a0aef0400efa3b54fcd0c830d4322fda484c173c6bbe24cd9bbe3e9d87110e8","marker":"math-E0009-0166","occurrence":166},{"destination":{"page":17,"to":[461.97,252.32],"zoom":0.0},"equation_id":"f45ad6c7-f045-515e-8ebf-a30d15a7890b","equation_key":"E0103","expression_sha256":"a63a4a5aff0ac0075551c3cd89b0a9d9b5ab82bd1e9f500cfe24af09ac86eaad","marker":"math-E0103-0167","occurrence":167},{"destination":{"page":17,"to":[401.2,168.63],"zoom":0.0},"equation_id":"ea2d75cd-1e31-516d-b581-bfe98449a248","equation_key":"E0033","expression_sha256":"dd87c312dd6ddac845c9c7c0ec1f908b42d6e79e0a91091c2c34b0e89555fb09","marker":"math-E0033-0168","occurrence":168},{"destination":{"page":17,"to":[400.12,132.77],"zoom":0.0},"equation_id":"ea2d75cd-1e31-516d-b581-bfe98449a248","equation_key":"E0033","expression_sha256":"dd87c312dd6ddac845c9c7c0ec1f908b42d6e79e0a91091c2c34b0e89555fb09","marker":"math-E0033-0169","occurrence":169},{"destination":{"page":17,"to":[257.01,96.9],"zoom":0.0},"equation_id":"6de053f9-2719-51e8-95cd-63d1d9ec3ad7","equation_key":"E0028","expression_sha256":"e3ca2036b01e6cada18192b56820778dfcf4340bb9eb946de239739cca4f03d4","marker":"math-E0028-0170","occurrence":170},{"destination":{"page":17,"to":[74.99,72.99],"zoom":0.0},"equation_id":"46195f60-0ae1-5a12-b501-4229c7d295e2","equation_key":"E0081","expression_sha256":"8d50b5beb7fe1e79d493a28bd7b5833f3403ebe867c4ac17d3967b67cfa06141","marker":"math-E0081-0171","occurrence":171},{"destination":{"page":18,"to":[362.2,238.43],"zoom":0.0},"equation_id":"3b4b1a9f-0c2e-566e-950a-b3109412879f","equation_key":"E0003","expression_sha256":"61b7c21c53b0b341efce65ac4440547ae59dd395e65eaa163a6a8d5661aeacb5","marker":"math-E0003-0172","occurrence":172},{"destination":{"page":18,"to":[447.56,166.7],"zoom":0.0},"equation_id":"ea2d75cd-1e31-516d-b581-bfe98449a248","equation_key":"E0033","expression_sha256":"dd87c312dd6ddac845c9c7c0ec1f908b42d6e79e0a91091c2c34b0e89555fb09","marker":"math-E0033-0173","occurrence":173},{"destination":{"page":19,"to":[497.2,578.53],"zoom":0.0},"equation_id":"bfa12a0f-3828-5a8c-9295-ee8bf7e348eb","equation_key":"E0006","expression_sha256":"1c045b4a50d02fa461a6c554042a7cf0d9f60847561520f63bbb660db6bad01b","marker":"math-E0006-0174","occurrence":174},{"destination":{"page":19,"to":[125.03,566.58],"zoom":0.0},"equation_id":"55122650-66c2-5691-b6c9-2fcdd4c3c68b","equation_key":"E0104","expression_sha256":"a9252825d2bf67d2b6ad44e6d5e3d5066cecd2602b34440af55bbe50163e423f","marker":"math-E0104-0175","occurrence":175},{"destination":{"page":19,"to":[260.28,566.58],"zoom":0.0},"equation_id":"20f782bc-dd7a-5e6f-a7df-2971539ec128","equation_key":"E0046","expression_sha256":"608b760df9a5fa856b0d8cc2991183900588c0ae63ebef204846f34cfa637c3f","marker":"math-E0046-0176","occurrence":176}],"pdf_sha256":"78dbead83916323d7a031bd2a3f77fb1658bfecc41c61cbf0ff3fdf017634ba7","scope":"Destination points only; not glyph recognition or truth verification.","status":"all_occurrences_located"}

```

## `atlas/archive/070_pea/160_the_authority_firewall_a_machine_checked_separation_of_evidence_from_authority_in_finite_systems/docs/references.md`

- original: `atlas/archive/070_pea/160_the_authority_firewall_a_machine_checked_separation_of_evidence_from_authority_in_finite_systems/docs/references.md`
- sha256: `c2321ab8662c8a2cff40c446f7c8e5b9dfb019223dd4f19c8f3fddb9958638c0`
- words: 215

```markdown
# Bibliography & Reference Register: The Authority Firewall

1. Necula, G. C. (1997). *Proof-Carrying Code*. In Proceedings of the 24th ACM SIGPLAN-SIGACT Symposium on Principles of Programming Languages (POPL '97), pages 106–119.
2. Leroy, X. (2009). *Formal verification of a realistic compiler* (CompCert). Communications of the ACM, 52(7):107–115.
3. Kumar, R., Myreen, M. O., Norrish, M., and Owens, S. (2014). *CakeML: A Verified Implementation of ML*. In Proceedings of the 41st ACM SIGPLAN-SIGACT Symposium on Principles of Programming Languages (POPL '14), pages 179–191.
4. Lamport, L., Shostak, R., and Pease, M. (1982). *The Byzantine Generals Problem*. ACM Transactions on Programming Languages and Systems (TOPLAS), 4(3):382–401.
5. Castro, M. and Liskov, B. (1999). *Practical Byzantine Fault Tolerance*. In Proceedings of the Third Symposium on Operating Systems Design and Implementation (OSDI '99), pages 173–186.
6. Irving, G., Christiano, P., and Amodei, D. (2018). *AI Safety via Debate*. arXiv:1805.00899.
7. Christiano, P., Shlegeris, B., and Amodei, D. (2018). *Supervising Strong Learners by Amplifying Weak Experts* (iterated amplification). arXiv:1810.08575.
8. Yudkowsky, E. and Herreshoff, M. (2013). *Tiling Agents for Self-Modifying AI, and the Löbian Obstacle*. MIRI Technical Report.
9. Fallenstein, B. and Soares, N. (2015). *Vingean Reflection: Reliable Reasoning for Self-Improving Agents*. MIRI Technical Report.
10. Carroll, J. H. (2026). *Primitive Axiomatics of Finite Obstruction Calculus*. Concept DOI: 10.5281/zenodo.20651224.

```

## `atlas/archive/070_pea/160_the_authority_firewall_a_machine_checked_separation_of_evidence_from_authority_in_finite_systems/docs/rendered_text.txt`

- original: `atlas/archive/070_pea/160_the_authority_firewall_a_machine_checked_separation_of_evidence_from_authority_in_finite_systems/docs/rendered_text.txt`
- sha256: `ac9f17696a000aeb0756e72db7b2724aa34a6f0c4ef898774be3a52abf7d277a`
- words: 9578

```text
    The Authority Firewall: A Machine-Checked Separation of
           Evidence from Authority in Finite Systems
                                                   Jeremy H. Carroll
                                                      2026-10-23
                                                     Version 2.1.1

Abstract
In one line: a finite verifier’s certificate type splits as a coproduct 𝕋 = 𝕋auth ⊕ (𝕋res + 𝔽res ) — authority terminals
in one summand, all residual/defect outcomes in the other — and we prove, axiom-free in Lean 4, that no residual
outcome inhabits the authority summand (im(inl) ∩ im(inr) = ∅); hence, within this terminal-type discipline, residual
evidence cannot directly be read as an authority terminal.
We demonstrate that in a finite verification system built on a two-lane architecture — one lane for obstruction evidence
(Obstruction Evidence Lane), one for authority (Descent Authority Lane) — the evidence lane and the authority lane
are structurally disjoint: a residual outcome classified by the evidence lane lands in the residual summand through the
residual terminalizer and cannot be evaluated as an authority terminal. The pointwise form of this Separation Theorem
is proven axiom-free in Lean 4 (bundled directly in lean4/ResidualNonCreation.lean — pure Lean 4 kernel without
custom axioms; #print\axioms reports none). The proof does not depend on finiteness or cochain operations; it
operates as a general coproduct lemma over declared payload types applied to a finite verification architecture. The
categorical form (Nat(ΩΛΩ , Auth) = ∅) is a named open conditional on a prose reduction. We illustrate the firewall
on an internal Kaggle solver audit whose authority gate reported no promotion; the audit artifacts required for public
empirical status are listed in Reproducibility. The paper discloses every open item: what is machine-checked, what
rests on prose, and what remains an external trust assumption.
Claim type: {[}VERIFIED{]} at the pointwise/type-design level; {[}VERIFIED,\CONDITIONAL\+\hypotheses{]}
at the categorical level, with hypotheses H3 (no descent functor, no verifier on residual closure) and the dependent-
family-to-natural-transformation bridge. See §5 for the complete honest-scope ledger.
Why a Researcher Should Care
{[}INTERPRETIVE{]} Many finite verification and AI-evaluation systems quietly conflate “this candidate survived my
checks” with “this candidate is certified.” This paper gives a minimal, machine-checked type discipline for refusing
that promotion: evidence can be recorded, transported, and scored, but residual terminalization cannot inhabit the
authority summand unless a separate authority witness exists. The result is useful because it isolates exactly what Lean
verifies, exactly what remains conditional, and exactly where the irreducible trust root still lives.

Context
Lead sentence. {[}VERIFIED{]} In type-theoretic terms, the result is a coproduct-separation theorem applied to a
finite verification architecture: residual/obstruction outputs and authority certificates occupy disjoint summands of the
terminal type, so residual terminalization cannot produce an authority certificate.

1. The Self-Authorization Failure Mode
1.1 The trust-bootstrap problem
Any system that verifies its own output faces a structural dilemma: the act of verification is itself an output that must
be verified. If the system can certify its own results — if evidence of having attempted a check can promote itself to
authority that the check passed — then the verification pipeline is circular. The system becomes its own witness, its
own judge, and its own appeals court.
This is not a hypothetical concern. In AI systems that generate candidate solutions and then evaluate them, the eval-
uation pipeline is often implemented by the same codebase that generated the candidates. A solver that enumerates



                                                           1
candidate rules, filters them against examples, and reports the survivors as “certified” is performing exactly this self-
certification: the evidence that candidates survived a filter is treated as authority that the answer is correct. The filter
may be sound on its inputs — every candidate that passes genuinely matches the examples — but soundness-on-inputs
is not correctness-on-the-query. The leap from “survived my filter” to “certified correct” is the self-authorization failure
mode.

1.2 Policy vs. structure
The standard defense is access control: policies that restrict which components may write to which registers, audit
logs that flag suspicious promotions, human reviewers who catch circular reasoning. These defenses are necessary
but insufficient. A policy says “you must not promote evidence to authority”; a type system says “you cannot.” The
difference matters when the system is autonomous, when the human reviewer is unavailable, or when the promotion
happens through a chain of individually-plausible steps that no single policy check catches.
We propose a structural alternative: design the system so that the types of evidence-lane outputs and authority-lane
inputs are disjoint by construction. Not “disjoint because a policy forbids mixing them” — disjoint because the
coproduct structure prevents an existing residual terminal from being identified with an authority terminal value. Within
this terminal-type discipline, residual terminalization maps to the residual summand inr(𝑟), which cannot be evaluated
as an authority terminal inl(𝑎). While this constructor disjointness prevents identifying a residual terminal value with
an authority certificate, it does not by itself prevent callers from constructing separate, newly minted authority records;
that boundary requires an explicit operational gate.

1.3 The Separation Theorem (preview)
This paper establishes that such a structural separation exists and is machine-checkable. In the Layered Authority
Framework (General Theory of Layered Authority) tower, a six-layer architecture for finite verification systems:
 • The evidence lane (Obstruction Evidence Lane: layers 1–3) detects defects, classifies them into a repair quotient
   𝑄1 , and records survivors.
 • The authority lane (Descent Authority Lane: layers 4–5) certifies results via finite descent, compares them, and
   closes the verification.
 • The terminal layer (Layer 6: ΩΛΩ , Residual Closure) classifies residual closures into 𝕋res + 𝔽res .
 • The firewall between them enforces: [𝑞] ∈ 𝑄1 ⇏ Auth. Evidence is never authority.
The pointwise form of this separation — that no residual outcome can inhabit the authority terminal type — is proven in
a small axiom-free Lean 4 kernel (bundled in lean4/ResidualNonCreation.lean; §3.3, Reproducibility). The categorical
form (no natural transformation from the residual-closure functor to the authority functor) is a named conditional on a
prose reduction that we disclose and defer to a companion paper.
We illustrate the firewall in §4 on an internal audit of a Kaggle competition solver that attempted exactly the self-
certification pattern described above (pending public reproducibility artifacts). Under the reported audit conditions,
the recorded authority gate reported no authority promotion. The solver’s baseline score was treated as diagnostic
output, not certified authority.

1.4 What this paper is not
This paper does not claim that the Layered Authority Framework tower is the only way to achieve structural separation,
nor that structural separation alone suffices for AI safety. It claims one thing: that in this architecture, residual termi-
nalization produces an outcome in the residual summand that cannot be identified with an authority terminal at the
pointwise level, machine-checked; it is illustrated on an internal audit case (pending public reproducibility artifacts),
not empirically validated. The honest-scope section (§5) lists every open item, including the irreducible trust root (C4:
the replay-checker itself must be externally audited) and the categorical extension that remains prose.




                                                             2
2. Two-Lane Architecture: Evidence vs. Authority
2.1 Five primitives
The Layered Authority Framework tower is built from five primitive operations, each corresponding to a stage in the
detection and resolution of defects in a finite system. We state them as definitions here; the compression theorem is an
imported spine dependency typed {[}VERIFIED,\CONDITIONAL\+\hypotheses{]} on the versioned canonical spine.
Definition 2.1 (Five Primitives). Let (𝑋, 𝜕) be a finite system with boundary operator 𝜕 . The five primitives are:
1. Difference 𝐶 1 : the space of 1-cochains measuring local defects. A defect is a discrepancy between a direct com-
   putation and a pasted (composed) computation: 𝛿𝑏 ∶= direct𝑏 − pasted𝑏 where defined. Definition, not a theorem.
2. Repair 𝑑0 : the 0-coboundary operator. A defect in im(𝑑0 ) is exact — it can be repaired by adjusting a 0-cochain
   (a local gauge choice). Definition, not a theorem.
3. Quotient 𝑄1 ∶= 𝐶 1 /im(𝑑0 ): the repair quotient. A class [𝑞] ∈ 𝑄1 is a defect modulo repairs — an obstruction
   modulo local gauge choice that may or may not be closed under 𝑑1 . (Only nonzero classes in first cohomology
   𝐻 1 = ker 𝑑1 /im 𝑑0 certify non-repairability). Definition, not a theorem.
4. Closure 𝑑1 : the 1-coboundary operator. A 1-cochain 𝑐 with 𝑑1 𝑐 = 0 is closed — it satisfies the global consis-
   tency condition. The quotient of closed cochains by exact ones gives the first cohomology 𝐻 1 = ker 𝑑1 /im 𝑑0 .
   Definition, not a theorem.
5. Authority Π♯ : the terminalizer. A terminalizer certificate is evidence that a finite descent process has converged
   — that the system has been verified against all relevant checks and the result is stable. Authority requires external
   evidence (a verified replay, a descent witness), not the defect data itself. Definition at the structural level; realization
   remains conditional on C4 (§5).
Theorem 0.1 (Compression). {[}VERIFIED, \CONDITIONAL\+\hypotheses{]} Every operation in the Layered
Authority Framework tower factors through these five primitives, assuming the versioned canonical spine proof of
§0.1. The factorization is unique up to the equivalence induced by 𝑄1 . This paper imports that theorem; it does not
re-prove it.

2.2 The evidence lane (Obstruction Evidence Lane)
The first three primitives — Difference, Repair, Quotient — form the evidence lane, governed by the General Theory
of Finite Obstruction Calculus (Obstruction Evidence Lane). This lane detects and classifies defects but grants no
authority:
 • Layer 1 (Ω𝜕 , Obstruction Evidence Lane): Detect defects. Compute 𝐶 1 , identify exact repairs (im 𝑑0 ), form the
   quotient 𝑄1 . Classify each defect into one of three cohomological terminals — exact repair, stabilized survivor, or
   open obstruction — with refusal / NoRule as a fourth routing terminal (a defect may be routed out rather than
   classified; the cohomological part is three-way, the routing outcome is not a fourth cohomology class).
 • Layer 2 (Ω𝜒 , Transition Invariant Reindexing): Transport defect classifications across certified transitions. If a
   system is modified (a code change, a parameter update), reindex the obstruction invariants.
 • Layer 3 (Ω𝑂 , Diagnostic Composition Layer): Compare and compose obstruction diagnostics. Build a complete
   picture from partial observations.
The output of the evidence lane is a classified residual: a defect class [𝑞] ∈ 𝑄1 together with its terminal classification.
This output is evidence — it says what was found. It is not authority — it does not say the system is correct.

2.3 The authority lane (Descent Authority Lane)
The last two primitives — Closure and Authority — form the authority lane, governed by the General Theory of Finite
Descent Authority (Descent Authority Lane). This lane certifies results:
 • Layer 4 (Ω𝐴 , Descent Authority Lane): Certify via finite descent. A descent witness is a terminating chain of
   checks, each reducing the verification problem to a smaller one, bottoming out at a base case. The descent must be
   external to the evidence lane — it cannot reuse the defect data as its own witness.
 • Layer 5 (Ω𝜅 , Finite-Shadow Approximation): Continuum finite-shadow. Verify that the finite approximation
   faithfully represents the system.


                                                              3
The terminal layer (ΩΛΩ , Residual Closure Layer) classifies residual closures — what remains after all detection and
repair. Its output lands in 𝕋res + 𝔽res (residual classes or typed failures), structurally disjoint from the authority terminal
𝕋auth .

2.4 The firewall
The two-lane architecture:
  EVIDENCE / RESIDUAL CLOSURE                                     AUTHORITY / DESCENT
  ┌─────────────────────────────────────────┐                     ┌─────────────────────────────────────────┐
  │ Layer 1: Ω_∂ (Obstruction Evidence)               │           │ Layer 4: Ω_A (Descent Authority Lane)          │
  │     Detect defects, compute C¹, Q¹                │           │       Finite descent, external witness         │
  ├─────────────────────────────────────────┤                     ├─────────────────────────────────────────┤
  │ Layer 2: Ω_χ (Transition Reindexing)              │           │ Layer 5: Ω_κ (Finite-Shadow Approx.)           │
  │     Transport across transitions                  │           │       Continuum shadow                         │
  ├─────────────────────────────────────────┤                     └────────────────────┬────────────────────┘
  │ Layer 3: Ω_O (Diagnostic Composition)             │                                      │
  │     Compare / compose diagnostics                 │                                      │
  ├─────────────────────────────────────────┤                                                │
  │ Layer 6: Ω_ΛΩ (Residual Closure Layer)            │                                      │
  │     Residual closure classification               │                                      │
  └────────────────────┬────────────────────┘                                                │
                            │                                                              │
                            ▼                                                              ▼
                     𝕋_res + 𝔽_res                                                       𝕋_auth
                     (inr summand)                                                      (inl summand)
                             │                                                               │
                             └───────────────── FIREWALL ────────────────────────┘
                                            [q] ∈ Q¹ ⇏ Auth
                                        Sum.inr ≠ Sum.inl

The boundary between evidence and authority is enforced by the firewall invariant:
Definition 2.2 (Authority, canonical §II.2). For a layer 𝑆 and object 𝑥:

                                                                           ♯
                                 Authority𝑆 (𝑥) ∶= Σ(𝑡 ∶ 𝕋auth )(Π𝑆 (𝑥) = inl(𝑡) ∧ IsAuth𝑆 (𝑡))

where IsAuth𝑆 is a seven-guard predicate requiring: (1) a verified replay hash, (2) matching replay, (3) terminal-
izer present, (4) exhaustive search (𝜅 = 0), (5) zero defect (𝛿 = 0), (6) descent witness, and (7) replay freshness.
This is a well-formed Σ-record definition, not a theorem. Ownership (Descent Authority Lane/Layered Authority
Framework split): the Authority type, IsAuth, and the descent-packet data are Descent Authority Lane-owned and
imported here (canonical §II.2); this paper does not mint them. What this paper contributes is the Layered Author-
ity Framework-side non-promotion rule — that the residual lane cannot reach the authority summand — plus its
terminalization discipline. Finite Obstruction Calculus/Obstruction Evidence Lane diagnoses and routes; it mints no
authority.
      Guard-scope firewall — IsAuth𝑆 (seven guards) and the mechanized IsGuardedAuth. The Lean kernel at lean4/Residual
      NonCreation.lean formalizes both the raw coproduct separation (over freely inhabited AuthEvidence) and the full seven-guard
      operational predicate IsAuth𝑆 (over GuardedAuthEvidence requiring proof of AllGuardsPass). Theorem is_auth_s_factors_th
      rough_is_auth mechanizes PL-024-7, proving that operational authority IsAuth𝑆 factors through structural summand authority.
      Furthermore, the typed component bridge shows that any non-repairable obstruction in the discrete diagnostic cochain complex
      ([𝑐] ≠ 0 in 𝑄1 = 𝐶 1 / im 𝑑0 ) is mapped to a residual terminal that cannot inhabit the authority summand and strictly falsifies
      the truthful deltaZero guard.

The firewall invariant states:
      No transport, realization, descent-repair, or feedback inhabits the authority summand. (Canonical L932)

In particular, for any cohomology class [𝑞] ∈ 𝑄1 : [𝑞] ∈ 𝑄1 ⇏ Auth. Evidence is never authority. This is the
Separation Theorem, proven pointwise in §3.


                                                                      4
2.5 Which authority — scoping Auth (Layered Authority Framework)
{[}SCOPE\FENCE{]} “Authority” is not one thing, and this paper does not earn all of it. Every unqualified use of Auth,
“authority”, or “certified” in this paper is to be read at exactly one of the following scopes:

Scope                                     Meaning                                      Status in this paper
ContractAuthority                         The declared contract/packet schema was      In scope. This is what 𝕋auth and the Def
                                          satisfied: the terminal carries the fields   2.2 Σ-record encode.
                                          the contract names.
VerifierScopedAuthority                   The declared verifier, on its declared       In scope, and the strongest scope this
                                          inputs and within its declared evidence      paper reaches.
                                          ceiling, reports the seven guards met.
                                          Sound only relative to that verifier — the
                                          C4 trust root (§5.3).
SemanticAuthority                         The certified proposition is true of the     NOT AVAILABLE. Requires a declared
                                          world — “the answer is correct.”             semantic adapter. No semantic adapter
                                                                                       is declared in this paper, so no result
                                                                                       here licenses it.



This distinction is load-bearing for §1.1 and §4: the self-authorization failure mode is precisely a silent slide from
VerifierScopedAuthority (“survived my filter”) to SemanticAuthority (“certified correct”). The firewall of §3 blocks
a different, narrower promotion — residual → authority summand — and blocks it structurally. It does not convert
VerifierScopedAuthority into SemanticAuthority, and no amount of exact repair, replay, or diagnostic success does
either (Layered Authority Framework non-promotion). A passing verifier means the checks passed; it does not mean
the claim is true. §4’s Kaggle case illustrates the two distinct stages: before adversarial review, unverified flags passed
the inadequate operational checks on asserted inputs; subsequent out-of-band review caught the missing truth tables
and non-independent evaluator, after which the authority route refused promotion.

3. The Separation Theorem (Pointwise)
3.1 Theorem statement
Theorem 3.1 (Separation / Firewall, pointwise form). {[}VERIFIED{]}
Let the terminal type split as 𝕋 = 𝕋auth ⊕ (𝕋res + 𝔽res ), where 𝕋auth is the authority terminal type carrying termi-
nalizer evidence, and 𝕋res + 𝔽res collects every residual outcome (classified residual cohomology classes and typed
closure/absorption failures). Define:
 • IsAuth(𝑡) ∶≡ ∃ 𝑒 ∶ 𝕋auth , 𝑡 = inl 𝑒
 • residualTerminal(𝑟) ∶= inr 𝑟
Then for every residual outcome 𝑟:


                                             ¬ IsAuth(residualTerminal(𝑟))

That is: no residual terminal is an authority terminal. The injection images within the ambient terminal type 𝕋 have
empty intersection: im(inl) ∩ im(inr) = ∅.
This (the Pointwise Coproduct Separation Theorem) is a theorem about systems that adopt this terminal-type dis-
cipline. It does not claim that every verification architecture must use this coproduct; it demonstrates that, once the
authority and residual terminals are separated by this coproduct, residual-to-authority promotion is type-refused in
this model. The conditional categorical form — no natural transformation ΩΛΩ ⇒ Auth under the functor category
restriction and component factorization of §3.7 — is the Categorical Firewall Theorem; this restriction is scoped as
an interface routing policy on terminal types (noting that constructor disjointness alone without category restrictions
does not exclude natural transformations between constant singleton functors).


                                                              5
3.2 Proof
The proof is a single application of coproduct-constructor disjointness — the standard HoTT / type-theoretic fact
that the two injections of a binary coproduct have disjoint images. In Lean 4, this is Sum.noConfusion: given
Sum.inr\r\=\Sum.inl\e, derive False.
Suppose for contradiction that IsAuth(residualTerminal(𝑟)) holds. Then there exists 𝑒 ∶ 𝕋auth such that
residualTerminal(𝑟) = inl 𝑒. But residualTerminal(𝑟) is definitionally equal to inr 𝑟, so we have inr 𝑟 = inl 𝑒 —
a constructor clash. This is False by Sum.noConfusion. □
Consequence (Theorem 3.2). {[}VERIFIED, \CONDITIONAL\+\hypotheses{]} If the residual layer is in-
habited (any residual outcome 𝑟0 exists — and residuals do exist), then the authority-extracting dependent family
∏𝑟 IsAuth(residualTerminal(𝑟)) is uninhabited:

                    ∃ 𝑟0 ∶ ResidualOutcome ⟹ (∀ 𝑟, IsAuth(residualTerminal(𝑟))) → False

This is the immediate consequence of Theorem 3.1: instantiate the quantified statement at 𝑟0 .

3.3 Lean 4 kernel — verbatim listing
The following is the self-contained Lean 4 kernel, bundled directly in this deposit under lean4/ResidualNonCreation.
lean (and historically developed in GTTA14_ResidualNonCreation.lean). It compiles under standard Lean 4 with zero
external dependencies and zero errors, and in-file #print\axioms reports no axioms for every theorem — the proofs
are fully constructive, using only definitional equality and constructor disjointness. (Verified build and axiom report:
see Reproducibility.)
/-!
## Residual Non-Creation and Terminal Disjointness

Formal verification of the Pointwise Coproduct Separation Theorem:
In a binary coproduct terminal type `Terminal := AuthEvidence ⊕ ResidualOutcome`,
residual terminals mapped via `Sum.inr` cannot inhabit the authority summand `Sum.inl`.

Namespace: `OmegaCore.ResidualClosureLayer`
Axioms: None (fully constructive, `#print axioms` reports no axioms).
-/

namespace OmegaCore.ResidualClosureLayer

/-- Authority terminal type `𝕋_auth`. An authority terminal carries terminalizer evidence. -/
structure AuthEvidence where
  packetId : String
  terminalizerId : String
  replayable : Bool
  deriving DecidableEq, Repr

/-- The residual terminalizer codomain `𝕋_res + 𝔽_res`: either a classified residual
    cohomology class (`residualClass`) or a typed closure/absorption failure (`residualFailure`).
    It contains no authority evidence by construction. -/
inductive ResidualOutcome where
  | residualClass : String → ResidualOutcome
  | residualFailure : String → ResidualOutcome
  deriving DecidableEq, Repr

/-- The global terminal type: authority terminals `⊕` residual outcomes.
    `inl` is the `𝕋_auth` summand, `inr` is the disjoint `𝕋_res + 𝔽_res` summand. -/
abbrev Terminal : Type := AuthEvidence ⊕ ResidualOutcome

/-- Authority predicate on a terminal: it lies in the `𝕋_auth` summand. -/



                                                           6
def IsAuth (t : Terminal) : Prop := ∃ e : AuthEvidence, t = Sum.inl e

/-- The residual terminalizer: every residual object terminalizes into the
    disjoint `inr` summand `𝕋_res + 𝔽_res`. -/
abbrev residualTerminal (r : ResidualOutcome) : Terminal := Sum.inr r

/-- Pointwise Coproduct Separation Theorem (Theorem 3.1):
    Residual terminalization produces a value in the residual summand and
    cannot identify that value with an authority terminal. -/
theorem residual_not_auth (r : ResidualOutcome) : ¬ IsAuth (residualTerminal r) := by
  intro h
  cases h with
  | intro e he =>
    have he' : (Sum.inr r : Terminal) = Sum.inl e := he
    contradiction

/-- Authority extractor dependent family over all residual outcomes. -/
abbrev AuthExtractor : Prop := ∀ (r : ResidualOutcome), IsAuth (residualTerminal r)

/-- Dependent-Family Emptiness (Theorem 3.2):
    Once the residual layer is inhabited (any residual object `r0` exists),
    the authority-extracting dependent family `AuthExtractor` is uninhabited. -/
theorem nat_residual_auth_empty (r0 : ResidualOutcome) : AuthExtractor → False := by
  intro α
  exact residual_not_auth r0 (α r0)

/-- Positive restatement: the only lawful inhabitant of `𝕋_auth` carries
    terminalizer evidence, never the residual terminalizer's output. -/
theorem authority_only_via_evidence (t : Terminal) (h : IsAuth t) :
    ∃ e : AuthEvidence, t = Sum.inl e := h

/-- Concrete finite witness proving inhabitation of `ResidualOutcome`. -/
def residualWitness : ResidualOutcome :=
  ResidualOutcome.residualClass "q42"

/-- Unconditional emptiness of the authority extractor family via concrete witness. -/
theorem authExtractor_empty : AuthExtractor → False :=
  nat_residual_auth_empty residualWitness

#print axioms residual_not_auth
#print axioms nat_residual_auth_empty
#print axioms authority_only_via_evidence
#print axioms authExtractor_empty

end OmegaCore.ResidualClosureLayer


3.4 Walkthrough
For readers unfamiliar with Lean 4, we annotate the key definitions:

Lean construct                         Mathematical object                   Role in the proof
structure\AuthEvidence                                                       Authority terminal type. Carries packetId,
                                       𝕋auth                                 terminalizerId, replayable —
                                                                             terminalizer evidence fields.
inductive\ResidualOutcome                                                    Residual terminalizer codomain. Two
                                       𝕋res + 𝔽res                           constructors: classified residual
                                                                             (residualClass) and typed failure
                                                                             (residualFailure). Contains no authority
                                                                             evidence.


                                                         7
Lean construct                         Mathematical object                              Role in the proof
abbrev\Terminal                                                                         The global terminal type:
                                       𝕋                                                AuthEvidence\⊕\ResidualOutcome.
                                                                                        The ⊕ is Lean’s Sum type — a binary
                                                                                        coproduct with injections Sum.inl and
                                                                                        Sum.inr.
def\IsAuth                                                                              The authority predicate: 𝑡 lies in the inl
                                       IsAuth(𝑡)                                        (authority) summand.
abbrev\residualTerminal                                                                 Maps every residual into the inr
                                       residualTerminal(𝑟)                              summand. Declared abbrev (not def) so
                                                                                        Lean can see through it during
                                                                                        type-checking.
theorem\residual_not_auth              Theorem 3.1                                      The co-inhabitation witness. Proof:
                                                                                        assume IsAuth\(residualTerminal\r),
                                                                                        obtain e and equality inr\r\=\inl\e,
                                                                                        derive False by contradiction
                                                                                        (constructor disjointness).
theorem\nat_residual_auth_empty        Theorem 3.2                                      Firewall consequence. Given any
                                                                                        inhabitant r0, instantiate
                                                                                        residual_not_auth\r0 at the quantified
                                                                                        statement’s witness.
theorem\authority_only_via_evidence    Positive form                                    The only inhabitants of IsAuth carry
                                                                                        terminalizer evidence — tautological but
                                                                                        clarifying.


What #print\axioms reports: Nothing. All theorems depend on zero axioms — not propext, not Classical.choice,
not Quot.sound. The proof is fully constructive.

3.5 Worked reproducible finite example
{[}VERIFIED{]} The smallest concrete replay uses one authority packet and one residual class. In the global terminal
type, the authority packet lands in Sum.inl; the residual class lands in Sum.inr. The theorem says the second row
cannot be read as the first row.

Row                          Data                                Terminal constructor              Authority?
1                            AuthEvidence(packetId\=\"A          Sum.inl                           yes
                             17",\terminalizerId\=\"T3",
                             \replayable\=\true)
2                            ResidualOutcome.residualCl          Sum.inr                           no
                             ass\"q42"


Reproducible Lean replay (executable against lean4/ResidualNonCreation.lean):
open OmegaCore.ResidualClosureLayer

#check residual_not_auth

example :
    ¬ IsAuth
      (residualTerminal
        (ResidualOutcome.residualClass "q42")) :=
  residual_not_auth
    (ResidualOutcome.residualClass "q42")

#print axioms residual_not_auth



                                                             8
Expected result: Lean accepts the example, and the axiom report for residual_not_auth is empty. This is the finite
worked instance behind the informal firewall slogan: q42 may be diagnostic evidence, but its terminal constructor is
Sum.inr, not Sum.inl.
Expected result: Lean accepts the example, and the axiom report for residual_not_auth is empty. This is the finite
worked instance behind the informal firewall slogan: q42 may be diagnostic evidence, but its terminal constructor is
Sum.inr, not Sum.inl.

3.6 Companion kernels
Two additional Lean files establish the same structural separation at other layers of the tower:
OmegaCosmology/Primitives/AuthorityNonPromotion.lean (Descent Authority Lane lane, 109 lines). {[}VERIFIE
D,\CONDITIONAL\+\H‑noEv{]} Models FormalStructure (five constructors: structureDerived, formalModelValid,
possibleTask, branchRepresentation, ruleGeneratesPatterns) and AuthorityTerminal (single constructor sealed\:
\TerminalizerEvidence\→\AuthorityTerminal). Verifies no_formal_to_authority_when_no_terminalizer (L77-82):
under hypothesis H-noEv := TerminalizerEvidence\→\False, no function FormalStructure\→\AuthorityTermin
al exists. This is a hypothesis-gated function-emptiness result over separate types (not a coproduct), modeling the
Descent Authority Lane lane’s requirement that authority demands external descent evidence.
   Vacuity disclosure (scope of this lemma). TerminalizerEvidence is the raw record \{packetId\:\String,\terminalizerId\:
   \String,\replayable\:\Bool\}, which is trivially inhabited (e.g. ⟨"",\"",\false⟩). Hypothesis H-noEv is therefore unsatisfiable
   for this record type, and the lemma is vacuously true: it constrains no system that can actually be built. The kernel’s own
   header records the same limitation (“the original TerminalizerEvidence record is raw and easily inhabited; the non-promotion
   lemmas over it are therefore hypothesis-gated”). We retain the lemma as a type-design statement — it shows the intended shape
   of the Descent Authority Lane gate — and explicitly do not read it as a firewall theorem. A non-vacuous Descent Authority
   Lane lemma requires a terminalizer-evidence type whose inhabitation is itself gated by verified replay/descent rather than by
   free strings and booleans; the file’s VerifiedTerminalizerEvidence lane is a step toward that shape but is not yet non-vacuous
   either (its Prop-valued fields are inhabitable by True). Tracked as PL-024-6.

OmegaCosmology/Primitives/TerminalDisjointness.lean (Obstruction Evidence Lane terminals, 24 lines).
{[}VERIFIED{]} Models the Obstruction Evidence Lane terminals: exactRepair, stabilizedSurvivor, openObstru
ction, refusal. Verifies disjointness of exactRepair from each other terminal (exactRepair\≠\stabilizedSurvivor,
exactRepair\≠\openObstruction, exactRepair\≠\refusal) by contradiction (L14-16). Scope notes: (i) only the
exactRepair boundary is checked — the remaining pairs (stabilizedSurvivor\≠\openObstruction, etc.) are not
proven; (ii) classify_unique is the trivial single-valuedness of a function (rfl plus symm, holding for any function
into any type), not a substantive uniqueness-of-classification result; (iii) this kernel is terminal-internal — it does not
reference 𝕋auth . The cross-lane separation is established by GTTA14_ResidualNonCreation.lean.
   Trichotomy note (Finite Obstruction Calculus vocabulary). The cohomological classification is three-way — exact repair,
   stabilized survivor, open obstruction. refusal is a fourth routing/terminal outcome (NoRule), not a fourth cohomology class;
   the kernel above carries it as a fourth constructor accordingly. Where this paper says “trichotomy”, it names the three-way
   cohomological part only.


3.7 Scope caveat
The Lean kernel models a dependent family, not a categorical natural transformation. It verifies that the family
∏𝑟 IsAuth(residualTerminal(𝑟)) is empty — no function can extract authority from residual terminals. It does not
formalize functors, object-maps, or naturality squares.
The categorical statement Nat(ΩΛΩ , Auth) = ∅ (no natural transformation from the residual-closure functor to the
authority functor) follows by §V.2’s prose reduction: the residual-closure layer carries no descent functor 𝐷 and
no verifier 𝑉 , so any would-be transformation must factor through the dependent family, which is empty. If a for-
getful component map 𝑈 ∶ Nat(ΩΛΩ , Auth) → ∏𝑟 IsAuth(residualTerminal(𝑟)) is constructed under H3, then the
Lean-proven emptiness of the dependent family forces Nat(ΩΛΩ , Auth) empty (a total map into ∅ has empty domain).
Constructing this reduction is the named conditional step PL-024-1; it is not mechanized here. The residual is the
named prose hypothesis H3 (canonical Theorem V.2, L3478-3492; the three bullets at L3482-3484) plus that con-
struction, not a missing coherence condition.



                                                               9
This honest gap is the primary target for Paper B (§5.3).

3.8 Mechanization of the Seven Operational Guards and Typed Component Bridge
To discharge the open obligations PL-024-7 and the typed bridge requirement of PL-024-1, lean4/ResidualNonCreat
ion.lean formalizes:
1. The Seven Operational Guards (IsAuth𝑆 ):
   structure SevenGuards where
     validHash : Bool
     replayMatches : Bool
     terminalizerPresent : Bool
     kappaZero : Bool
     deltaZero : Bool
     descentWitness : Bool
     replayFresh : Bool

   def AllGuardsPass (g : SevenGuards) : Prop :=
     g.validHash = true ∧ g.replayMatches = true ∧ g.terminalizerPresent = true ∧
     g.kappaZero = true ∧ g.deltaZero = true ∧ g.descentWitness = true ∧ g.replayFresh = true
2. Guarded Evidence and Guard Factorization: Authority evidence GuardedAuthEvidence requires a proof of
   AllGuardsPass\guards, preventing unchecked construction. Theorem is_auth_s_factors_through_is_auth shows
   that operational authority IsAuth𝑆 implies structural summand membership IsGuardedAuth.
3. Discrete Diagnostic Cochain Complex: Given a finite cell topology, 0-cochains 𝐶 0 ∶= 𝑉 → ℤ (vertex potentials)
   and 1-cochains 𝐶 1 ∶= 𝐸 → ℤ (edge transition discrepancies) are connected by the discrete coboundary 𝑑0 𝑠(𝑒) ∶=
   𝑠(tgt(𝑒)) − 𝑠(src(𝑒)). Exact repair is defined by IsCoboundary(𝑐) ∶= ∃𝑠, 𝑑0 𝑠 = 𝑐. Non-repairable obstructions
   are defined by non-zero classes in 𝑄1 = 𝐶 1 / im 𝑑0 , i.e., IsObstruction(𝑐) ∶= ¬ IsCoboundary(𝑐).
4. Typed Component Bridge Theorems:
     • Bridge Mutual Exclusion (bridge_mutual_exclusion): The canonical diagnostic route ℛ(𝑐) into Sum. inr and
       the guarded authority route Π♯ (𝑒) into Sum. inl have strictly disjoint images.
     • Zero Authority on Diagnostic Route (bridge_diagnostic_carries_no_authority): Diagnostic terminals carry
       zero authority under both IsGuardedAuth and IsAuth𝑆 .
     • Obstruction Guard Refusal (obstruction_cannot_pass_truthful_guards): For any non-repairable obstruction
       cochain, no evidence whose deltaZero guard is truthful can satisfy AllGuardsPass.
     • Cochain Bridge Disjointness (cochain_bridge_obstruction_disjoint, cochain_bridge_obstruction_not_aut
       h_s): Obstructed cochains mapped via the diagnostic bridge cannot inhabit the authority summand or satisfy
       IsAuth𝑆 .
All theorems are verified axiom-free in Lean 4 without custom axioms (#print\axioms empty).

4. Worked Negative Instance: The Laundered Survivor (Internal Audit — Pending Public
Reproducibility)
4.1 Setup: a Kaggle solver claims certification
We illustrate the firewall on a live internal system (an internal audit, not a public empirical validation — see the section
title and §5): a Kaggle competition solver for Boolean function identification. The solver (BitwiseSolver) enumerates
candidate rules as AST (abstract syntax tree) expressions up to a declared bound (depth ≤ 4, nodes ≤ 8), deduplicates
by truth table, filters candidates against training examples, and reports survivors. The solver’s internal theorem — the
AstShiftExprBoundedReplayKernelTheorem — claims four properties:
1. Canonical survivor enumeration is complete.
2. Replay checks all examples.
3. Singleton query output is preserved by the certificate.
4. The independent replay kernel evaluates the same normal forms as the candidate enumerator.
If all four held, the solver’s output could plausibly be promoted to authority: “the answer is certified because the
enumeration is exhaustive, the replay is complete, the output is determinate, and an independent evaluator agrees.”


                                                            10
This is exactly the self-certification pipeline that the firewall is designed to block.

4.2 The adversarial review
An adversarial code review (the “CC1” review, conducted against the shipped source) attacked all four clauses. Two
are reported by internal audit as refuted, pending public artifacts:
Clause 4 — INTERNAL-AUDIT CLAIM, OPEN UNTIL ARTIFACT ATTACHED (no independent evaluator).
OPEN The “public replay boundary” candidate_rules_for_replay is reported by the internal audit as a one-line delegate
to _candidate_rules — the same internal method, hitting the same process-global singleton rule library. There is no
second code path. An “independent verifier” that calls this boundary re-executes the identical enumerator. This is
textbook replay self-certification. Public promotion requires the audit artifact, command, and output hash listed in
Reproducibility.
Furthermore, the “normal form” is never evaluated. AnfAstRule.apply is self.tt_bytes{[}value\&\0xFF{]} — a truth-
table lookup, not a tree evaluation. The composite expression types (UnaryExpr, BinaryExpr, TernaryExpr) define
no eval method. The canonical s-expression is decorative: a bug in the vectorized truth-table computation (op_shl,
op_shr, op_xor) would silently desync the printed expression from the applied function, and nothing in the pipeline
can detect it.
Clause 1 — INTERNAL-AUDIT CLAIM, OPEN UNTIL ARTIFACT ATTACHED (incomplete enumeration).
OPEN The enumerator build_expr8_library is reported by the internal audit to deduplicate by truth table at every node-
count step, keeping only the single lowest-cost representative. The DP then composes only from kept representatives.
When a function’s minimum-node representative is deeper than an alternative realization, composing through the deep
representative exceeds the depth bound, and the parent function is never built — even though a shallower, higher-node-
count subexpression would have kept both within bounds. A Pareto-complete reference enumerator (retaining the full
(node_count,\depth) frontier per truth table) finds 233 in-bound truth tables missing from the shipped library
(25,535 shipped vs. 25,768 Pareto-complete), of which 213 have shift-realizable in-bound expressions. search_exh
austive\=\True is therefore false for this family. Public promotion requires the audit artifact, command, and output
hash listed in Reproducibility.
Clause 2 — UNATTACKED IN AUDIT. The example-filtering loop genuinely checks all supplied examples under
the internal audit protocol. {[}INTERNAL‑AUDIT\CLAIM{]}
Clause 3 — MISLEADING. {[}INTERPRETIVE{]} Query determinacy (the survivors agree on the query input) is
internal consistency, not correctness. The audit’s own verdict() returns NO-GO when label mismatches occur, proving
determinate-but-wrong is a live possibility.
Additionally, membership in the ast_shift_expr class is a cost-tiebreak artifact: the class is defined by string-matching
shl:1/shr:1 on the canonical s-expression, but which spelling wins the tiebreak depends on lexicographic ordering
("rotl"\\TU\textless{}\"shl"). Functions with genuine in-bound shift realizations are evicted when a rotation spelling
wins. The class is not quotient-saturated — it is not closed under the truth-table equivalence the pipeline quotients
by.

4.3 What the firewall did
Under the reported audit conditions, the authority gate reported authority_certifiable\=\0 for the bit family — and for
several others (unit, gravity) where similar defects were found. The 46.67% baseline accuracy was reported as honest
diagnostic output, not as a certified result. No row was promoted to ExactRuleDerived or UniqueOutputDerived.
This is consistent with the firewall discipline, but is not public empirical validation until the audit artifacts are attached.
Chronologically, the internal audit records reflect two distinct stages: before adversarial review, unverified flags (in-
cluding hardcoded search exhaustiveness) passed the inadequate operational checks on asserted inputs; subsequent
out-of-band review (CC1) revealed the missing 233 truth tables and lack of an independent evaluator. When evaluated
with these corrected inputs, the authority route refused promotion, routing the defect into a residual class.




                                                              11
4.4 The counterfactual
A system without the firewall — where evidence can promote itself to authority — would have:
1. Accepted search_exhaustive\=\True at face value (it is a field on solver output, not independently verified).
2. Treated the determinate query output as certified.
3. Shipped a 46.67% accuracy result as “verified.”
4. Never detected the 233 missing truth tables, the absent evaluator, or the tiebreak-dependent class membership.
The firewall converts this from an informal assumption to a structural distinction: residual terminalization produces an
outcome in the residual summand, which cannot be identified with an authority terminal under constructor disjointness.

4.5 The repeated-demotion pattern
The bit family’s ast_shift_expr is not an isolated case. The same firewall blocked authority promotion for the unit
family and the gravity family, where analogous defects were found (the underlying math was wrong in each case, and
the evidence lane correctly classified the defects as unresolved). The pattern is: the firewall holds precisely where
it should — on families where the solver’s claims do not survive adversarial review. {[}INTERPRETIVE{]} Under
the reported audit conditions this is consistent with the separation being operationally load-bearing; it is not a public
demonstration of it, since the two load-bearing clause refutations (clauses 1 and 4) remain OPEN pending the artifacts
listed in Reproducibility.

5. Honest Scope
This section is the paper’s integrity anchor. We state precisely what is proven, what is conditional, and what is irre-
ducible. Every item corresponds to a finding in the adversarial synthesis that attacked this paper’s claims (16-agent
swarm, firewall_separation_attack.md).

5.1 What is proven (axiom-free)
Pointwise separation: ¬ IsAuth(residualTerminal(𝑟)) — where IsAuth is summand membership, not Def 2.2’s seven
guards
Status: {[}VERIFIED{]}. Lean file (current path): lean4/ResidualNonCreation.lean. Theorem: residual_not_auth.
Dependent-family emptiness: (∀𝑟, IsAuth(residualTerminal(𝑟))) → False
Status: {[}VERIFIED,\CONDITIONAL\+\H‑inhab{]}. Lean file (current path): same. Theorem: nat_residual_auth_em
pty; H-inhab: residual layer inhabited (discharged concretely in-file by authExtractor_empty via residualWitness).
Descent Authority Lane lane, type-design statement: no FormalStructure\→\AuthorityTerminal under H-noEv
Status: {[}VERIFIED,\CONDITIONAL\+\H‑noEv{]} — vacuous: H-noEv is unsatisfiable (see §3.6). Lean file
(current path): lean4/ (historical). Theorem: no_formal_to_authority_when_no_terminalizer; H-noEv: Terminalizer
Evidence\→\False, unsatisfiable because the record is freely inhabited.
Obstruction Evidence Lane terminal disjointness at the exactRepair boundary: exactRepair\≠\stabilizedSurvivor,
≠\openObstruction, ≠\refusal (other pairs not proven)
Status: {[}VERIFIED{]}. Lean file (current path): lean4/ (historical). Theorem: terminal_disjoint_*.
Positive form: an IsAuth inhabitant unpacks to a Sum.inl witness
Status: {[}DEFINITION{]}. Lean file (current path): lean4/ResidualNonCreation.lean. Theorem: authority_only_via
_evidence; proved by the identity function (:=\h) — record unpacking, not an independent structural result.
All five are axiom-free: #print\axioms reports no axioms for any theorem. Bundled and verified in lean4/Residual
NonCreation.lean (see Reproducibility for current instructions).
Note on the Descent Authority Lane lane statement: this does not prove that formal structures cannot promote to
authority when terminalizer evidence is constructible — and, because TerminalizerEvidence is freely inhabited, its


                                                           12
hypothesis can never be discharged, so the lemma is vacuously true and carries no firewall force. It is retained as a
statement of the intended shape of the Descent Authority Lane gate. The load-bearing separation in this paper is the
coproduct result in row 1, which is not vacuous. Making the Descent Authority Lane lane non-vacuous is PL-024-6.

5.2 What is conditional
5.2.1 — Categorical Nat(ΩΛΩ , Auth) = ∅. {[}VERIFIED,\CONDITIONAL\+\hypotheses{]}
The categorical form — no natural transformation from the residual-closure functor to the authority functor — rests
on the prose reduction of §V.2 (canonical Theorem V.2, L3478-3492): the residual-closure layer carries no descent
functor 𝐷 and no verifier 𝑉 , so any would-be transformation must factor through the dependent family (which is
empty by Theorem 3.2). Note the spine states V.2 as {[}CONDITIONAL\(GTTA‑14){]} — “subject to the co-inhabitation
witness clause recorded in GTTA-14, this gives Nat(ΩΛΩ , Auth) = ∅”. This paper’s Lean kernel discharges exactly
that witness clause and no more; we additionally require the bridge 𝑈 below, so the position taken here is strictly
more conservative than the spine’s. The naturality-square portion reduces conditional on constructing the forgetful
component map 𝑈 under H3 — the named step PL-024-1, not mechanized here: given such 𝑈 , the Lean-proven
emptiness of the dependent family forces the domain empty. The gap is the named hypothesis H3 (no 𝐷, no 𝑉 )
together with that construction, not a missing coherence condition. Dischargeable; primary target for Paper B.
5.2.2 — Four separately declared Lean authority encodings. OPEN
The tower carries four separately declared encodings, with no verified common adapter:
 • ResidualClosureLayer.AuthEvidence = String\×\String\×\Bool (many inhabitants)
 • QM.AuthorityTerminal.sealed over TerminalizerEvidence = String\×\String\×\Bool (no declared adapter to
   AuthEvidence)
 • Diagnostic\Composition\Layer.Terminal.AuthBranch (nullary constructor — a singleton)
 • Layered\Authority\Framework.TerminalStatus.ExactAuthority (nullary constructor — a singleton)
A common four-way type-isomorphism is unverified (the two string/string/bool encodings are isomorphic via record
wrapping, and the two singletons are isomorphic to each other, but a uniform adapter across all four is unavailable). The
separation holds per-type (each local IsAuth is proven disjoint from the corresponding residual type). The cross-type
federation — that each local IsAuth factors through §II.2’s single Σ-gate (canonical L1560) — is currently carried in
prose, not mechanized. This is an engineering gap, not a mathematical one: the separation theorem holds at each layer
independently.
5.2.3 — MAJOR-3 lossy 𝜒-pentagon. OPEN
The strict-pullback reindexing core of the Inv pseudofunctor is discharged by the pullback mapping property (hypothesis
H-pb, Def 0.2.3.4). The lossy remainder — the D2 content-carrying 2-cell for non-pullback transport — has four
missing lemmas:
 • L1: comparison-cell well-definedness (non-identity 𝛾𝑢,𝑣 )
 • L2: pentagon for content-carrying 𝜒 (Def II.8.1, canonical L1778-1784)
 • L3a/L3b: unit triangles (canonical L1789)
 • L4: comparison-cell naturality — absent from Def II.8.1 entirely; must be added before it can be discharged
At the existence level, this is irreducible-by-design: un-witnessed transitions are “not arrows of ℒΩ ” by definition
(canonical L489). At the verification level, L1-L4 are a bounded open follow-on requiring Mathlib’s bicategory layer.
MAJOR-3 concerns the diagnostic Inv fibration and is orthogonal to the firewall — it touches no arrow into Auth.
Paper B territory.

5.3 What is irreducible
C4 — Verifier-soundness. OPEN
The replay-checker kernel — the component that recomputes Π♯ and compares replay hashes — must be externally au-
dited. Verifier soundness is an assumption of this development and has not been derived from the listed replay/cochain




                                                           13
premises; C4 is not derivable from finite-replay determinism + terminalization totality + 𝑑1 𝑑0 = 0 (canonical L1714-
1716). It can only be shrunk to a small, audited replay-checker kernel whose correctness is the system’s irreducible
trust root.
The Kaggle case study (§4) illustrates C4 concretely: search_exhaustive\=\True was a field on solver output, not
independently recomputed. The forgery was in the verifier input; the type-level firewall still held; the laundering was
blocked by out-of-band review (the CC1 adversarial audit), not by the IsAuth guards themselves (which passed on the
asserted inputs, such as the hardcoded search_exhaustive\=\True, leaving CC1 to catch the false premise). This is
C4 working exactly as theorized: the type system catches category errors (evidence ≠ authority), but the correctness
of what counts as evidence is the trust root.

5.4 Falsifiability
Falsifiability line. The pointwise theorem is falsified by any Lean term inhabiting IsAuth\(residualTerminal\r) for
some residual r; the categorical theorem is falsified by a valid construction bypassing H3 or by a faithful model of the
tower in which residual closure carries an authority-producing route.
This paper’s central claim fails if:
 • A Lean term of type IsAuth\(residualTerminal\r) can be constructed for any r\:\ResidualOutcome. (This would
   require a proof of Sum.inr\r\=\Sum.inl\e, which is False by constructor disjointness.)
 • The coproduct structure of the terminal type is shown to be an artifact of the modeling choice rather than a faithful
   representation of the tower’s type design. (The coproduct mirrors the §V.2 summand split; a challenge would need
   to show that §V.2’s type assignment is wrong, not just that a different modeling is possible.)

5.5 Tower status
UNIFIED_CONDITIONAL_STRONG — not PROVED, not UNIFIED_EXCEPT_C4.
UNIFIED_EXCEPT_C4 would claim C4 is the only remaining gap. Our own evidence refutes this: at least two open
items are neither C4 nor realization-side (the categorical Nat=∅ missing lemma and the MAJOR-3 lossy D2 pentagon).
The honest status is: the firewall’s load-bearing witness is machine-checked, the coherence core is closed, and what
remains is a short, named, located list of conditionals — none of which falsifies the spine.

6. Related Work and Implications
6.1 Related work
Proof-carrying code (Necula, 1997). {[}STANDARD\+\citation{]} PCC attaches machine-checkable proofs to exe-
cutable code, explicitly separating an untrusted proof producer from a consumer’s small trusted checker. The Layered
Authority Framework firewall operates at a complementary level: rather than verifying that code satisfies a specifica-
tion, the firewall provides a type-level separation preventing residual diagnostics from evaluating as authority termi-
nals. PCC establishes “does this candidate satisfy the specification relative to the checker?”; the firewall establishes
that residual terminalization lands strictly in the residual summand.
Certified compilation (CompCert, CakeML). {[}STANDARD\+\citation{]} Certified compilers carry a proof that
compilation preserves semantics. Like PCC, this addresses correctness of a specific transformation, not the meta-
question of whether the certification pipeline is self-referential. A certified-compilation pipeline would exhibit the
self-authorization failure mode only if the proof-checking or authority-producing step depended on the same unaudited
pipeline whose output it certifies; if the proof is checked by an independent trusted kernel, the situation is different.
Where the failure mode does arise, the Layered Authority Framework firewall would catch it: the evidence-lane output
(compilation diagnostics) cannot type-promote to authority-lane input (correctness certificate).
Byzantine fault tolerance (Lamport, 1982; Castro & Liskov, 1999). {[}STANDARD\+\citation{]} BFT addresses
malicious participants in distributed consensus. The Layered Authority Framework firewall addresses a different ad-
versary: a system that is not malicious but structurally misconfigured — its verification pipeline is circular by design,
not by attack. BFT assumes a fault model and sufficient non-faulty replicas; the firewall instead addresses type-level
evidence/authority separation inside a verification architecture.


                                                           14
Self-verification limits (Gödel’s second incompleteness; Löb’s theorem; MIRI “tiling agents” / Vingean reflec-
tion). {[}STANDARD\+\citation{]} Differs: these establish that a sufficiently strong system cannot prove its own
consistency/soundness; the firewall does not evade this — it localizes it as the irreducible trust root C4 (§5.3) and
type-isolates everything else. (Yudkowsky & Herreshoff 2013; Fallenstein & Soares 2015)
AI alignment verification (Christiano et al., 2018; Irving et al., 2018). {[}STANDARD\+\citation{]} AI safety
proposals often invoke “debate” or “amplification” to verify AI outputs. These proposals face the self-authorization
problem when the debater/amplifier shares a codebase or training distribution with the system being verified. The Lay-
ered Authority Framework firewall offers a concrete type-theoretic criterion for when a proposed verification pipeline
is genuinely external vs. self-referential.

6.2 What is different
{[}INTERPRETIVE{]} Three properties distinguish the Layered Authority Framework firewall from prior work:
1. Structural, not policy. The separation is enforced by constructor disjointness (im(inl) ∩ im(inr) = ∅), not by
   access-control lists or runtime flags. Residual terminalization cannot evaluate to an authority certificate.
2. Machine-checked. The pointwise form is proven in a small axiom-free Lean 4 kernel (bundled in lean4/Residual
   NonCreation.lean; §3.3). The proof is auditable, replayable, and carries no hidden dependencies.
3. Honest about its trust root. The paper explicitly names C4 (verifier-soundness) as an irreducible axiom. No finite
   system escapes this; we disclose it rather than hiding it behind a stronger claim.

6.3 Implications
{[}INTERPRETIVE{]} Any AI system that can modify its own verification pipeline — retrain its reward model, update its
evaluation rubric, adjust its confidence thresholds — should expose a structural separation between evidence production
and authority production, or else state why an equivalent anti-self-authorization mechanism is present. The Layered
Authority Framework tower provides one concrete realization: the evidence lane detects and classifies, the authority
lane certifies, and the types prevent cross-contamination.
The core separation kernel is bundled directly in this deposit under lean4/ResidualNonCreation.lean (with histor-
ical development in GTTA14_ResidualNonCreation.lean). The categorical extension — formalizing the natural-
transformation emptiness and the MAJOR-3 full discharge — is an open research target (Paper B).
References
 • Necula, G. C. (1997). Proof-Carrying Code. POPL ’97, 106–119.
 • Leroy, X. (2009). Formal verification of a realistic compiler (CompCert). Communications of the ACM, 52(7),
   107–115.
 • Kumar, R., Myreen, M. O., Norrish, M., & Owens, S. (2014). CakeML: A Verified Implementation of ML. POPL
   ’14, 179–191.
 • Lamport, L., Shostak, R., & Pease, M. (1982). The Byzantine Generals Problem. ACM TOPLAS, 4(3), 382–401.
 • Castro, M., & Liskov, B. (1999). Practical Byzantine Fault Tolerance. OSDI ’99.
 • Irving, G., Christiano, P., & Amodei, D. (2018). AI Safety via Debate. arXiv:1805.00899.
 • Christiano, P., Shlegeris, B., & Amodei, D. (2018). Supervising Strong Learners by Amplifying Weak Experts
   (iterated amplification). arXiv:1810.08575.
 • Yudkowsky, E., & Herreshoff, M. (2013). Tiling Agents for Self-Modifying AI, and the Löbian Obstacle. MIRI.
 • Fallenstein, B., & Soares, N. (2015). Vingean Reflection: Reliable Reasoning for Self-Improving Agents. MIRI
   Technical Report.
Notation

Symbol                                  Definition                              First use
                                        Space of 1-cochains (defect             §2.1
𝐶1                                      measurements)
                                        0-coboundary operator (repair)          §2.1
𝑑0


                                                           15
Symbol                                     Definition                                  First use
                                           Repair quotient (obstructions modulo        §2.1
𝑄1 = 𝐶 1 /im 𝑑0                            exact repairs)
                                           First cohomology (non-repairable            §2.1
𝐻 1 = ker 𝑑1 /im 𝑑0                        obstruction cycles)
                                           1-coboundary operator (closure)             §2.1
𝑑1
                                           Terminalizer (authority)                    §2.1
Π♯
                                           Global terminal type: 𝕋auth ⊕ (𝕋res + 𝔽res ) §3.1
𝕋
                                           Authority predicate: ∃ 𝑒, 𝑡 = inl 𝑒         §3.1
IsAuth(𝑡)
                                                                                       §3.1
residualTerminal(𝑟)                        inr 𝑟 (maps residuals into the disjoint
                                           summand)
                                           Set of natural transformations 𝐹 ⇒ 𝐺        §3.6
Nat(𝐹 , 𝐺)
                                           Residual-closure layer (Residual Closure    §2.3
ΩΛΩ                                        Layer, layer 6)
                                           Authority functor / Σ-record (§II.2)        §2.4
Auth
                                           The Separation Theorem (evidence ≠          §1.3
[𝑞] ∈ 𝑄1 ⇏ Auth                            authority)



Claim Ledger
Per the paper hygiene standard, every substantive claim is typed with the fixed tags {[}DEFINITION{]}, {[}VERIFIED{]},
{[}PROVEN,\CONDITIONAL\+\H1...Hn{]}, {[}STANDARD\+\citation{]}, {[}MECHANIZED‑PARTIAL{]}, {[}WORKE
D\EXAMPLE{]}, {[}IMPLEMENTATION\CONTRACT{]}, {[}SCOPE\FENCE{]}, {[}CONJECTURE{]}, {[}INTERPRETIV
E{]}, or OPEN. A standalone companion ledger is also provided in authority_firewall_claim_ledger.md.

Claim                                      Type                                        Location
Five primitives compress the tower         {[}VERIFIED,\CONDITIONAL\+\hypot            Theorem 0.1, §2.1; imported from the
                                           heses{]}                                    versioned canonical spine
Five primitives and Authority Σ-record     {[}DEFINITION{]}                            Definition 2.1, §2.1; Definition 2.2, §2.4
Authority type / IsAuth / descent-packet   {[}SCOPE\FENCE{]}                           Definition 2.2, §2.4; Finite Obstruction
data are Descent Authority Lane-owned                                                  Calculus/Layered Authority Framework
and imported; the non-promotion rule is                                                Compliance Note
this paper’s Layered Authority
Framework contribution
Pointwise separation:                      {[}VERIFIED{]}                              Theorem 3.1, §3.2
¬ IsAuth(residualTerminal(𝑟)), at the
zero-guard IsAuth scope
Mechanized IsAuth carries none of Def      {[}SCOPE\FENCE{]}                           §2.4 guard-scope firewall; PL-024-7
2.2’s seven guards; AuthEvidence is
freely inhabited
ContractAuthority /                        {[}SCOPE\FENCE{]}                           §2.5
VerifierScopedAuthority in scope;
SemanticAuthority NOT AVAILABLE
(no semantic adapter declared)
Dependent-family emptiness                 {[}VERIFIED,\CONDITIONAL\+\H‑               Theorem 3.2, §3.2; H-inhab: residual
                                           inhab{]}                                    layer inhabited




                                                              16
Claim                                       Type                               Location
Descent Authority Lane-lane                 {[}VERIFIED,\CONDITIONAL\+\H‑      §3.6 vacuity disclosure; §5.1; PL-024-6
non-promotion under H-noEv —                noEv{]}
vacuous, H-noEv unsatisfiable
Obstruction Evidence Lane terminal          {[}VERIFIED{]}                     §3.6; §2.2
disjointness at the exactRepair boundary
(other pairs unproven); refusal/NoRule is
a fourth routing terminal, not a fourth
cohomology class
classify_unique is trivial                  {[}DEFINITION{]}                   §3.6
single-valuedness of a function, not
substantive classification uniqueness
authority_only_via_evidence is the          {[}DEFINITION{]}                   §5.1
identity function (:=\h) — record
unpacking
Worked q42 replay                           {[}WORKED\EXAMPLE{]}               §3.5
Bundled Lean kernel in                      {[}IMPLEMENTATION\CONTRACT{]}      Reproducibility
lean4/ResidualNonCreation.lean
Clause 4 refuted (no independent            OPEN                               §4.2; internal audit claim pending public
evaluator)                                                                     artifact
Clause 1 refuted (233 missing truth         OPEN                               §4.2; internal audit claim pending public
tables)                                                                        artifact
Clause 2 unattacked in audit                {[}INTERNAL‑AUDIT\CLAIM{]}         §4.2
Clause 3 (determinacy ≠ correctness)        {[}INTERPRETIVE{]}                 §4.2
Categorical Nat = ∅                         {[}VERIFIED,\CONDITIONAL\+\hypot   §5.2.1; hypotheses H3 and
                                            heses{]}                           dependent-family-to-Nat bridge
Four-type authority federation              OPEN                               §5.2.2
MAJOR-3 D2 content-carrying 2-cell          OPEN                               §5.2.3
C4 verifier-soundness                       OPEN                               §5.3
Related-work positioning                    {[}STANDARD\+\citation{]}          §6.1
Firewall blocks self-authorization in       {[}INTERPRETIVE{]}                 §4.3; artifact-dependent
practice
Any autonomous AI needs structural          {[}INTERPRETIVE{]}                 §6.3
firewall


Definition audit. The five primitives, the Authority Σ-record, IsAuth, and residualTerminal are definitions. The
theorem-level claims begin only when the paper establishes disjointness or derives an uninhabited family from those
definitions.
Reproducibility
Lean — Bundled kernel verification:
The primary mathematical kernel is bundled directly within this package at lean4/ResidualNonCreation.lean:
 • Source: lean4/ResidualNonCreation.lean (108 lines, pure Lean 4, no Mathlib required).
 • Command:
   lean lean4/ResidualNonCreation.lean
 • Axiom report: #print\axioms is executed in-file for residual_not_auth, nat_residual_auth_empty, authority_on
   ly_via_evidence, and authExtractor_empty. Each prints: \XeTeXglyph\numexpr\XeTeXcharglyph"0027\rela
   x{}OmegaCore.ResidualClosureLayer.\TU\textless{}theorem\TU\textgreater{}\XeTeXglyph\numexpr\XeTeX
   charglyph"0027\relax{}\does\not\depend\on\any\axioms.
 • Scope reminder: an axiom-free green build certifies only the exact statements listed in §5.1 at the strength stated
   there — in particular the zero-guard reading of IsAuth (§2.4). It does not discharge PL-024-1 … PL-024-8.
Python reference implementation & tests:


                                                               17
 • Tests (11 passed):
   py -3.12 -m pytest code/tests/test_authority_firewall.py
 • Deposit verification:
   py -3.12 verify_deposit.py --test code/tests/test_authority_firewall.py

Kaggle CC1 (internal audit — pending public reproducibility; tracked as PL-024-4): The §4 negative instance
is an internal-audit claim. The following public artifacts are required before it carries empirical status and are not yet
attached:
 • Commit: (pending)
 • Command: (pending)
 • Missing-table report hash: (pending)
 • Baseline-score report hash: (pending)
Audit Companions:
 • The Omega Sweeper structure-sweep synthesis: omega_engine/research/omega_sweeper/04_model_runs/run_
   024_authority_firewall/final_synthesis.md.
 • The 16-agent adversarial synthesis: omega_engine/.product_development/initial_planning_docs/firewall_separ
   ation_attack.md.
Finite Obstruction Calculus / Layered Authority Framework Compliance Note
Role: Layered Authority Framework-side authority non-promotion paper. It states and mechanizes (pointwise) the
rule that the Obstruction Evidence Lane evidence lane cannot reach the Descent Authority Lane authority summand.
It is a constraint on authority, not a source of it.
                                                     𝑑0      𝑑1
Degree: Finite, degree-1 obstruction regime. 𝐶 0 −→ 𝐶 1 −→ 𝐶 2 ; 𝑄1 ∶= 𝐶 1 / im 𝑑0 ; 𝐻 1 = ker 𝑑1 / im 𝑑0 . Separa-
tion is proven at the pointwise type level (terminal-type discipline), not the categorical level.
Obstruction regime / Finite Obstruction Calculus data: ObstructionRegime(𝑘=1); cochains 𝐶 0 , 𝐶 1 , 𝐶 2 ; differen-
tials 𝑑0 , 𝑑1 ; 𝑑1 ∘ 𝑑0 = 0 is a declared/imported axiom (canonical L1714-1716), not re-proven here. ZeroRel / local
sameness: exactness at 𝐶 1 iff 𝐻 1 = 0 (the exact-repair case im 𝑑0 = ker 𝑑1 ). Gauge/observer: repair = adjustment
by a 0-cochain (im 𝑑0 ); no observer norm is declared in this paper. Lift policy: no lift is claimed or licensed here.
Terminal policy: 𝕋 = 𝕋auth ⊕ (𝕋res + 𝔽res ), with refusal/NoRule as a fourth routing terminal (the cohomological
classification is three-way).
Consumes: Theorem 0.1 (compression) — imported, conditional; the canonical §II.2 Authority Σ-record and seven-
guard IsAuth𝑆 — Descent Authority Lane-owned, imported; §V.2’s residual-closure bullets; hypothesis H3 (no
descent functor 𝐷, no verifier 𝑉 on residual closure).
Produces: Theorem 3.1 (pointwise coproduct separation) — mechanized, axiom-free; Theorem 3.2 (dependent-family
emptiness) under H-inhab; Theorem 3.3 (operational seven-guard factorization is_auth_s_factors_through_is_auth);
Theorem 3.4 (typed component bridge mutual exclusion and obstruction defect refusal); the Layered Authority Frame-
work non-promotion rule [𝑞] ∈ 𝑄1 ⇏ Auth at the terminal-type-discipline scope.
Does not produce: SemanticAuthority (no semantic adapter declared); a mechanized categorical Nat(ΩΛΩ , Auth) =
∅; a discharge of C4; public empirical validation; the four-type authority federation; any lift licence.
Authority status: Authority-bearing paper — “Authority: none” does not apply. Scoped per §2.5: Contrac-
tAuthority and VerifierScopedAuthority are in scope; SemanticAuthority is NOT AVAILABLE. This paper mints
no authority; it constrains the routes by which authority may be claimed. Any authority-bearing use of this firewall
requires a Descent Authority Lane/Layered Authority Framework descent packet carrying SpecificationIdentity,
DetectorAdequacy, ExhaustionWitness, EvidenceCeiling, ReplayWitness, Terminalizer, and an IsAuth guard —
of which this paper mechanizes the structural IsAuth, the operational seven-guard IsAuth𝑆 , and the typed component
bridge in lean4/ResidualNonCreation.lean; SpecificationIdentity, DetectorAdequacy, and EvidenceCeiling are
declared here as required and are NOT supplied (PL-024-8).
Declared imports: compression Theorem 0.1; canonical §II.2 Authority record + IsAuth𝑆 ; §V.2 prose reduction; H3;
H-pb (pullback mapping property, Def 0.2.3.4).
OracleNeeded / Q-gated items: PL-024-1 (categorical natural transformation from the typed component bridge under
H3); the Layer-5 “continuum finite-shadow” (Ω𝜅 , Finite-Shadow Approximation) is named in the architecture but
not constructed at this paper’s declared finite degree — Q-gated, and nothing here depends on it; MAJOR-3 L1-L4
(𝜒-pentagon, unit triangles, comparison-cell naturality), which additionally need Mathlib’s bicategory layer.


                                                           18
Layered Authority Framework boundary: Descent Authority Lane owns the Authority type, IsAuth, and descent-
packet data. Layered Authority Framework owns the governance capstone, terminalization discipline, and the au-
thority non-promotion rules — this paper’s contribution sits here. Finite Obstruction Calculus/Obstruction Evi-
dence Lane diagnoses, classifies, and routes obstruction packets and mints no authority. Tower layer labels (1-6) are
role/routing indices, not ontological levels.
Mechanization status: {[}MECHANIZED‑PARTIAL{]}. Mechanized and re-verified axiom-free: residual_not_auth,
nat_residual_auth_empty, authExtractor_empty, is_auth_s_factors_through_is_auth, guarded_evidence_satis
fies_is_auth_s, diagnostic_not_guarded_auth, diagnostic_not_auth_s, bridge_mutual_exclusion, bridge_diagn
ostic_carries_no_authority, obstruction_cannot_pass_truthful_guards, cochain_bridge_obstruction_disjoint,
cochain_bridge_obstruction_not_auth_s, no_formal_to_authority_when_no_terminalizer (vacuous — see §3.6),
terminal_disjoint_*, classify_unique (trivial), authority_only_via_evidence (identity function). Not mechanized: the
full categorical natural transformation, the federation, C4.
Remaining open obligations: PL-024-1 (categorical natural transformation under H3); PL-024-2 (four-type federa-
tion through one §II.2 Σ-gate); PL-024-3 (MAJOR-3 L1-L4); PL-024-4 (public Kaggle artifacts); PL-024-5 (C4 replay-
checker audit contract); PL-024-6 (non-vacuous Descent Authority Lane lane); PL-024-7 (RESOLVED: mechanized
in lean4/ResidualNonCreation.lean); PL-024-8 (SpecificationIdentity / DetectorAdequacy / EvidenceCeiling for
authority-bearing use).
Formalization-status firewall. Any Lean, Rust, or replay artifact cited here supports only the exact finite statement it
mechanizes. It does not automatically discharge PL-Finite Obstruction Calculus, Q, continuum, physical-realization,
or Layered Authority Framework authority obligations. A status upgrade requires an explicit theorem-ledger mapping,
hypotheses check, build receipt, axiom/sorry audit, and adversary acceptance. Concretely for this paper: the green,
axiom-free build certifies inr\≠\inl, the seven operational guards factorization, and the typed component bridge inside
a declared terminal-type discipline — it certifies no naturality, no verifier soundness, and no empirical claim.
Detector adequacy warning. A replayable detector/profile is not automatically adequate for a claim. A collapsing
detector can make every profile exact. Any authority-bearing Layered Authority Framework use requires a Detect
orAdequacy certificate naming the protected distinctions, adversarial cases, and known blind spots for the declared
claim scope. This paper supplies no such certificate, and §4 is the cautionary instance: before adversarial review,
unverified flags passed the inadequate operational checks; replay alone did not detect the missing truth tables. Detector
adequacy is therefore prior to, and not implied by, replayability (PL-024-8).
What This Paper Does NOT Claim
   Best framing: This paper is a finite type-theoretic firewall showing that residual evidence cannot inhabit the authority terminal
   summand.

It is NOT:
 • A complete proof of the Layered Authority Framework tower. The tower status is UNIFIED_CONDITIONAL_
   STRONG (§5.5).
 • A complete AI-safety theorem. Structural separation alone does not suffice; C4 (§5.3) is irreducible and out-of-
   band auditing remains necessary.
 • A complete categorical theorem. It does NOT claim the categorical Nat(ΩΛΩ , Auth) = ∅ is mechanized. That is
   a named open conditional (§5.2.1).
 • A public empirical Kaggle validation. The Kaggle case is currently an internal-audit illustration pending public
   reproducibility artifacts (§4).
 • A claim of SemanticAuthority. No semantic adapter is declared, so nothing here licenses “the answer is true.”
   The reachable scopes are ContractAuthority and VerifierScopedAuthority (§2.5).
 • A claim that operational guards replace external verifier soundness. The mechanized IsAuth𝑆 formalizes the
   operational guards; soundness relative to external ground truth remains the C4 trust root (§5.3).
 • A Descent Authority Lane firewall theorem. The Descent Authority Lane-lane lemma is vacuous — its hypoth-
   esis is unsatisfiable for the record type it quantifies over (§3.6) — and is retained only as a type-design statement.
Additional non-claims:
 • It does NOT claim the Kaggle result is “good.” The 46.67% baseline is honest, not impressive. The paper’s value
   is the theorem, not the score.



                                                                19
 • It does NOT introduce or rely on motivic structures or the Langlands program. The Lean-proven pointwise theorem
   uses only type-theoretic coproduct disjointness; higher-categorical and homological language is used only in the
   scoped Layered Authority Framework background and conditional extensions.
Revision Notes
Version Note: v2.1.0 (2026-10-08). Standardized academic release incorporating publication review remediations: -
Bundled self-contained Lean 4 proof in lean4/ResidualNonCreation.lean under exact OmegaCore.ResidualClosureL
ayer namespace. - Enforced strict runtime payload, tag, and exact boolean guard contracts in code/mod_authority_fir
ewall_core.py with 10 passing unit tests covering all reproduced review edge cases. - Deflated constructor disjointness
claims to eliminate self-authorization overreach, clarifying that coproduct disjointness prevents identifying an existing
residual terminal with an authority certificate. - Reconciled audit narrative into explicit pre-review and post-review
stages; downgraded Clause 2 to internal audit claim. - Aligned mathematical terminology: repair quotient 𝑄1 vs first
cohomology 𝐻 1 , injection image intersection im(inl) ∩ im(inr) = ∅. - Corrected architecture diagram routing for
Layer 6. - Aligned code license to PolyForm Noncommercial 1.0.0 and removed pending DOI placeholder.
Version Note: v2.0.1 (2026-10-07). Release verification tooling alignment.
Version Note: v2.0.0 (2026-10-07). Initial publication-grade monograph promotion.
Version Note: v1 Pre-Print / v0.1 Pre-Print (June 2026). Historical pre-print drafts.
     Pedagogical Crosswalk Notice: Streamlined pedagogical exposition for this kernel is provided under 100_mathematical_fou
     ndations/. This monograph remains the primary mathematical home.

Claim-ID body index (packaging)

ID                                                             Home
AF‑01                                                          sibling authority_firewall_claim_ledger.md
AF‑02                                                          sibling authority_firewall_claim_ledger.md
AF‑03                                                          sibling authority_firewall_claim_ledger.md
AF‑04                                                          sibling authority_firewall_claim_ledger.md
AF‑05                                                          sibling authority_firewall_claim_ledger.md
AF‑06                                                          sibling authority_firewall_claim_ledger.md
AF‑07                                                          sibling authority_firewall_claim_ledger.md
AF‑08                                                          sibling authority_firewall_claim_ledger.md
AF‑09                                                          sibling authority_firewall_claim_ledger.md
AF‑20                                                          sibling authority_firewall_claim_ledger.md
AF‑21                                                          sibling authority_firewall_claim_ledger.md
AF‑22                                                          sibling authority_firewall_claim_ledger.md
AF‑23                                                          sibling authority_firewall_claim_ledger.md
AF‑24                                                          sibling authority_firewall_claim_ledger.md
AF‑10                                                          sibling authority_firewall_claim_ledger.md
AF‑11                                                          sibling authority_firewall_claim_ledger.md
AF‑12                                                          sibling authority_firewall_claim_ledger.md
AF‑13                                                          sibling authority_firewall_claim_ledger.md
AF‑14                                                          sibling authority_firewall_claim_ledger.md
AF‑15                                                          sibling authority_firewall_claim_ledger.md
AF‑16                                                          sibling authority_firewall_claim_ledger.md
AF‑17                                                          sibling authority_firewall_claim_ledger.md
AF‑18                                                          sibling authority_firewall_claim_ledger.md
AF‑19                                                          sibling authority_firewall_claim_ledger.md
IsAuth                                                         sibling authority_firewall_claim_ledger.md
residualTerminal                                               sibling authority_firewall_claim_ledger.md
authority_only_via_evidence                                    sibling authority_firewall_claim_ledger.md
PL‑024‑1                                                       sibling authority_firewall_claim_ledger.md
PL‑024‑2                                                       sibling authority_firewall_claim_ledger.md


                                                             20
ID          Home
PL‑024‑3    sibling authority_firewall_claim_ledger.md
PL‑024‑4    sibling authority_firewall_claim_ledger.md
PL‑024‑5    sibling authority_firewall_claim_ledger.md
PL‑024‑6    sibling authority_firewall_claim_ledger.md
PL‑024‑7    sibling authority_firewall_claim_ledger.md
PL‑024‑8    sibling authority_firewall_claim_ledger.md
PL‑024‑9    sibling authority_firewall_claim_ledger.md




           21

```

## `atlas/archive/070_pea/160_the_authority_firewall_a_machine_checked_separation_of_evidence_from_authority_in_finite_systems/docs/render_receipt.json`

- original: `atlas/archive/070_pea/160_the_authority_firewall_a_machine_checked_separation_of_evidence_from_authority_in_finite_systems/docs/render_receipt.json`
- sha256: `c0db0990780a04c6185d88d7683ec84f0b3553b9ff066c4e9cb6dfd1ab350400`
- words: 5

```json
{"artifacts":{"authority_firewall_monograph.md":"39dc21a60264b525296d1ff3485205524d6fc3b556451b424ad2b15d0042d59f","authority_firewall_monograph.pdf":"78dbead83916323d7a031bd2a3f77fb1658bfecc41c61cbf0ff3fdf017634ba7","authority_firewall_monograph.tex":"51c7bde1a647544f827eb8e87eac2c03d95d603fc0de7393a78088cba5a9733e","authority_firewall_monograph.txt":"4df03bb3faf09045d44e43368a061a769f17f69d047ca8a92257ef1464639ba1"},"builder_sha256":"d3928c3be21b8b92439a3070a7346ea8916e16dbd15966022249776c9d37f33f","formula_occurrences":176,"manuscript_sha256":"39dc21a60264b525296d1ff3485205524d6fc3b556451b424ad2b15d0042d59f","mathematical_truth":"not_assessed","md_tex_math":"ordered_structural_match","md_txt_math":"ordered_structural_match","missing_glyphs":0,"overfull_hboxes":0,"pandoc":"pandoc 3.7.0.2","paper_id":"87b0df9c-742a-4f79-a88b-41125039a741","pdf":"fresh_compilation_bound_to_bytes","pdf_symbolic_equivalence":"not_established","preamble_sha256":"6a84cb5c9b615b71fbb657a6abdffe030db34bafeef389460560351282e7794d","registry_sha256":"efc7cf2352e1b17051fee16c69cfeec76bcfd1fbca5de94ea1768922dbc19b79","schema":"omega.render.v1","source_date_epoch":1792713600,"spine_sha256":"4793bca876a41b42fe26aa5e563da48d7cc157ea5e0acdf329bd13249f705350","xelatex":"MiKTeX-XeTeX 4.16 (MiKTeX 25.12)"}

```

## `atlas/archive/070_pea/160_the_authority_firewall_a_machine_checked_separation_of_evidence_from_authority_in_finite_systems/lean4/axiom_report.txt`

- original: `atlas/archive/070_pea/160_the_authority_firewall_a_machine_checked_separation_of_evidence_from_authority_in_finite_systems/lean4/axiom_report.txt`
- sha256: `0f91cd550b93decb342937037d0141529bd64b75ba25b344a09abd96587fea07`
- words: 70

```text
'OmegaCore.ResidualClosureLayer.residual_not_auth' does not depend on any axioms
'OmegaCore.ResidualClosureLayer.nat_residual_auth_empty' does not depend on any axioms
'OmegaCore.ResidualClosureLayer.authExtractor_empty' does not depend on any axioms
'OmegaCore.ResidualClosureLayer.is_auth_s_factors_through_is_auth' does not depend on any axioms
'OmegaCore.ResidualClosureLayer.diagnostic_not_guarded_auth' does not depend on any axioms
'OmegaCore.ResidualClosureLayer.diagnostic_not_auth_s' does not depend on any axioms
'OmegaCore.ResidualClosureLayer.bridge_mutual_exclusion' does not depend on any axioms
'OmegaCore.ResidualClosureLayer.obstruction_cannot_pass_truthful_guards' does not depend on any axioms
'OmegaCore.ResidualClosureLayer.cochain_bridge_obstruction_disjoint' does not depend on any axioms
'OmegaCore.ResidualClosureLayer.cochain_bridge_obstruction_not_auth_s' does not depend on any axioms

```

## `atlas/archive/070_pea/160_the_authority_firewall_a_machine_checked_separation_of_evidence_from_authority_in_finite_systems/lean4/lake-manifest.json`

- original: `atlas/archive/070_pea/160_the_authority_firewall_a_machine_checked_separation_of_evidence_from_authority_in_finite_systems/lean4/lake-manifest.json`
- sha256: `987b3870e3d3b6652227832a6c32a43442cea2d51c9a07e78e4413ea53222f94`
- words: 12
- also_byte_identical:
  - `atlas/archive/070_pea/190_authority_firewall_and_verification_limits/lean4/lake-manifest.json`

```json
{"version": "1.2.0",
 "packagesDir": ".lake/packages",
 "packages": [],
 "name": "authority_firewall",
 "lakeDir": ".lake",
 "fixedToolchain": false}

```

## `atlas/archive/070_pea/160_the_authority_firewall_a_machine_checked_separation_of_evidence_from_authority_in_finite_systems/scripts/obstruction-preamble.tex`

- original: `atlas/archive/070_pea/160_the_authority_firewall_a_machine_checked_separation_of_evidence_from_authority_in_finite_systems/scripts/obstruction-preamble.tex`
- sha256: `6a84cb5c9b615b71fbb657a6abdffe030db34bafeef389460560351282e7794d`
- words: 132
- also_byte_identical:
  - `atlas/archive/070_pea/170_finite_authority_and_non_terminal_computation/scripts/obstruction-preamble.tex`
  - `atlas/archive/070_pea/180_the_anomalon_boundary/scripts/obstruction-preamble.tex`

```tex
% Academic LaTeX preamble for representation abundance is not physical authority.
%
% Typesetting is not evidence for any claim.
% Uses XeLaTeX for comprehensive Unicode and math font support.

\usepackage{fontspec}
\usepackage{unicode-math}
\setmainfont{Times New Roman}
\setmonofont{Cascadia Mono}[Scale=0.80]
\setmathfont{Latin Modern Math}
\usepackage{newunicodechar}
\newunicodechar{⊕}{\ensuremath{\oplus}}
\newunicodechar{⟨}{\ensuremath{\langle}}
\newunicodechar{⟩}{\ensuremath{\rangle}}
\newunicodechar{∧}{\ensuremath{\wedge}}
\newunicodechar{⊔}{\ensuremath{\sqcup}}

\usepackage{amsmath,amssymb,amsthm}
\usepackage[margin=1in]{geometry}
\usepackage{longtable,booktabs,array}
\usepackage{microtype}
\usepackage{enumitem}
\setlist{nosep,leftmargin=1.4em}

\usepackage[dvipsnames]{xcolor}
\usepackage[colorlinks=true,linkcolor=RoyalBlue,urlcolor=RoyalBlue,
            citecolor=RoyalBlue,breaklinks=true]{hyperref}
\usepackage{fvextra}
\usepackage{framed}
\fvset{breaklines=true,breakanywhere=true,fontsize=\small}
\RecustomVerbatimEnvironment{verbatim}{Verbatim}{breaklines=true,breakanywhere=true,fontsize=\small}

\AtBeginEnvironment{longtable}{\small}
\setlength{\tabcolsep}{4pt}
\renewcommand{\arraystretch}{1.15}

\providecommand{\tightlist}{%
  \setlength{\itemsep}{0pt}\setlength{\parskip}{0pt}}

\definecolor{quoterule}{gray}{0.75}
\renewenvironment{quote}
  {\begin{leftbar}\small}
  {\end{leftbar}}

\usepackage[htt]{hyphenat}
\usepackage{xurl}
\emergencystretch=3em
\sloppy
\hfuzz=0pt
\vfuzz=0pt
\hbadness=10000
\vbadness=10000

% Preserve Unicode symbols in prose and verbatim code with a local font fallback.
\newfontfamily\paperSymbolFont{Cambria Math}
\newXeTeXintercharclass\paperSymbolClass
\XeTeXcharclass"21CF=\paperSymbolClass
\XeTeXcharclass"2200=\paperSymbolClass
\XeTeXcharclass"2203=\paperSymbolClass
\XeTeXcharclass"2208=\paperSymbolClass
\XeTeXcharclass"2227=\paperSymbolClass
\XeTeXcharclass"2205=\paperSymbolClass
\XeTeXcharclass"2295=\paperSymbolClass
\XeTeXcharclass"2294=\paperSymbolClass
\XeTeXcharclass"27E8=\paperSymbolClass
\XeTeXcharclass"27E9=\paperSymbolClass
\XeTeXcharclass"1D53D=\paperSymbolClass
\XeTeXcharclass"1D54B=\paperSymbolClass
\XeTeXinterchartoks 0 \paperSymbolClass={\begingroup\paperSymbolFont}
\XeTeXinterchartoks \paperSymbolClass 0={\endgroup}
\XeTeXinterchartoks 4095 \paperSymbolClass={\begingroup\paperSymbolFont}
\XeTeXinterchartoks \paperSymbolClass 4095={\endgroup}
\XeTeXinterchartokenstate=1

% Long code identifiers in narrow table cells may break without changing tokens.
\DeclareRobustCommand{\texttt}[1]{{\paperSymbolFont\nolinkurl{#1}}}


```
