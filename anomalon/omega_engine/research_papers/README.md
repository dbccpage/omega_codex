# Omega Engine Research Papers (`omega_engine_research_papers`)

AuthorityEffect: None.

The canonical Clean Architecture bounded context and Python swarm engine for mathematical research paper generation, formal claim tracking, exact dual witness verification, and multi-agent adversarial auditing.

## Integrated Foundations

- **Discrete Deformation Calculus (DDC)**: Operational rune trace alphabet $\mathcal{A}_{\mathrm{DDC}} = \{C, R, E, I, \Lambda, D, M, T\}$, 8 runtime laws, and homotopy deformation.
- **Algorithm Prime Triad**: Prime -1 (Proposal Intake), Prime 000 (7-step declaration sequence), Prime 001 (Boundary/Transport Adapters), and Prime 002 (Master Continuation Predicate $\mathsf{CanContinue}_n$).
- **Calculus of Obstruction, Descent, and Authority (CODA)**: Nine-Layer Stack (FOC through GTLA), exact rational dual witness certificates ($y^* \in \ker(D^T)$), continuum enclosure bounds, and the Seven Halt Guards.
- **Sovereign Rust Math Delegation**: Typed domain protocol delegation to native crates under `omega_engine/crates_rs` (`omega_wdp` DDC/CODA/Prime modules, `omega_solvers`, `omega_homology`, `omega_holonomy`, `omega_linear_algebra`).
- **Symbol Game & MSS-N Tower**: Discrete manifold retraction turns, strict descent on $(\Gamma_2, \Phi_1, \text{defect\_count})$, packet envelopes sealed with NFC, the marker `omega-canonical-v1`, and bare SHA-256, and 9-dot gauge breaks. RFC 8785 is the separate module `omega_engine/crates_rs/omega_symbol_game_runtime/src/jcs.rs`, not this sealer.
- **52-Point Republication Gate & 6-Step Harmonization**: Automated verification with `checklist.py`, two-tier checksum manifests, and hermetic Zenodo deposit packaging.
- **Preflight Verification Gate**: Fully tested, deterministic Python gate (`deposit_preflight.py`) enforcing the four preflight invariants: standalone release verifiers (`UNVERIFIED_RELEASE_SCRIPT`), TeX/PDF rendering parity (`TEX_PDF_HASH_DESYNCHRONIZATION`), discrete dual-witness certificates (`EXACTNESS_WITHOUT_DUAL_WITNESS_CERTIFICATE`), and Windows MAX_PATH / directory pollution boundaries (`DEPOSIT_MAXPATH_OVERFLOW_AND_DIR_POLLUTION`).
- **Paper Edition & Harmonization Pipeline**: Automated scaffolding, alignment, and derived-asset rebuilding via `use_cases.paper_edition` (`cli.py`, `scaffold.py`, `rebuild.py`).
- **Multi-Perspective Swarm Orchestration**: Techne, Panepistimion, Ooutwire Bureau, and Thanatos / Nemesis swarms.

## Primary CLI Commands

```bash
# Preflight self-consistency check
py -3.12 -m omega_engine_research_papers preflight

# Evaluate preflight gate on an active paper package
py -3.12 -m omega_engine_research_papers preflight --paper-path <paper_dir>

# Unified 8-stage paper review swarm
py -3.12 -m anomalon.omega_engine.research_papers.use_cases.paper_review.cli run-all --paper-path <paper_dir>

# Harmonize and rebuild derived assets
py -3.12 -m omega_engine_research_papers edition rebuild --paper-path <paper_dir>
# (or directly via use_cases.paper_edition.cli)
py -3.12 -m anomalon.omega_engine.research_papers.use_cases.paper_edition.cli rebuild --paper-path <paper_dir>
```


## Canonical math spine and paper typing

The [math spine contract](../omega_engine_atlas/_kits/math_spine_specification.md) separates paper, edition, format, expression, occurrence, claim, and review identities. Use `python -m anomalon.omega_engine.research_papers.use_cases.paper_spine --help` for checked builds and external document inventory; `review-summary --help` describes content-bound review summaries. The [October 16 review](docs/republication_typing_review_2026-10-16.md) records implemented boundaries and outstanding semantic extraction work.
