# 019_oeops: Operations Estate, CI/CD Verification & Skill Operad Engine Master Index

**AuthorityEffect:** None.  
**Domain Location:** [`omega_engine_education/documentation/019_oeops/`](.)  
**Governing Rule:** [`.agents/rules/architecture/rl_clean_architecture_and_subsystem_governance.md`](https://github.com/dbccpage/anomalon/blob/911abc92053ac42f639c68cc75e489e8070a87d1/.agents/rules/architecture/rl_clean_architecture_and_subsystem_governance.md)  
**Primary Hub:** [`README.md`](README.md)  

---

## 1. System Topology & Architectural Invariants

The Omega Engine forms the sovereign discrete computational core of the ecosystem. It is organized under strict Clean Architecture boundaries with inward-only dependencies:

```text
[ Presentation / Frontend ] -> [ Use Cases / Operations ] -> [ Domain Core ] <- [ Infrastructure Ports ]
```

### Core Invariants:
1. **Sovereign Rust Math Delegation:** All compute-heavy combinatorial search, exact rational calculations, and matrix contractions reside in native Rust crates under `omega_engine/crates_rs/`.
2. **Exact Rational Arithmetic Firewall:** Floating-point approximations are forbidden in core mathematical certificates. Calculations utilize arbitrary-precision rationals (`Rational64` / `BigRational`) with zero duality gap tolerance ($\epsilon = 0$).
3. **Pure Idempotent Projectors:** Oblique and orthogonal projection operators satisfy the strict algebraic endomorphism property $P(P(x)) = P(x)$.
4. **Railway-Oriented Programming (ROP):** Fallible operations return explicit typed `Result<Success, TypedRefusal>` structures, eliminating swallowed exceptions or implicit silent failures.

---

## 2. Estate Architecture & Subsystem Modules

The Omega Engine estate is partitioned into 17 bounded context modules:

- [`omega_engine/`](omega_engine/README.md): Core Native Rust Crates (`crates_rs/`), kernel types, and exact rational solvers.
- [`omega_engine_atlas/`](omega_engine_atlas/README.md): CODA Research Atlas (`coda_atlas/`), EADC decimal addressing, Lake modules, and notebooks.
- [`omega_engine_cognitive_operations/`](omega_engine_cognitive_operations/README.md): Epistemic cognitive operations, deliberation loops, and outwire proposed skills pipelines.
- [`omega_engine_education/`](omega_engine_education/README.md): Curricular documentation hub, player handbooks, normal forms, and pedagogy.
- [`omega_engine_epistemic_immune_system/`](omega_engine_epistemic_immune_system/README.md): Threat elimination, anti-morphism contracts, and antibody generation.
- [`omega_engine_governance/`](omega_engine_governance/README.md): Architecture governance, Clean Architecture inward-flow fences, and Nomos contracts.
- [`omega_engine_governance/`](omega_engine_governance/README.md): Anomalon government councils, 10 Prime Directives (`PRIME_00` to `PRIME_09`), and rosetta mappings.
- [`omega_engine_woland/`](omega_engine_woland/README.md): Pure generic runtime kernel firewalled from character lore and dialectic branching.
- [`omega_engine_operating_system/`](omega_engine_operating_system/README.md): Virtual OS (OEOS), process scheduler, memory virtualization, and sandboxed execution.
- [`omega_engine_operations/`](omega_engine_operations/README.md): Operations bounded context root, local CI/CD verification, evidence receipts, and skill operad.
- [`omega_engine_product_planning_office/`](omega_engine_product_planning_office/README.md): Product planning office, domain epics (`oeeis/`, `oesymgam/`, `oewas/`, etc.), and specs.
- [`omega_engine_projects/`](omega_engine_projects/README.md): Specialized research projects estate (`finite_qm/`, `fsp/`, `rsi/`, `mub6/`, `ms_majorana/`).
- [`omega_engine_providers/`](omega_engine_providers/README.md): Provider-neutral completion adapters, strict credential boundaries, and token budgets.
- [`omega_engine_research_papers/`](omega_engine_research_papers/README.md): Preprints packaging purity, two-tier checksum manifests (`SHA256SUMS`), and deposit envelopes.
- [`omega_engine_pfp/`](omega_engine_pfp/README.md): Symbol Game Python integration facade, packet serialization, FFI bridges, and regimes.
- [`omega_engine_woland/`](omega_engine_woland/README.md): Woland Retinue Swarm, Act I–VII dialectic bouts, elenchus, and StructureBench rendering.
- [`omega_engine_operads/`](https://github.com/dbccpage/anomalon/tree/911abc92053ac42f639c68cc75e489e8070a87d1/omega_engine_operads): successor of the retired Workflows, Agents, Skills (WAS) package: 10-colour operadic routing and capability catalogs.

---

## 3. Curriculum Tracks & Concept Lessons

- [`curriculum/README.md`](curriculum/README.md): Master curriculum overview and laboratory syllabus.
- [`curriculum/concepts/lesson_01_core_engine_subsystems_and_topology.md`](curriculum/concepts/lesson_01_core_engine_subsystems_and_topology.md): Engine topology and domain boundaries.
- [`curriculum/concepts/lesson_03_railway_oriented_result_handling.md`](curriculum/concepts/lesson_03_railway_oriented_result_handling.md): Two-track ROP pipeline and typed refusals.
- [`curriculum/concepts/lesson_04_discrete_state_invariants_and_auditability.md`](curriculum/concepts/lesson_04_discrete_state_invariants_and_auditability.md): Idempotence, receipt generation, and cryptographic hashing.

---

## 4. Claim Hygiene Summary

1. **What it supports:** Structural index and navigational routing across all 17 Omega Engine estate subsystems.
2. **What it does not support:** Does not claim that high-level subsystem partitioning ensures correct execution without targeted local tests.
3. **Narrowest defensible claim:** The Omega Engine documentation provides a clean, inward-dependency taxonomy linking Python orchestrators to sovereign Rust crates.
4. **Next test needed:** Targeted execution of subsystem test suites across `omega_engine_operations/tests/`.
