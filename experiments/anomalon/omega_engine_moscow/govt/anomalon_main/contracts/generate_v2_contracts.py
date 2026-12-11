"""Universal Contract Generator for Omega Engine Governance (omega.contract.v2).

Generates canonical YAML contracts for the live vaults:
- contracts_base/
- contract_governance/
- contracts_oe/
- contracts_oeos/

This generator does not recreate contracts_packets/, contracts_prompts/,
or contracts_system/. Those directories are not operational corpus roots.

The descriptor defaults claim nothing that has not been shown: the evidence
ceiling is `ShapeOnly`, `runtime_enforcement` is false, and no fitness test or
Lean file is named. A contract that has real evidence, an enforcing runtime, a
test or a Lean module passes it explicitly.

AuthorityEffect: None.
"""

from __future__ import annotations

import json
from pathlib import Path
from typing import Any

ROOT = Path(__file__).resolve().parent

BASE_DIR = ROOT / "contracts_base"
GOV_DIR = ROOT / "contract_governance"
CRATES_DIR = ROOT / "contracts_oe"
OS_DIR = ROOT / "contracts_oeos"


def _format_yaml_contract(
    *,
    contract_id: str,
    title: str,
    kind: str,
    layer: str,
    role: str,
    evidence_ceiling: str = "ShapeOnly",
    runtime_enforcement: bool = False,
    clean_arch_layer: str = "domain",
    council_owner: str = "L3_logos_techne",
    doctrine_summary: str,
    invariants: list[str],
    non_roles: list[str] | None = None,
    carrier_type: str = "None",
    operations: list[dict[str, Any]] | None = None,
    ports: dict[str, str] | None = None,
    fitness_test: str | None = None,
    lean4_file: str | None = None,
) -> str:
    """Render a canonical omega.contract.v2 YAML string."""
    non_roles_list = non_roles or ["authority_source", "promotion_granter", "implicit_coercion"]
    ops_list = operations or []
    ports_dict = ports or {
        "input_packet": "urn:omega:packet:work_packet:v1.0.0",
        "output_packet": "urn:omega:packet:swarm_run_receipt:v1.0.0",
        "error_type": "Refusal",
    }

    lines = [
        "# =============================================================================",
        "# OMEGA ENGINE CANONICAL SYSTEM CONTRACT",
        "# Schema Version: omega.contract.v2",
        "# AuthorityEffect: None",
        "# =============================================================================",
        "schema_version: omega.contract.v2",
        f"contract_id: {json.dumps(contract_id)}",
        f"title: {json.dumps(title)}",
        f"kind: {json.dumps(kind)}",
        f"layer: {json.dumps(layer)}",
        f"role: {json.dumps(role)}",
        "status: active",
        f"council_owner: {json.dumps(council_owner)}",
        "",
        "descriptor:",
        "  authority_effect: None",
        f"  evidence_ceiling: {evidence_ceiling}",
        f"  runtime_enforcement: {json.dumps(runtime_enforcement)}",
        f"  clean_architecture_layer: {clean_arch_layer}",
        "  dependencies:",
        "    contracts: []",
        "    lean4_theorems: []",
        "  terminals:",
        "    may_emit: []",
        "    may_support: []",
        "  refusals:",
        '    may_emit: ["REFUSAL_INVALID_ARGUMENTS", "REFUSAL_GATE_FAILED", "REFUSAL_INVARIANT_BREACH"]',
        "",
        "doctrine:",
        f"  summary: >-\n    {doctrine_summary.strip()}",
        "  invariants:",
    ]
    for inv in invariants:
        lines.append(f"    - {json.dumps(inv)}")

    lines.append("  non_roles:")
    for nr in non_roles_list:
        lines.append(f"    - {json.dumps(nr)}")

    lines.extend([
        "  required_negative_capabilities:",
        "    - no_self_certification",
        "    - no_implicit_authority_upgrade",
        "    - no_undeclared_state_transition",
        "",
        "specification:",
        "  algebraic_structure:",
        f"    carrier_type: {json.dumps(carrier_type)}",
        "    operations:",
    ])
    if ops_list:
        for op in ops_list:
            lines.append(f"      - name: {json.dumps(op['name'])}")
            lines.append(f"        signature: {json.dumps(op['signature'])}")
            lines.append("        laws:")
            for law in op.get("laws", []):
                lines.append(f"          - {json.dumps(law)}")
    else:
        lines.append("      []")

    lines.extend([
        "  ports:",
        f"    input_packet: {json.dumps(ports_dict.get('input_packet', ''))}",
        f"    output_packet: {json.dumps(ports_dict.get('output_packet', ''))}",
        f"    error_type: {json.dumps(ports_dict.get('error_type', 'Refusal'))}",
        "  verification:",
        f"    fitness_test: {json.dumps(fitness_test)}",
        f"    lean4_file: {json.dumps(lean4_file)}",
        "",
    ])

    return "\n".join(lines)


def generate_all_contracts() -> list[Path]:
    """Emit all canonical contracts to their target directories."""
    created_files: list[Path] = []

    for d in [BASE_DIR, GOV_DIR, CRATES_DIR, OS_DIR]:
        d.mkdir(parents=True, exist_ok=True)

    # 1. Base Contracts
    base_contracts = [
        {
            "id": "urn:omega:constitution:base_contract:v2.0.0",
            "file": BASE_DIR / "base_contract.contract.yaml",
            "title": "Abstract Nominal Base Contract",
            "kind": "constitution_contract",
            "layer": "00_constitution",
            "role": "Constitution",
            "summary": "Root nominal base for all contracts across the Omega Engine. Enforces fail-closed posture, AuthorityEffect None floor, and exact replay identity.",
            "invariants": [
                "AuthorityEffect is strictly None across all execution paths.",
                "Inheritance shares constraints; it never transfers evidence, truth, or promotion authority.",
            ],
            "carrier_type": "BaseCarrier",
        },
        {
            "id": "urn:omega:constitution:base_constitution_contract:v2.0.0",
            "file": BASE_DIR / "base_constitution_contract.contract.yaml",
            "title": "Base Constitution Contract",
            "kind": "constitution_contract",
            "layer": "00_constitution",
            "role": "Constitution",
            "summary": "Constitutional foundation binding the 10 Prime Directives (PRIME_00 to PRIME_09) to all swarm operations.",
            "invariants": [
                "PRIME_00 through PRIME_09 are immutable and sovereign.",
                "Blackrod active interceptor retains orthogonal veto authority over council actions.",
            ],
            "carrier_type": "ConstitutionCarrier",
        },
        {
            "id": "urn:omega:constitution:base_math_contract:v2.0.0",
            "file": BASE_DIR / "base_math_contract.contract.yaml",
            "title": "Base Mathematical Kernel Contract",
            "kind": "math_contract",
            "layer": "00_constitution",
            "role": "MathematicalKernel",
            "summary": "Foundational nominal contract for all algebraic, categorical, and quantum mathematical kernels.",
            "invariants": [
                "Pure mathematical kernels have zero host I/O and zero side-effects.",
                "All operations must satisfy declared algebraic identities and type conservation.",
            ],
            "carrier_type": "MathCarrier",
        },
        {
            "id": "urn:omega:constitution:base_os_contract:v2.0.0",
            "file": BASE_DIR / "base_os_contract.contract.yaml",
            "title": "Base Operating System Facility Contract",
            "kind": "os_contract",
            "layer": "00_constitution",
            "role": "OperatingSystemKernel",
            "summary": "Foundational contract for OS facilities including CAS storage, task scheduling, memory management, and IPC.",
            "invariants": [
                "All blob mutations are content-addressed and tamper-evident via SHA-256 digests.",
                "Memory allocations must enforce byte-level budgets with zero leakage.",
            ],
            "carrier_type": "OsCarrier",
        },
        {
            "id": "urn:omega:constitution:base_swarm_contract:v2.0.0",
            "file": BASE_DIR / "base_swarm_contract.contract.yaml",
            "title": "Base Swarm Runtime Contract",
            "kind": "swarm_contract",
            "layer": "00_constitution",
            "role": "SwarmEngine",
            "summary": "Foundational contract for multi-agent swarm scheduling, turn execution, and sink protocols.",
            "invariants": [
                "Base swarm runtime is purely generic and free of character lore or domain dialectics.",
                "Run execution emits exactly 4 canonical output files to isolated run folders.",
            ],
            "carrier_type": "SwarmCarrier",
        },
        {
            "id": "urn:omega:constitution:base_packet_contract:v2.0.0",
            "file": BASE_DIR / "base_packet_contract.contract.yaml",
            "title": "Base Transmission Packet Contract",
            "kind": "packet_contract",
            "layer": "00_constitution",
            "role": "PacketSpecification",
            "summary": "Foundational contract for transmission envelopes, packets, and audit receipts.",
            "invariants": [
                "Packet structures must be immutable Value Objects with exact-type equality.",
                "All serialization must follow deterministic UTF-8 byte ordering.",
            ],
            "carrier_type": "PacketCarrier",
        },
        {
            "id": "urn:omega:constitution:base_evidence_contract:v2.0.0",
            "file": BASE_DIR / "base_evidence_contract.contract.yaml",
            "title": "Base Evidence & Audit Contract",
            "kind": "evidence_contract",
            "layer": "00_constitution",
            "role": "AnalysisUnit",
            "summary": "Foundational contract for cryptographic receipts, dual witness certificates, and trace records.",
            "invariants": [
                "Evidence records must reference verified CAS content digests.",
                "Self-certification is strictly prohibited.",
            ],
            "carrier_type": "EvidenceCarrier",
        },
    ]

    for item in base_contracts:
        content = _format_yaml_contract(
            contract_id=item["id"],
            title=item["title"],
            kind=item["kind"],
            layer=item["layer"],
            role=item["role"],
            doctrine_summary=item["summary"],
            invariants=item["invariants"],
            carrier_type=item["carrier_type"],
        )
        item["file"].write_text(content, encoding="utf-8", newline="\n")
        created_files.append(item["file"])

    # 2. Governance Policy Contracts
    gov_policies = [
        {
            "id": "urn:omega:governance:clean_arch_boundary:v2.0.0",
            "file": GOV_DIR / "clean_arch_boundary.contract.yaml",
            "title": "Clean Architecture Inward Dependency Boundary Policy",
            "summary": "Mandates strict inward dependencies: domain has zero outer imports; use cases depend only on domain.",
            "invariants": [
                "Domain packages must never import from use_cases, infrastructure, controllers, or entrypoints.",
                "Use case handlers depend strictly on domain entities and inward port protocols.",
            ],
        },
        {
            "id": "urn:omega:governance:value_object_equality:v2.0.0",
            "file": GOV_DIR / "value_object_equality.contract.yaml",
            "title": "Value Object Exact-Type Equality Guard Policy",
            "summary": "Enforces that strongly-typed Value Objects implement exact-type equality and type hashing, strictly rejecting duck-typing.",
            "invariants": [
                "All Value Objects assert type(self) is type(other) in __eq__.",
                "Hash computation must include the type token: hash((type(self), values...)).",
            ],
        },
        {
            "id": "urn:omega:governance:parity_seam_isolation:v2.0.0",
            "file": GOV_DIR / "parity_seam_isolation.contract.yaml",
            "title": "Parity Seam & FFI Isolation Policy",
            "summary": "Prohibits self-assignment copy parity tautologies and isolates native FFI branches into dedicated ffi.py modules.",
            "invariants": [
                "Parity comparisons must execute independent reference implementations.",
                "FFI seams must be isolated and never scattered through production kernels.",
            ],
        },
        {
            "id": "urn:omega:governance:swarm_decoupling:v2.0.0",
            "file": GOV_DIR / "swarm_decoupling.contract.yaml",
            "title": "Generic Base Swarm Runtime Decoupling Policy",
            "summary": "Enforces that omega_engine_woland.stage remains pure generic execution, while specific swarms reside in isolated packages.",
            "invariants": [
                "omega_engine_woland.stage must never contain character lore or domain dialectics.",
                "Swarm execution emits exactly 4 canonical output files to _intelligence/<swarm>/runs/<task_key>/.",
            ],
        },
        {
            "id": "urn:omega:governance:deep_module_consolidation:v2.0.0",
            "file": GOV_DIR / "deep_module_consolidation.contract.yaml",
            "title": "Deep Module Skill Consolidation Policy",
            "summary": "Prohibits fragmented single-rule micro-skills; consolidates domain invariants into deep authoritative parent skills.",
            "invariants": [
                "Single-rule micro-skills (goo-*) are prohibited.",
                "Skills exceeding the 300-line budget must factor catalogs into references/*.md sub-documents.",
            ],
        },
        {
            "id": "urn:omega:governance:claim_hygiene:v2.0.0",
            "file": GOV_DIR / "claim_hygiene.contract.yaml",
            "title": "Claim Discipline & Anti-Hype Policy",
            "summary": "Prohibits hype verbs, speculative theorems, and ungrounded claims; enforces mandatory 4-point claim summaries.",
            "invariants": [
                "Hype verbs ('proves', 'guarantees', 'flawless') are prohibited without formal mathematical evidence.",
                "Artifact summaries must include what it supports, what it does not support, narrowest defensible claim, and next test.",
            ],
        },
    ]

    for item in gov_policies:
        content = _format_yaml_contract(
            contract_id=item["id"],
            title=item["title"],
            kind="policy_contract",
            layer="00_constitution",
            role="Policy",
            council_owner="L3_logos_nomos",
            doctrine_summary=item["summary"],
            invariants=item["invariants"],
            carrier_type="PolicyCarrier",
        )
        item["file"].write_text(content, encoding="utf-8", newline="\n")
        created_files.append(item["file"])

    # 5. Math & Crates Contracts
    math_crates = [
        # Linear & Multilinear Algebra
        ("scalar", "Pure 1D Field Scalar", "math_contract", "Field scalar S in R or C with bounded arithmetic, exact equality, and zero-division refusal.", ["Zero-division must produce Err(Refusal).", "Addition and multiplication are commutative and associative."]),
        ("vector", "Vector Space Element", "math_contract", "Vector space element v in V supporting exact inner products, norms, and vector addition.", ["Vector addition is commutative and associative.", "Norm satisfies triangle inequality: ||u+v|| <= ||u|| + ||v||."]),
        ("matrix", "Linear Operator Matrix", "math_contract", "Matrix operator M: V -> W with associative multiplication, exact transposition, and spectral decomposition.", ["Matrix multiplication is associative: (AB)C = A(BC).", "Transpose satisfies (AB)^T = B^T A^T."]),
        ("tensor", "Multilinear Tensor", "math_contract", "Multilinear map T in V1 (x) ... (x) Vk with Einstein summation and contraction consistency.", ["Contraction preserves multilinear symmetry.", "Tensor rank is invariant under coordinate change."]),
        ("quaternion", "Quaternion Division Ring", "math_contract", "Non-commutative division ring H with unit norm qq* = 1 for SO(3) spatial rotations.", ["Multiplication is non-commutative but associative.", "Unit quaternions form a double cover of SO(3)."]),
        # Abstract Algebra & Category Theory
        ("group", "Abstract Algebraic Group", "math_contract", "Group (G, *) with identity element, unique inverses, and associative operation.", ["Identity axiom: e * g = g * e = g.", "Inverse axiom: g * g^-1 = g^-1 * g = e."]),
        ("ring_and_field", "Rings and Galois Fields", "math_contract", "Algebraic ring with additive abelian group and distributive multiplication; Galois fields GF(p^k).", ["Multiplication distributes over addition: a(b+c) = ab + ac.", "Field non-zero elements form an abelian multiplicative group."]),
        ("lie_algebra", "Lie Algebra", "math_contract", "Lie algebra with antisymmetric Lie bracket [X, Y] satisfying the Jacobi identity.", ["Antisymmetry: [X, Y] = -[Y, X].", "Jacobi identity: [X,[Y,Z]] + [Y,[Z,X]] + [Z,[X,Y]] = 0."]),
        ("clifford_algebra", "Clifford Geometric Algebra", "math_contract", "Geometric algebra Cl(V, Q) with v^2 = Q(v) and Dirac gamma matrix representation.", ["Clifford product satisfies uv + vu = 2<u, v>.", "Spanned by graded multivectors from scalars to pseudoscalars."]),
        ("category", "Mathematical Category", "math_contract", "Category with objects, morphisms, identity morphisms, and associative composition.", ["Identity morphism: f o id_A = id_B o f = f.", "Associativity: (h o g) o f = h o (g o f)."]),
        ("functor", "Category Functor", "math_contract", "Structure-preserving mapping between categories preserving composition and identity.", ["Functor preserves identity: F(id_A) = id_F(A).", "Functor preserves composition: F(g o f) = F(g) o F(f)."]),
        ("sheaf", "Topological Sheaf", "math_contract", "Sheaf with locality and gluing axioms over open topological covers.", ["Locality axiom: compatible sections agreeing on intersections are identical.", "Gluing axiom: matching local sections glue into a unique global section."]),
        ("topos", "Grothendieck Topos", "math_contract", "Category with finite limits, power objects, and subobject classifier Omega.", ["Topos is Cartesian closed with all finite limits.", "Subobject classifier Omega represents monic subobjects."]),
        ("homotopy_type_theory", "Homotopy Type Theory", "math_contract", "HoTT kernel treating identity types as paths and univalence (A ~= B) ~= (A = B).", ["Univalence axiom holds: equivalence of types is equivalent to identity.", "Higher inductive types model topological spaces up to homotopy."]),
        # Operators, Obstructions & Quantum Physics
        ("carrier", "State Carrier", "math_contract", "Immutable state carrier C with canonical byte representation and CAS digest.", ["Carrier state is immutable and content-addressed.", "Transformations are pure endomorphisms or morphisms."]),
        ("obstruction", "Homological Obstruction Cocycle", "math_contract", "Non-trivial obstruction cocycle omega in H^k(X; G) representing projection barriers.", ["Obstruction cocycles satisfy d(omega) = 0.", "Exact coboundaries evaluate to zero obstruction mass."]),
        ("residual", "Directional Residual Difference", "math_contract", "Residual difference R = x - P(x) capturing symmetry break mass.", ["Residual evaluates to zero if and only if state lies in invariant subspace.", "Residual mass drop measures candidate optimization progress."]),
        ("projector", "Deterministic Idempotent Projector", "math_contract", "Pure deterministic endomorphism P: C -> C satisfying idempotence P(P(x)) = P(x).", ["Idempotence: P(P(x)) = P(x) for all x in C.", "Projectors are stateless and compute zero functionals."]),
        ("discrete_deformation_algebra", "Discrete Deformation Calculus", "math_contract", "DDC transformation letters (C -> T) and deterministic step validation.", ["DDC transitions must form a valid acyclic trajectory DAG.", "Every step must record input, output, and witness hashes."]),
        ("dual_witness_solver", "Dual Witness Gauge Solver", "math_contract", "Primal-dual L1 gauge solver with exact rational certificates ||W||_inf <= 1.", ["Dual witness certificate W satisfies <W, X> = 0 for all tangent vectors.", "Duality gap certified within declared rational tolerance epsilon."]),
        ("quantum_state_vector", "Pure Quantum State Vector", "math_contract", "Normalized state vector |psi> in complex Hilbert space with unitary evolution.", ["Normalization: <psi|psi> = 1.", "Unitary time evolution preserves state vector norm."]),
        ("quantum_density_matrix", "Quantum Density Matrix", "math_contract", "Mixed quantum state density operator rho = rho^dagger, Tr(rho) = 1, rho >= 0.", ["Density matrix is self-adjoint: rho = rho^dagger.", "Unit trace: Tr(rho) = 1.", "Positive semi-definite: all eigenvalues lambda_i >= 0."]),
        ("hamiltonian", "Hermitian Hamiltonian Energy Generator", "math_contract", "Self-adjoint Hamiltonian operator H = H^dagger generating unitary dynamics.", ["Hamiltonian is self-adjoint: H = H^dagger.", "Time evolution operator U(t) = exp(-iHt/hbar) is unitary."]),
        ("majorana_operator", "Majorana Fermionic Operator", "math_contract", "Self-adjoint fermionic mode gamma_i = gamma_i^dagger with Clifford anticommutation.", ["Self-adjoint: gamma_i = gamma_i^dagger.", "Clifford anticommutation: {gamma_i, gamma_j} = 2 delta_ij."]),
        ("quantum_engine", "State-Based Evaluator Quantum Engine", "math_contract", "SBE density matrix evaluation, trace-norm projection, and entropy diagnostics.", ["Density matrix metrics are computed deterministically.", "SBE diagnostics do not constitute mathematical proof or authority."]),
        # Engine Infrastructure & Patterns
        ("engine", "Core Engine Orchestrator", "execution_contract", "Core execution orchestrator coordinating pipelines, schedulers, and adapters.", ["Orchestrator enforces ROP Result return discipline.", "Execution carries AuthorityEffect: None."]),
        ("pipeline", "Monadic Transformation Pipeline", "execution_contract", "Multi-stage ROP pipeline executing sequential monadic transformations.", ["Pipeline short-circuits on first Err(Refusal).", "All intermediate states are immutable."]),
        ("trace", "Universal Execution Trace", "evidence_contract", "Collector recording execution steps, telemetry, and diagnostic frames.", ["Trace records are append-only.", "Frame timestamps do not compromise deterministic test replay."]),
        ("narrative", "Universal Narrative Generator", "evidence_contract", "Novella renderer converting execution traces into structured Markdown scripts.", ["Narrative script must accurately mirror machine-readable ledger events.", "Dialogue must be formatted with Markdown headings and character personas."]),
        ("replay", "Deterministic Session Replay", "execution_contract", "Deterministic execution replayer verifying trajectory DAG parity.", ["Replay of identical inputs must produce bit-for-bit identical receipts.", "Zero non-deterministic random state in replayed trajectories."]),
        ("evaluator", "State-Based Evaluator Epoch", "evidence_contract", "Evaluator epoch scoring candidate proposals against formal acceptance bounds.", ["Evaluator scores are diagnostic metrics.", "Evaluator epoch ID must be cryptographically bound to run key."]),
        ("functional", "Functional Evaluation Triad", "math_contract", "Pure functional evaluation triad computing Phi_1, Xi, and Gamma_2 metrics.", ["Phi_1 measures structural information density.", "Xi measures topological flux; Gamma_2 measures second-order variance."]),
        ("type", "Pure Type Domain Kernel", "math_contract", "Pure noun-shaped immutable data structures kernel.", ["Type kernel contains zero behavioral methods or side-effects.", "All types are immutable Value Objects."]),
        ("base_type", "Base Value Object Type", "math_contract", "Base strongly-typed Value Object providing exact-type equality invariants.", ["Base type asserts exact-type equality across all child instances.", "Primitive comparisons are strictly rejected."]),
        ("state", "Immutable State Vector", "math_contract", "Immutable state vector representing a snapshot of execution carrier state.", ["State vector is content-addressed and immutable.", "State transitions create new state vectors without in-place mutation."]),
        ("witness", "Mathematical Dual Witness Certificate", "evidence_contract", "Dual witness certificate verifying exact optimality bounds.", ["Dual witness certificate contains rational witness coordinates.", "Verification is verifiable in polynomial time."]),
        ("terminalizer", "Terminal Decision Boundary", "execution_contract", "Terminalizer evaluating candidate disposition and epoch finality.", ["Terminal verdicts are closed enums (SELECT, HOLD, COMPOSTED).", "Terminalizer cannot grant promotion authority."]),
        ("solver", "Abstract Mathematical Solver Trait", "execution_contract", "Generic mathematical solver trait OmegaSolver<Input, Output, Cert>.", ["Solvers return Result<Output, Refusal> with companion Cert.", "Solver execution is deterministic."]),
        ("search", "Discrete State Space Search Generator", "execution_contract", "State space explorer generating candidate search trajectories.", ["Search space exploration respects step budget limits.", "Duplicate state visits are pruned via CAS digest index."]),
        ("adapter", "Infrastructure Port Adapter", "host_contract", "Infrastructure adapter bridging domain ports to external stores and drivers.", ["Adapters implement domain port protocols.", "Exceptions are converted to Refusal errors at adapter boundary."]),
        ("port", "Domain Abstract Port Interface", "constitution_contract", "Abstract protocol interface declared in domain or use cases layer.", ["Ports define pure abstract signatures.", "Ports contain zero implementation details."]),
        ("repository", "Domain Entity Repository Port", "constitution_contract", "Repository interface providing atomic aggregate loading and persistence.", ["Repositories load and save whole Aggregate Roots.", "Queries return immutable domain entities."]),
        ("controller", "Presentation Use Case Controller", "host_contract", "Controller mapping presentation inputs to use case command execution.", ["Controllers validate request schemas at boundary.", "Controllers map Result responses to presentation view models."]),
        ("dbcontext", "Persistence Unit of Work Context", "host_contract", "Unit of Work context managing atomic database transactions and event outbox.", ["Mutations commit atomically with outbox events.", "Rollback restores clean pre-transaction state."]),
        ("certificate", "Cryptographic Verification Certificate", "evidence_contract", "Cryptographic certificate attesting to invariant or test verification.", ["Certificates include SHA-256 evidence digests.", "Certificates carry AuthorityEffect: None."]),
        ("kind", "Domain Entity Kind Taxonomy", "constitution_contract", "Closed enumeration taxonomy classifying all domain entity kinds.", ["Entity kinds are closed enums.", "Type reflection validates kind conformance."]),
        ("trait", "Protocol & Trait Specification", "constitution_contract", "Abstract behavioral contract specification for traits and protocols.", ["Traits specify method signatures and algebraic laws.", "Trait implementations must satisfy all declared laws."]),
        ("diagnostic", "Structural Diagnostic Analysis", "evidence_contract", "Diagnostic analyzer assessing structural integrity and defect patterns.", ["Diagnostics provide non-authoritative findings.", "Diagnostic reports cite exact file paths and line numbers."]),
        ("measurement", "Physical & Statistical Measurement", "math_contract", "Measurement structure capturing scalar values, units, and uncertainty bounds.", ["Measurements record physical unit dimensions.", "Uncertainty bounds propagate according to standard error laws."]),
        ("observer", "Observer Reference Frame", "math_contract", "Observer reference frame specifying coordinate basis and gauge transformation.", ["Observer transformations form a valid symmetry group.", "Observables transform tensorially under observer change."]),
        ("observation", "Discrete Observed Event", "evidence_contract", "Discrete observation record capturing measurement outcome and timestamp.", ["Observations are immutable once recorded.", "Observation records link to observing actor ID."]),
        ("observable", "Self-Adjoint Observable Operator", "math_contract", "Self-adjoint operator O = O^dagger whose eigenvalues represent measurable quantities.", ["Observable operator is self-adjoint: O = O^dagger.", "Expectation values <O> are strictly real numbers."]),
        ("phi", "Phi_1 Structural Information Functional", "math_contract", "Phi_1 functional measuring structural information density and complexity.", ["Phi_1 is non-negative: Phi_1 >= 0.", "Phi_1 is invariant under coordinate permutation."]),
        ("xi", "Xi Topological Curvature Functional", "math_contract", "Xi functional measuring topological curvature and coboundary flux.", ["Xi measures deviation from topological flatness.", "Xi evaluates to zero on exact coboundaries."]),
        ("gamma2", "Gamma_2 Second-Order Differential Variance", "math_contract", "Gamma_2 functional measuring second-order variance and stability curvature.", ["Gamma_2 evaluates Hessian spectral radius.", "Gamma_2 > 0 indicates convex stability."]),
    ]

    for item in math_crates:
        name, title, kind = item[0], item[1], item[2]
        summary, invariants = item[3], item[4]
        f = CRATES_DIR / f"{name}.contract.yaml"
        content = _format_yaml_contract(
            contract_id=f"urn:omega:crate:{name}:v2.0.0",
            title=title,
            kind=kind,
            layer="10_math_crates",
            role="MathematicalKernel" if "math" in kind else "Kernel",
            doctrine_summary=summary,
            invariants=invariants,
            carrier_type=f"{name.title().replace('_', '')}Carrier",
        )
        f.write_text(content, encoding="utf-8", newline="\n")
        created_files.append(f)

    # 6. Operating System Contracts
    os_services = [
        ("cas_storage", "Content-Addressable Storage (CAS)", "Immutable blob storage indexed by SHA-256 content hashes with atomic write and verification.", ["Blobs are indexed strictly by SHA-256 digest.", "Duplicate writes are idempotent and return existing digest."]),
        ("task_scheduler", "Deterministic 8-Stage Waist Task Scheduler", "Deterministic task scheduler orchestrating 8-stage waist execution with step-level budget limits.", ["Execution order is deterministic and reproducible.", "Tasks exceeding budget limit are halted with Refusal."]),
        ("event_bus", "In-Memory Event Bus & Message Dispatcher", "In-memory pub/sub message dispatcher with backpressure, ring buffering, and zero dropped events.", ["Event dispatching preserves publication order.", "Subscribers execute asynchronously without blocking publisher."]),
        ("process_lifecycle", "Process Lifecycle & State Machine", "Process lifecycle manager enforcing valid transitions (INIT -> RUN -> HALT -> COMPOST).", ["Invalid state transitions are rejected with Refusal.", "Halted processes clean up all allocated child resources."]),
        ("memory_buffer_cache", "Memory Buffer Cache & Ring Allocator", "Ring-buffer memory allocator tracking byte-level budgets with zero leak guarantees.", ["Allocations enforce maximum byte quota limits.", "Released buffers are zeroed and recycled."]),
        ("sandbox_security", "Process Containment & Security Sandbox", "Process containment sandbox isolating subprocess execution, filesystem access, and network I/O.", ["Subprocesses execute in restricted sandbox namespaces.", "Unauthorized filesystem or network calls are blocked."]),
        ("ipc_channel", "Typed IPC Socket & Channel Protocol", "Typed inter-process communication socket protocol with exact packet envelope verification.", ["IPC messages must match declared packet contracts.", "Corrupted or uncontracted payloads are dropped."]),
        ("rest_api", "REST API Gateway Gateway Specification", "REST API gateway contract specifying standard HTTP semantics, status codes, and error payloads.", ["Endpoints return standard JSON Problem Details on error.", "All modifying actions require idempotent command headers."]),
        ("rest_verb_get", "REST HTTP GET Query Protocol", "HTTP GET protocol specification for safe, idempotent, side-effect-free resource queries.", ["GET requests are strictly side-effect-free.", "Responses may be cached via ETag content digests."]),
        ("rest_verb_post", "REST HTTP POST Command Protocol", "HTTP POST protocol specification for state-mutating commands returning Result receipts.", ["POST requests execute mutating commands.", "Successful execution returns 201 Created or 200 OK with receipt."]),
        ("rest_verb_put", "REST HTTP PUT Replacement Protocol", "HTTP PUT protocol specification for idempotent full resource replacement.", ["PUT requests completely replace the target resource.", "Repeated identical PUT requests produce identical state."]),
        ("rest_verb_delete", "REST HTTP DELETE Elimination Protocol", "HTTP DELETE protocol specification for resource elimination and tombstoning.", ["DELETE requests remove or tombstone the target resource.", "Subsequent GET requests return 404 Not Found."]),
        ("rest_verb_patch", "REST HTTP PATCH Partial Modification Protocol", "HTTP PATCH protocol specification for atomic partial resource modifications.", ["PATCH operations apply JSON Patch or merge-patch atomically.", "Partial patch failures roll back without modifying state."]),
    ]

    for name, title, summary, invariants in os_services:
        f = OS_DIR / f"{name}.contract.yaml"
        content = _format_yaml_contract(
            contract_id=f"urn:omega:os:{name}:v2.0.0",
            title=title,
            kind="os_contract",
            layer="20_os_kernel",
            role="OperatingSystemKernel",
            doctrine_summary=summary,
            invariants=invariants,
            carrier_type=f"{name.title().replace('_', '')}Carrier",
        )
        f.write_text(content, encoding="utf-8", newline="\n")
        created_files.append(f)

    return created_files


if __name__ == "__main__":
    files = generate_all_contracts()
    print(f"Generated {len(files)} canonical omega.contract.v2 contracts.")
