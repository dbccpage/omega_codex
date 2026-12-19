"""Finite BQNF-FSIGN certificate checks against host-owned data.

Prose and route names are proposals, never proofs. Positivity is checked on an
explicit real symmetric matrix or a declared finite weight carrier. Theorem
routes check their host-supplied matrix/interaction hypotheses. Cancellation
checks an explicit map over host weights.
"""
from __future__ import annotations

import copy
from dataclasses import dataclass, field
from fractions import Fraction
from typing import Any, Dict, Optional, Tuple


@dataclass(frozen=True)
class CertificateResult:
    valid: bool
    status: str
    reason: str
    condition_checks: Dict[str, bool] = field(default_factory=dict)
    hallucination_detected: bool = False
    details: Dict[str, Any] = field(default_factory=dict)


def rational(value):
    if isinstance(value, bool) or not isinstance(value, (int, float, str, Fraction)):
        raise ValueError("Expected a finite rational number")
    return Fraction(str(value))


def real_symmetric_matrix(value):
    if not isinstance(value, (list, tuple)) or not value:
        raise ValueError("An explicit nonempty matrix is required")
    matrix = tuple(tuple(rational(x) for x in row) for row in value)
    if any(len(row) != len(matrix) for row in matrix):
        raise ValueError("Matrix must be square")
    if any(matrix[i][j] != matrix[j][i] for i in range(len(matrix)) for j in range(len(matrix))):
        raise ValueError("Matrix must be real symmetric")
    return matrix


def refuse(status, reason, checks=None, hallucination=False):
    return CertificateResult(False, status, reason, checks or {}, hallucination)


class BqnfCertificateGate:
    def __init__(self, hamiltonian_type: str, parameters: Optional[Dict[str, Any]] = None):
        self.hamiltonian_type = hamiltonian_type.lower().strip()
        self.parameters = copy.deepcopy(parameters or {})

    def verify_proposal_item(self, move: Dict[str, Any], current_phi1: float = 0.0) -> Tuple[str, bool, str]:
        if not isinstance(move, dict):
            return "MalformedProposal", False, "Proposal item must be a JSON dictionary."
        mt = str(move.get("move_type", "")).upper()
        if mt == "VERIFY_SIGN_FREE":
            result = self.verify_sign_free(move, current_phi1)
            return result.status, result.valid, result.reason
        if mt in ("OPEN_SIGN_OBSTRUCTION", "INVALIDATE"):
            result = self._verify_obstruction(move)
            return result.status, result.valid, result.reason
        if mt == "ASSERT_TERM":
            # This gate has no term registry or carrier-changing authority.
            return "Refused_UnsupportedTermAssertion", False, "Configure terms in host-owned data before verification."
        if mt == "LIFT_REQUEST":
            return "LIFT_REQUEST", True, "Epistemic hold recorded; no carrier change or proof is implied."
        return f"UnknownMoveType:{mt}", False, "Unknown or missing move type."

    def _verify_obstruction(self, move):
        witness = move.get("obstruction_witness", {})
        if not isinstance(witness, dict):
            return refuse("Refused_UnverifiedObstruction", "Expected an explicit obstruction witness.")
        if witness.get("type") == "alternating_site_gauge":
            # Check the supplied odd cycle against host-owned graph edges.
            cycle = witness.get("cycle")
            try:
                bonds = {frozenset(edge) for edge in self.parameters["bonds"]}
                valid = (isinstance(cycle, list) and len(cycle) >= 3 and len(cycle) % 2 == 1
                         and len(set(cycle)) == len(cycle)
                         and all(frozenset((cycle[i], cycle[(i + 1) % len(cycle)])) in bonds
                                 for i in range(len(cycle))))
            except (KeyError, TypeError):
                valid = False
            if valid:
                return CertificateResult(True, "OpenGaugeObstruction",
                    "The declared odd cycle forbids eta_u * eta_v = -1 on every edge. "
                    "This proves only an alternating site gauge obstruction, not a physical sign problem.",
                    {"odd_cycle_in_declared_graph": True})
        if witness.get("type") == "c3_integrated_path_gap":
            required = {"t": 1, "U": 2, "beta": Fraction(1, 4), "mu": 0}
            try:
                valid = self.hamiltonian_type == "c3_triangular" and all(
                    rational(self.parameters[k]) == v for k, v in required.items())
            except (KeyError, ValueError, TypeError, ZeroDivisionError):
                valid = False
            if valid:
                from exact_fock_gap import verify_exact_gap
                result = verify_exact_gap()
                return CertificateResult(True, "OpenSignObstruction",
                    "Verified exclusion of an equal-weight positive integrated hopping sequence "
                    "for the designated C3 path. No statement about regrouped representations.",
                    {"integrated_path_gap": result["gap_certified"]})
        return refuse("Refused_UnverifiedObstruction",
                      "No supported checked obstruction witness. Repulsion or failed verification is not a proof of nonexistence.")

    def verify_sign_free(self, move: Dict[str, Any], current_phi1: float = 0.0) -> CertificateResult:
        if not isinstance(move, dict):
            return refuse("MalformedProposal", "Proposal must be a dictionary.")
        representation = str(move.get("representation", self.parameters.get("representation", "worldline_hopping"))).lower()
        route = str(move.get("route", "")).lower()
        if representation not in {"worldline_hopping", "determinant", "continuous_hs", "determinantal_continuous_hs", "finite_signed"}:
            return refuse("Refused_UnknownRepresentation", "Unsupported representation.")
        if route not in {"", "positivity", "stoquastic", "determinantal_positivity", "determinant_squaring", "exact_cancellation"}:
            return refuse("Refused_UnknownRoute", "Unsupported certificate route.")
        xi = move.get("xi_witness")
        if xi is not None or route == "exact_cancellation":
            if isinstance(xi, dict) and isinstance(xi.get("pairs"), dict) and representation != "finite_signed":
                return refuse("Refused_RepresentationMismatch", "An explicit finite weight table certifies only the finite_signed carrier.")
            return self._verify_involution(xi)
        if route in {"positivity", "stoquastic"} or self.hamiltonian_type in {"stoquastic", "transverse_field_ising", "ising_dimer", "tfim"}:
            if representation not in {"worldline_hopping", "finite_signed"}:
                return refuse("Refused_RepresentationMismatch", "Positivity requires the explicitly checked carrier.")
            try:
                if representation == "finite_signed":
                    weights = self._weights()
                    positive = all(x >= 0 for x in weights.values())
                else:
                    matrix = real_symmetric_matrix(self.parameters.get("hamiltonian_matrix"))
                    positive = all(matrix[i][j] <= 0 for i in range(len(matrix)) for j in range(len(matrix)) if i != j)
            except (ValueError, TypeError, ZeroDivisionError):
                positive = False
            if positive:
                return CertificateResult(True, "Positivity", "Checked nonnegative weights in the declared carrier.", {"positivity": True})
            return refuse("Refused_UnverifiedPositivity", "No explicit host carrier establishes positivity.")
        if representation in {"determinant", "continuous_hs", "determinantal_continuous_hs"}:
            if self.hamiltonian_type not in {"free_fermion", "hubbard", "attractive_hubbard", "repulsive_hubbard", "c3_triangular", "c5_pentagon", "kagome_cluster", "triangular_plaquette"}:
                return refuse("Refused_UnsupportedHamiltonian", "No determinant theorem is registered for this Hamiltonian class.")
            try:
                up = real_symmetric_matrix(self.parameters["h_up"])
                down = real_symmetric_matrix(self.parameters["h_down"])
                interaction = rational(self.parameters["U"])
                balanced = (up == down and rational(self.parameters["mu_up"]) == rational(self.parameters["mu_down"])) if interaction < 0 else False
            except (KeyError, ValueError, TypeError, ZeroDivisionError):
                return refuse("Refused_MissingDeterminantHypotheses", "Supply U and explicit real symmetric spin matrices; attractive squaring also requires equal chemical potentials.")
            if interaction == 0 and representation == "determinant" and route != "determinant_squaring":
                return CertificateResult(True, "DeterminantalPositivity",
                    "U=0 with real symmetric spin matrices satisfies det(I + exp(-beta h)) > 0 for real beta.",
                    {"zero_interaction": True, "hermitian_spin_matrices": True})
            if interaction < 0 and balanced:
                return CertificateResult(True, "DeterminantalPositivity",
                    "Attractive density-channel HS theorem applies: identical real spin matrices and equal chemical potentials give a square of real determinants.",
                    {"attractive_interaction": True, "identical_real_spin_matrices": True, "equal_chemical_potentials": True})
            return refuse("Refused_DeterminantHypotheses", "The selected determinant theorem's hypotheses are not satisfied.")
        return refuse("Refused_AM_FSP_2_NullXi", "No explicit checked certificate for the selected representation.")

    def _weights(self):
        raw = self.parameters.get("configuration_weights")
        if not isinstance(raw, dict) or not raw or any(not isinstance(k, str) or not k for k in raw):
            raise ValueError("Host must supply a nonempty finite configuration_weights map")
        return {k: rational(v) for k, v in raw.items()}

    def _verify_involution(self, xi):
        checks = dict.fromkeys(("involution_law", "fixed_point_free", "sign_reversing", "weight_preserving"), False)
        if not isinstance(xi, dict):
            return refuse("Refused_UnverifiedInvolution_InvalidWitness", "An explicit pairs map is required.", checks)
        mapping = xi.get("mapping")
        if str(mapping).strip().lower() in {"identity", "id", "x->x", "x -> x", "x=x"} or xi.get("type") in {"identity", "trivial_identity"}:
            return refuse("Refused_UnverifiedInvolution_IdentityNotSignReversing", "Identity fixes points and preserves sign; it cannot cancel opposite signs.", checks, True)
        pairs = xi.get("pairs")
        if not isinstance(pairs, dict) or not pairs:
            return refuse("Refused_UnverifiedInvolution_InvalidWitness", "Prose cannot establish the four laws. Supply a nonempty explicit pairs map over host weights.", checks)
        try:
            weights = self._weights()
            covered = set(pairs) <= set(weights) and all(isinstance(y, str) and y in pairs for y in pairs.values())
        except (ValueError, TypeError, ZeroDivisionError):
            covered = False
        if not covered:
            return refuse("Refused_UnverifiedInvolution_Carrier", "Mapping must be closed on host-owned configuration IDs.", checks)
        checks["involution_law"] = all(pairs[pairs[x]] == x for x in pairs)
        checks["fixed_point_free"] = all(pairs[x] != x for x in pairs)
        checks["sign_reversing"] = all(weights[x] * weights[pairs[x]] < 0 for x in pairs)
        checks["weight_preserving"] = all(abs(weights[x]) == abs(weights[pairs[x]]) for x in pairs)
        checks["negative_coverage"] = all(x in pairs for x, weight in weights.items() if weight < 0)
        if not all(checks.values()):
            return refuse("Refused_UnverifiedInvolution_FailedLaws", "Explicit mapping fails: " + ", ".join(k for k, v in checks.items() if not v), checks)
        return CertificateResult(True, "ExactCancellation",
            "Checked all four laws and coverage of every negative host weight; the unpaired residue is nonnegative.", checks)


#!/usr/bin/env python3
"""Demo 1: Signed Graph & Matrix Gauge Certification.

Demonstrates exact $\\mathbb{Z}_2$ diagonal sign-gauge classification and odd-cycle
obstruction detection on both explicit rewrite graphs and symmetric matrices.
"""

from __future__ import annotations

import sys
from fractions import Fraction
from pathlib import Path

_code_dir = Path(__file__).resolve().parent
if str(_code_dir) not in sys.path:
    sys.path.insert(0, str(_code_dir))

if __package__:
    from .genesis_alpha.sign_graph import (
        GaugeWitness,
        OddCycleWitness,
        SignedRewrite,
        matrix_sign_graph,
    )
    from .native_sign_graph import (
        classify_matrix_sign_gauge,
        classify_sign_graph,
        find_binary,
        verify_gauge,
        verify_odd_cycle,
    )
else:
    from genesis_alpha.sign_graph import (
        GaugeWitness,
        OddCycleWitness,
        SignedRewrite,
        matrix_sign_graph,
    )
    from native_sign_graph import (
        classify_matrix_sign_gauge,
        classify_sign_graph,
        find_binary,
        verify_gauge,
        verify_odd_cycle,
    )


def run_demo():
    print("=" * 72)
    print("DEMO 1: SIGNED PRESENTATIONS & EXACT GAUGE CERTIFICATION")
    print("=" * 72)

    bin_path = find_binary()
    print(f"[*] Native Rust Binary: {bin_path if bin_path else 'Not found (using Python fallback)'}")
    print()

    # Case A: Gaugeable Stoquastic Presentation (Tree / Bipartite-like sign pattern)
    print("--- Case A: Gaugeable Presentation (Frustration-Free) ---")
    vertices_a = ("v0", "v1", "v2", "v3")
    edges_a = (
        SignedRewrite("v0", "v1", 1),
        SignedRewrite("v1", "v2", 0),
        SignedRewrite("v2", "v3", 1),
        SignedRewrite("v0", "v3", 0),
    )
    print(f"Vertices: {vertices_a}")
    print(f"Edges: {[(e.source, e.target, 'odd' if e.odd else 'even') for e in edges_a]}")

    witness_a = classify_sign_graph(vertices_a, edges_a)
    print(f"Solver Result: {type(witness_a).__name__}")
    if not isinstance(witness_a, GaugeWitness):
        print(f"[X] Case A expected GaugeWitness, got {type(witness_a).__name__}")
        return False
    print(f"  Gauge Bits: {witness_a.bits}")
    is_valid = verify_gauge(vertices_a, edges_a, witness_a)
    print(f"  Independent Verification: {'PASS (Gauge Validated)' if is_valid else 'FAIL'}")
    if not is_valid:
        print("[X] Case A independent verification failed!")
        return False
    print()

    # Case B: Frustrated Presentation (Odd Cycle Obstruction)
    print("--- Case B: Frustrated Presentation (Odd-Cycle Obstruction) ---")
    vertices_b = ("u0", "u1", "u2")
    edges_b = (
        SignedRewrite("u0", "u1", 1),
        SignedRewrite("u1", "u2", 0),
        SignedRewrite("u2", "u0", 0),
    )
    print(f"Vertices: {vertices_b}")
    print(f"Edges: {[(e.source, e.target, 'odd' if e.odd else 'even') for e in edges_b]}")

    witness_b = classify_sign_graph(vertices_b, edges_b)
    print(f"Solver Result: {type(witness_b).__name__}")
    if not isinstance(witness_b, OddCycleWitness):
        print(f"[X] Case B expected OddCycleWitness, got {type(witness_b).__name__}")
        return False
    print("  Obstruction Cycle Steps:")
    for step in witness_b.steps:
        e_idx, dep, arr = step
        parity = edges_b[e_idx].odd
        print(f"    Edge {e_idx}: {dep} -> {arr} (parity={parity})")
    is_valid = verify_odd_cycle(vertices_b, edges_b, witness_b)
    print(f"  Independent Verification: {'PASS (Odd Cycle Validated)' if is_valid else 'FAIL'}")
    if not is_valid:
        print("[X] Case B independent verification failed!")
        return False
    print()

    # Case C: Matrix Sign Gauge
    print("--- Case C: Exact Rational Matrix Sign-Gauge ---")
    matrix = [
        [Fraction(0), Fraction(1, 2), Fraction(-1, 3)],
        [Fraction(1, 2), Fraction(0), Fraction(1, 4)],
        [Fraction(-1, 3), Fraction(1, 4), Fraction(0)],
    ]
    print("Matrix M:")
    for row in matrix:
        print("  [" + ", ".join(f"{str(x):>6}" for x in row) + " ]")

    vs, es = matrix_sign_graph(matrix)
    print(f"Derived Graph: {len(vs)} vertices, {len(es)} edges")
    mat_witness = classify_matrix_sign_gauge(matrix)
    print(f"Matrix Classification: {type(mat_witness).__name__}")
    if not isinstance(mat_witness, GaugeWitness):
        print(f"[X] Case C expected GaugeWitness, got {type(mat_witness).__name__}")
        return False
    print(f"  Gauge Bits: {mat_witness.bits}")
    is_valid_mat = verify_gauge(vs, es, mat_witness)
    if not is_valid_mat:
        print("  Independent Verification: FAIL (Gauge verification failed)")
        return False
    print("  Independent Verification: PASS (Diagonal Transformation Eliminates Positive Off-Diagonals)")

    print()
    print("[+] Demo 1 Completed Successfully.")
    return True


if __name__ == "__main__":
    run_demo()


#!/usr/bin/env python3
"""Demo 2: Bounded Frontier Search & Receipt Replay Chain.

Demonstrates resumable batch search, deterministic candidate indexing,
gauge frontier tracking, and SHA-256 receipt replay.
"""

from __future__ import annotations

import sys
from hashlib import sha256
from pathlib import Path

_code_dir = Path(__file__).resolve().parent
if str(_code_dir) not in sys.path:
    sys.path.insert(0, str(_code_dir))

if __package__:
    from .genesis_alpha.frontier_search import (
        CHECKER_VERSION,
        DIAGONAL_Z2_GRAMMAR,
        GaugeFrontier,
        PresentationKey,
        SearchReceipt,
        graph_digest,
        search_sign_graph,
        verify_search_receipt,
    )
    from .genesis_alpha.sign_graph import SignedRewrite
else:
    from genesis_alpha.frontier_search import (
        CHECKER_VERSION,
        DIAGONAL_Z2_GRAMMAR,
        GaugeFrontier,
        PresentationKey,
        SearchReceipt,
        graph_digest,
        search_sign_graph,
        verify_search_receipt,
    )
    from genesis_alpha.sign_graph import SignedRewrite


def make_sample_key(hamiltonian_digest: str, adapter_digest: str) -> PresentationKey:
    return PresentationKey(
        hamiltonian_digest=hamiltonian_digest,
        basis="computational-z",
        ensemble="canonical",
        filling="half-filled",
        boundary="periodic",
        representation="site-fermion",
        estimator="exact-diagonalization",
        observables=("energy", "parity"),
        beta="1/4",
        parameters=(("U", "2"), ("t", "1")),
        transformation_grammar=DIAGONAL_Z2_GRAMMAR,
        adapter_digest=adapter_digest,
        checker_version=CHECKER_VERSION,
    )


def run_demo():
    print("=" * 72)
    print("DEMO 2: BOUNDED FRONTIER SEARCH & RECEIPT REPLAY CHAIN")
    print("=" * 72)

    # 4-vertex gaugeable graph: 2^4 = 16 candidate gauges (indices 0..15)
    vertices = ("v0", "v1", "v2", "v3")
    edges = (
        SignedRewrite("v0", "v1", 1),
        SignedRewrite("v1", "v2", 0),
        SignedRewrite("v2", "v3", 1),
        SignedRewrite("v0", "v3", 0),
    )
    g_dig = graph_digest(vertices, edges)
    h_dig = sha256(b"hamiltonian-4-site").hexdigest()
    a_dig = sha256(b"adapter-v1").hexdigest()
    key = make_sample_key(h_dig, a_dig)

    print(f"Graph Digest: {g_dig[:16]}...")
    print(f"Presentation Key Digest: {key.digest()[:16]}...")
    print(f"Total Candidate Search Space: 2^{len(vertices)} = {1 << len(vertices)} configurations")
    print()

    # Step 1: Execute partial search with budget=4 (checks indices 0..3)
    print("[*] Step 1: Launching initial search with node_budget = 4...")
    receipt_1 = search_sign_graph(
        vertices=vertices,
        edges=edges,
        key=key,
        node_budget=4,
        workers=2,
    )
    print(f"  Receipt 1 Status: {receipt_1.status}")
    print(f"  Checked Suffix Range: [{receipt_1.start_index}, {receipt_1.frontier.next_index})")
    print(f"  Next Frontier Index: {receipt_1.frontier.next_index} / {receipt_1.frontier.stop_index}")
    print(f"  Receipt SHA256: {receipt_1.receipt_sha256[:16]}...")
    if receipt_1.status != "UNKNOWN":
        print(f"[X] Receipt 1 expected UNKNOWN, got {receipt_1.status}")
        return False
    if not verify_search_receipt(vertices, edges, key, receipt_1):
        print("[X] Receipt 1 verification failed!")
        return False
    print("  Independent Verification: PASS (Receipt 1 verified)")
    print()

    # Step 2: Resume search from Step 1 frontier with budget=4 (checks indices 4..7)
    print(f"[*] Step 2: Resuming search from index {receipt_1.frontier.next_index} with node_budget = 4...")
    receipt_2 = search_sign_graph(
        vertices=vertices,
        edges=edges,
        key=key,
        node_budget=4,
        workers=2,
        frontier=receipt_1.frontier,
        prior_receipts=[receipt_1],
    )
    print(f"  Receipt 2 Status: {receipt_2.status}")
    print(f"  Checked Range: [{receipt_2.start_index}, {receipt_2.frontier.next_index})")
    print(f"  Next Frontier Index: {receipt_2.frontier.next_index} / {receipt_2.frontier.stop_index}")
    print(f"  Witness Discovered: {receipt_2.witness}")
    print(f"  Receipt SHA256: {receipt_2.receipt_sha256[:16]}...")
    if receipt_2.status != "GAUGE_VERIFIED":
        print(f"[X] Receipt 2 expected GAUGE_VERIFIED, got {receipt_2.status}")
        return False
    if not verify_search_receipt(vertices, edges, key, receipt_2, prior_receipts=[receipt_1]):
        print("[X] Replay chain verification failed for Receipt 2!")
        return False
    print("  Independent Replay Chain Verification: PASS (Chain [Receipt 1 -> Receipt 2] verified)")
    print()

    # Step 3: Invariant Guard - Resuming after terminal GAUGE_VERIFIED receipt is refused
    print("[*] Step 3: Invariant Guard - Attempting continuation past terminal receipt...")
    try:
        search_sign_graph(
            vertices=vertices,
            edges=edges,
            key=key,
            node_budget=4,
            frontier=receipt_2.frontier,
            prior_receipts=[receipt_1, receipt_2],
        )
        print("  FAIL: Expected refusal!")
        return False
    except ValueError as e:
        print(f"  Correctly Refused: {e}")
    print()

    # Step 4: Odd-Cycle Exhaustive Frontier Search (Walks UNKNOWN chain until RESTRICTED_OBSTRUCTION)
    print("--- Part B: Frustrated Graph Exhaustive Multi-Segment Search ---")
    tri_vertices = ("w0", "w1", "w2")  # 2^3 = 8 configurations
    tri_edges = (
        SignedRewrite("w0", "w1", 1),
        SignedRewrite("w1", "w2", 0),
        SignedRewrite("w2", "w0", 0),
    )
    tri_key = make_sample_key(sha256(b"h-triangle").hexdigest(), a_dig)

    # Segment A: check first 4 (budget=4)
    print("[*] Segment A: Checking indices 0..3 (budget=4)...")
    r_a = search_sign_graph(tri_vertices, tri_edges, tri_key, node_budget=4, workers=2)
    if r_a.status != "UNKNOWN":
        print(f"[X] Segment A expected UNKNOWN, got {r_a.status}")
        return False
    print(f"  Segment A Status: {r_a.status} (frontier at {r_a.frontier.next_index})")

    # Segment B: check remaining 4 (budget=4), exhausts space -> seals RESTRICTED_OBSTRUCTION
    print(f"[*] Segment B: Resuming from index {r_a.frontier.next_index} with budget=4...")
    r_b = search_sign_graph(
        tri_vertices,
        tri_edges,
        tri_key,
        node_budget=4,
        workers=2,
        frontier=r_a.frontier,
        prior_receipts=[r_a],
    )
    print(f"  Segment B Final Status: {r_b.status}")
    print(f"  Obstruction Witness: {type(r_b.witness).__name__}")
    print(f"  Receipt SHA256: {r_b.receipt_sha256[:16]}...")
    if r_b.status != "RESTRICTED_OBSTRUCTION":
        print(f"[X] Segment B expected RESTRICTED_OBSTRUCTION, got {r_b.status}")
        return False
    if not verify_search_receipt(tri_vertices, tri_edges, tri_key, r_b, prior_receipts=[r_a]):
        print("[X] Multi-receipt replay verification failed!")
        return False
    print("  Complete Multi-Receipt Replay: PASS (every recorded check replayed)")
    print()

    # Step 5: Negative Control - Tampered Receipt Rejection
    print("[*] Step 5: Negative Control - Testing Replay Security on Tampered Receipt...")
    tampered_receipt = SearchReceipt(
        status="UNKNOWN",
        presentation_digest=receipt_1.presentation_digest,
        graph_digest=receipt_1.graph_digest,
        start_index=0,
        node_budget=4,
        checks=receipt_1.checks,
        frontier=GaugeFrontier(receipt_1.frontier.graph_digest, 5, 16),
        witness=None,
        complete_oracle_used=False,
        receipt_sha256=receipt_1.receipt_sha256,
    )
    is_tampered_valid = verify_search_receipt(vertices, edges, key, tampered_receipt)
    print(f"  Tampered Receipt Replay Accepted: {is_tampered_valid} (Correctly Rejected: {not is_tampered_valid})")
    if is_tampered_valid:
        print("[X] Security failure: Tampered receipt was accepted!")
        return False

    print()
    print("[+] Demo 2 Completed Successfully.")
    return True


if __name__ == "__main__":
    run_demo()


#!/usr/bin/env python3
"""Demo 3: Exact 64-State Fock Space Path-Weight Gap.

Demonstrates the exact rational separation of path weights on the triangular
Hubbard plaquette (t=1, U=2, beta=1/4), proving that single-path sign-reversing
involution partners are strictly separated in weight.
"""

from __future__ import annotations

import sys
from pathlib import Path

_code_dir = Path(__file__).resolve().parent
if str(_code_dir) not in sys.path:
    sys.path.insert(0, str(_code_dir))

if __package__:
    from .exact_fock_gap import verify_exact_gap
else:
    from exact_fock_gap import verify_exact_gap


def run_demo():
    print("=" * 72)
    print("DEMO 3: EXACT FOCK SPACE PATH-WEIGHT GAP ON TRIANGULAR PLAQUETTE")
    print("=" * 72)
    print("System: 3-site Hubbard model with spin-1/2 (6 fermion modes -> 2^6 = 64 states)")
    print("Parameters: t = 1, U = 2, beta = 1/4 (inverse temperature)")
    print()

    print("[*] Computing exact rational enclosure of path weights...")
    res = verify_exact_gap()

    print("--- 1. Enumeration Statistics ---")
    print(f"  Total 3-hop closed paths:   {res['total_3hop_paths']}")
    print(f"  Positive 3-hop paths:       {res['positive_3hop_paths']}")
    print(f"  Negative 3-hop paths:       {res['negative_3hop_paths']}")
    print()

    print("--- 2. Exact Rational Bounds ---")
    print(f"  Target path weight:         {res['target_absolute_weight_symbolic']}")
    print(f"  Target weight lower bound:  {res['target_lower']}")
    print(f"  Target weight upper bound:  {res['target_upper']}")
    print(f"  Positive 3-hop min lower:   {res['positive_three_hop_lower']}")
    print(f"  >= 4-hop weight upper:      {res['four_or_more_hop_upper']}")
    print()

    print("--- 3. Strict Separation Verification ---")
    print(f"  Upper(>=4-hop) < Lower(Target) ?  PASS ({res['four_or_more_hop_upper']} < {res['target_lower']})")
    print(f"  Upper(Target)  < Lower(Pos 3-hop) ? PASS ({res['target_upper']} < {res['positive_three_hop_lower']})")
    print(f"  Gap Certified:              {res['gap_certified']}")
    print(f"  Physical sign-problem classification performed: {res['physical_sign_problem_classification']}")
    print()

    if not res.get("gap_certified"):
        print("[X] Demo 3: Fock path gap was NOT certified!")
        return False

    print("--- 4. Claim Discipline Boundary ---")
    print("  [+] What this supports:")
    print("      - Demonstrates in this 64-state model that single-path sign-reversing")
    print("        involutions cannot cancel the target negative 3-hop path.")
    print("  [-] What this does NOT support:")
    print("      - Does not prove the sign problem is NP-hard or insoluble generally.")
    print("      - Does not rule out time-dependent regrouping, auxiliary-field rotations,")
    print("        or multi-path continuous cancellations.")

    print()
    print("[+] Demo 3 Completed Successfully.")
    return True


if __name__ == "__main__":
    run_demo()


"""Fail-closed paths shared by deposit verification, manifests and ZIP assembly."""

from __future__ import annotations

import hashlib
import os
import re
import stat
from pathlib import Path, PurePosixPath


def _link(path: Path) -> bool:
    return path.is_symlink() or bool(getattr(path, "is_junction", lambda: False)())


def safe_path(root: Path, relative: str) -> Path:
    pure = PurePosixPath(relative)
    reserved = {
        "CON",
        "PRN",
        "AUX",
        "NUL",
        *(f"COM{i}" for i in range(1, 10)),
        *(f"LPT{i}" for i in range(1, 10)),
    }
    if (
        not relative
        or not pure.parts
        or pure.is_absolute()
        or pure.as_posix() != relative
        or ".." in pure.parts
        or "\\" in relative
        or ":" in relative
        or any(ord(c) < 32 for c in relative)
        or any(p.rstrip(" .") != p or p.split(".")[0].upper() in reserved for p in pure.parts)
    ):
        raise ValueError(f"unsafe deposit path: {relative!r}")
    root = root.absolute()
    for ancestor in (root, *root.parents):
        if _link(ancestor):
            raise ValueError(f"symlink or junction in deposit root: {ancestor}")
    path = root
    for part in pure.parts:
        path = path / part
        if _link(path):
            raise ValueError(f"symlink or junction in deposit path: {relative}")
    if not path.resolve().is_relative_to(root.resolve()):
        raise ValueError(f"deposit path escapes root: {relative}")
    return path


def walk_files(
    root: Path, excluded_dirs: set[str], excluded_names: set[str], excluded_suffixes: set[str]
) -> list[Path]:
    safe_path(root, "__root_check__")
    files: list[Path] = []
    seen: set[str] = set()
    for directory, dirs, names in os.walk(root, followlinks=False):
        parent = Path(directory)
        for name in (*dirs, *names):
            if _link(parent / name):
                raise ValueError(f"symlink or junction in deposit: {parent / name}")
        dirs[:] = [
            name
            for name in dirs
            if name not in excluded_dirs
            and not name.startswith(".")
            and not name.endswith(".egg-info")
        ]
        for name in names:
            path = parent / name
            if name in excluded_names or path.suffix in excluded_suffixes:
                continue
            relative = path.relative_to(root).as_posix()
            safe_path(root, relative)
            if not stat.S_ISREG(path.stat().st_mode):
                raise ValueError(f"nonregular deposit file: {relative}")
            key = relative.casefold()
            if key in seen:
                raise ValueError(f"case-colliding deposit path: {relative}")
            seen.add(key)
            files.append(path)
    return sorted(files, key=lambda p: p.relative_to(root).as_posix())


def sha256_of(path: Path) -> str:
    h = hashlib.sha256()
    with path.open("rb") as f:
        for chunk in iter(lambda: f.read(1 << 20), b""):
            h.update(chunk)
    return h.hexdigest()


def read_manifest(root: Path, manifest: Path) -> list[tuple[str, str]]:
    safe_path(root, manifest.absolute().relative_to(root.absolute()).as_posix())
    entries: list[tuple[str, str]] = []
    seen: set[str] = set()
    for number, line in enumerate(manifest.read_text(encoding="utf-8").splitlines(), 1):
        if not line or line.startswith("#"):
            continue
        match = re.fullmatch(r"([a-fA-F0-9]{64})  (.+)", line)
        if match is None:
            raise ValueError(f"malformed manifest line {number}")
        digest, relative = match.groups()
        safe_path(root, relative)
        if relative.casefold() in seen:
            raise ValueError(f"duplicate or case-colliding manifest path: {relative}")
        if relative == manifest.name or relative.lower().endswith(".zip"):
            raise ValueError(f"circular manifest entry: {relative}")
        seen.add(relative.casefold())
        entries.append((relative, digest.lower()))
    return entries


"""Exact finite bounds for the integrated rooted hopping carrier of the triangle Fock example.

This checks the restricted single-path gap; regroupings and time-labelled maps
are outside its carrier.
"""
import json
from fractions import Fraction
from itertools import product


def _require(condition: bool, message: str) -> None:
    if not condition:
        raise ValueError(message)


def exp_minus_bounds(x: Fraction, pairs: int = 16) -> tuple[Fraction, Fraction]:
    """Alternating-series enclosure of exp(-x), with 0 <= x <= 1.

    For this interval the successive term magnitudes decrease. The odd partial
    sum is a lower bound and the preceding even partial sum is an upper bound.
    """
    if type(x) not in (int, Fraction) or not 0 <= x <= 1:
        raise ValueError("Exact x in [0, 1] required")
    if type(pairs) is not int or pairs < 1:
        raise ValueError("A positive integer pair budget is required")
    term = Fraction(1)
    total = term
    upper = total
    for n in range(1, 2 * pairs + 2):
        term *= -Fraction(x, n)
        total += term
        if n % 2 == 0:
            upper = total
    return total, upper


def hopping_amplitude(source: tuple[int, ...], target: tuple[int, ...]) -> int:
    """Matrix element of -H_hop at t=1 in the stated six-mode ordering."""
    changed = [i for i in range(6) if source[i] != target[i]]
    if len(changed) != 2:
        return 0
    a, b = changed
    if a // 3 != b // 3 or source[a] + source[b] != 1:
        return 0
    return -1 if sum(source[a + 1:b]) % 2 else 1


def verify_exact_gap() -> dict:
    """Enumerate the finite 3-hop carrier and check rational strict separation."""
    states = tuple(product((0, 1), repeat=6))
    energy = {s: 2 * sum(s[i] * s[i + 3] for i in range(3)) for s in states}
    adjacency = {
        a: {b: hopping_amplitude(a, b) for b in states if hopping_amplitude(a, b)}
        for a in states
    }
    positive = []
    negative = []
    for a in states:
        for b, ab in adjacency[a].items():
            for c, bc in adjacency[b].items():
                ca = adjacency[c].get(a, 0)
                if ca:
                    (positive if ab * bc * ca > 0 else negative).append((a, b, c))
    target = ((1, 1, 0, 1, 1, 1), (1, 0, 1, 1, 1, 1), (0, 1, 1, 1, 1, 1))
    _require(len(positive) == len(negative) == 96, "Unexpected signed path counts")
    _require(target in negative and tuple(energy[s] for s in target) == (4, 4, 4), "Target path mismatch")
    _require(max(energy[s] for path in positive for s in path) == 2, "Positive path energy bound failed")
    _require(max(energy.values()) == 6, "Global occupation energy bound failed")
    _require(all(adjacency[b].get(a) == value for a in states for b, value in adjacency[a].items()), "Hopping symmetry failed")
    _require(all(a not in adjacency[a] for a in states), "Unexpected diagonal hop")

    e1_lo, e1_hi = exp_minus_bounds(Fraction(1))
    ehalf_lo, _ = exp_minus_bounds(Fraction(1, 2))
    ethreequarter_lo, _ = exp_minus_bounds(Fraction(3, 4))
    target_lo, target_hi = e1_lo / 384, e1_hi / 384
    zero_hop_lower = ethreequarter_lo ** 2
    two_hop_lower = zero_hop_lower / 32
    three_hop_lower = ehalf_lo / 384
    long_hop_upper = Fraction(1, 6144)
    _require(long_hop_upper < target_lo <= target_hi < three_hop_lower, "Long/three-hop gap failed")
    _require(target_hi < two_hop_lower < zero_hop_lower, "Zero/two-hop gap failed")
    return {
        "authority_effect": "None",
        "scope": "rooted hopping sequences after ordered times are integrated out",
        "total_3hop_paths": len(positive) + len(negative),
        "positive_3hop_paths": len(positive),
        "negative_3hop_paths": len(negative),
        "target_absolute_weight_symbolic": "exp(-1)/384",
        "target_lower": str(target_lo),
        "target_upper": str(target_hi),
        "zero_hop_lower": str(zero_hop_lower),
        "two_hop_lower": str(two_hop_lower),
        "positive_three_hop_lower": str(three_hop_lower),
        "four_or_more_hop_upper": str(long_hop_upper),
        "gap_certified": True,
        "physical_sign_problem_classification": False,
    }


if __name__ == "__main__":
    print(json.dumps(verify_exact_gap(), indent=2, sort_keys=True))


"""
Standalone Fock-Space Path Enumerator and Weight Bound Verifier.
Triangular Hubbard Plaquette (C3) at t=1, U=2, beta=1/4.

Verifies the restricted proposition:
  In the declared continuous-time 64-state Fock-space path carrier,
  there are exactly 192 rooted closed 3-hop paths (96 negative, 96 positive).
  The negative path A=|110;111> -> B=|101;111> -> C=|011;111> -> A has weight -exp(-1)/384.
  Every positive path has weight strictly outside the interval containing exp(-1)/384,
  excluding any equal-magnitude individual positive path partner for a weight-preserving involution.

This is a floating-point display of the same proposition; the exact rational
check is exact_fock_gap.verify_exact_gap.
"""

from __future__ import annotations

import itertools
import math
from dataclasses import dataclass
from decimal import Decimal, localcontext
from fractions import Fraction
from typing import Dict, List, Tuple


@dataclass(frozen=True)
class FockState:
    """Occupation of 3 sites by up and down electrons: (n_0u, n_1u, n_2u, n_0d, n_1d, n_2d)."""
    occ: Tuple[int, int, int, int, int, int]

    @property
    def n_up(self) -> Tuple[int, int, int]:
        return self.occ[0:3]

    @property
    def n_dn(self) -> Tuple[int, int, int]:
        return self.occ[3:6]

    @property
    def total_particles(self) -> int:
        return sum(self.occ)

    def interaction_energy(self, U: float = 2.0) -> float:
        """E_U = U * sum_{i=0}^2 n_{i,up} * n_{i,dn}."""
        double_occ = sum(self.occ[i] * self.occ[i + 3] for i in range(3))
        return U * double_occ

    def __repr__(self) -> str:
        u_str = "".join(str(x) for x in self.n_up)
        d_str = "".join(str(x) for x in self.n_dn)
        return f"|{u_str};{d_str}>"


def build_all_64_states() -> List[FockState]:
    """Generates all 2^6 = 64 Fock states in standard binary order."""
    states = []
    for occ in itertools.product([0, 1], repeat=6):
        states.append(FockState(occ))
    return states


def hopping_matrix_element(s1: FockState, s2: FockState, t: float = 1.0) -> float:
    """
    Computes off-diagonal matrix element <s2 | (-H_hop) | s1>.
    H_hop = -t sum_sigma sum_<i,j> (c_{j,sigma}^dag c_{i,sigma} + c_{i,sigma}^dag c_{j,sigma}).
    Therefore -H_hop has hopping amplitude +t.
    Includes Jordan-Wigner / fermion anticommutation signs under ordering:
      (0_up, 1_up, 2_up, 0_dn, 1_dn, 2_dn).
    """
    # Count differences
    diffs = [(i, s1.occ[i], s2.occ[i]) for i in range(6) if s1.occ[i] != s2.occ[i]]
    if len(diffs) != 2:
        return 0.0

    (i, s1_i, s2_i), (j, s1_j, s2_j) = diffs
    # Must be one creation and one annihilation in the SAME spin sector
    if (i < 3 and j >= 3) or (i >= 3 and j < 3):
        return 0.0

    # Ensure i is annihilation (1 -> 0) and j is creation (0 -> 1)
    if s1_i == 1 and s2_i == 0 and s1_j == 0 and s2_j == 1:
        ann_site, cre_site = i, j
    elif s1_j == 1 and s2_j == 0 and s1_i == 0 and s2_i == 1:
        ann_site, cre_site = j, i
    else:
        return 0.0

    # Check that spatial sites are adjacent on C3 triangle: (0,1), (1,2), (2,0)
    site_a = ann_site % 3
    site_b = cre_site % 3
    bonds = {(0, 1), (1, 0), (1, 2), (2, 1), (2, 0), (0, 2)}
    if (site_a, site_b) not in bonds:
        return 0.0

    # Fermionic sign: count occupied modes between min(ann, cre) and max(ann, cre)
    low, high = min(ann_site, cre_site), max(ann_site, cre_site)
    intervening_particles = sum(s1.occ[m] for m in range(low + 1, high))
    sign = (-1) ** intervening_particles

    return float(sign * t)


@dataclass(frozen=True)
class ClosedPath3Hop:
    s0: FockState
    s1: FockState
    s2: FockState
    hop_product: float
    energies: Tuple[float, float, float]
    max_energy: float
    integrated_weight: float


def compute_path_weight_3hop(energies: Tuple[float, float, float], hop_product: float, beta: float = 0.25) -> float:
    """
    Computes time-ordered integral:
      int_0^beta dt3 int_0^t3 dt2 int_0^t2 dt1 exp(-E0*(beta - t3 + t1) - E1*(t2 - t1) - E2*(t3 - t2)) * hop_product
    If E0 == E1 == E2 = E, simplifies to:
      hop_product * (beta^3 / 6) * exp(-E * beta).
    """
    if len(energies) != 3 or not all(math.isfinite(x) for x in (*energies, hop_product, beta)) or beta < 0:
        raise ValueError("Finite energies, amplitude and nonnegative beta required")
    # Dirichlet simplex integral: after factoring exp(-M beta), its analytic
    # series is beta^3 sum_k h_k(beta*(M-E0), ..., beta*(M-E0))/(k+3)!.
    # All terms are nonnegative; h_k is the complete homogeneous polynomial.
    # Decimal evaluation is numerical; the proposition uses analytic bounds.
    with localcontext() as ctx:
        ctx.prec = 60
        es = [Decimal(str(x)) for x in (energies[0], energies[1], energies[2], energies[0])]
        b = Decimal(str(beta))
        maximum = max(es)
        deltas = [b * (maximum - e) for e in es]
        h = [Decimal(1)] + [Decimal(0)] * 400
        for delta in deltas:
            for k in range(1, len(h)):
                h[k] += delta * h[k - 1]
        total = Decimal(0)
        factorial = Decimal(6)
        for k, coefficient in enumerate(h):
            if k:
                factorial *= k + 3
            term = coefficient / factorial
            total += term
            if k > 0 and term <= abs(total) * Decimal("1e-50"):
                break
        else:
            raise ArithmeticError("Path integral series did not converge within the declared budget")
        return float(Decimal(str(hop_product)) * b**3 * (-maximum * b).exp() * total)


def enumerate_3hop_paths(beta: float = 0.25, U: float = 2.0, t: float = 1.0) -> List[ClosedPath3Hop]:
    """Enumerates all rooted closed 3-hop sequences on the 64-state Fock space."""
    states = build_all_64_states()

    # Build adjacency
    adj: Dict[FockState, List[Tuple[FockState, float]]] = {s: [] for s in states}
    for s1 in states:
        for s2 in states:
            m = hopping_matrix_element(s1, s2, t=t)
            if m != 0.0:
                adj[s1].append((s2, m))

    paths = []
    for s0 in states:
        for s1, m1 in adj[s0]:
            for s2, m2 in adj[s1]:
                # Must close back to s0
                for s_close, m3 in adj[s2]:
                    if s_close == s0:
                        hop_prod = m1 * m2 * m3
                        e0 = s0.interaction_energy(U)
                        e1 = s1.interaction_energy(U)
                        e2 = s2.interaction_energy(U)
                        wt = compute_path_weight_3hop((e0, e1, e2), hop_prod, beta=beta)
                        paths.append(ClosedPath3Hop(
                            s0=s0,
                            s1=s1,
                            s2=s2,
                            hop_product=hop_prod,
                            energies=(e0, e1, e2),
                            max_energy=max(e0, e1, e2),
                            integrated_weight=wt,
                        ))
    return paths


def verify_fock_path_proposition() -> Dict[str, object]:
    """
    Executes the full proof of the restricted Fock path proposition:
      1. Total rooted 3-hop paths = 192 (96 negative, 96 positive).
      2. The cited negative path A->B->C->A has weight -exp(-1)/384.
      3. Positive paths have max interaction energy <= 2 along their paths.
      4. Weight gap certifies exclusion of any equal-magnitude individual pairing.
    """
    paths = enumerate_3hop_paths(beta=0.25, U=2.0, t=1.0)

    neg_paths = [p for p in paths if p.hop_product < 0]
    pos_paths = [p for p in paths if p.hop_product > 0]

    # Verify counts
    assert len(paths) == 192, f"Expected 192 paths, got {len(paths)}"
    assert len(neg_paths) == 96, f"Expected 96 negative paths, got {len(neg_paths)}"
    assert len(pos_paths) == 96, f"Expected 96 positive paths, got {len(pos_paths)}"

    # Identify the target path: |110;111> -> |101;111> -> |011;111> -> |110;111>
    target_s0 = FockState((1, 1, 0, 1, 1, 1))
    target_s1 = FockState((1, 0, 1, 1, 1, 1))
    target_s2 = FockState((0, 1, 1, 1, 1, 1))

    target_path = None
    for p in neg_paths:
        if p.s0 == target_s0 and p.s1 == target_s1 and p.s2 == target_s2:
            target_path = p
            break

    assert target_path is not None, "Target negative path not found in enumeration"
    assert target_path.energies == (4.0, 4.0, 4.0), f"Target path energies must be (4,4,4), got {target_path.energies}"

    # Target path analytic weight: -exp(-1) / 384
    analytic_target_wt = -math.exp(-1.0) / 384.0
    abs_target_wt = abs(analytic_target_wt)  # approx 0.0009580

    # Check maximum interaction energy of all positive 3-hop paths
    pos_energies = [p.max_energy for p in pos_paths]
    max_pos_energy = max(pos_energies)

    # Every positive path has max energy <= 2.0
    assert max_pos_energy <= 2.0, f"Expected max positive path energy <= 2.0, got {max_pos_energy}"

    # Smallest positive 3-hop weight occurs when energy is highest (E=2.0 throughout)
    # which gives weight >= exp(-2 * 0.25) / 384 = exp(-0.5) / 384 approx 0.0015795
    min_pos_3hop_wt = min(p.integrated_weight for p in pos_paths)

    # Each individual hopping matrix element has magnitude t=1. This is NOT
    # an operator-norm bound and NOT a bound on the sum over all paths.
    # For n>=4, beta^n/n! decreases since beta/(n+1)<1.
    states = build_all_64_states()
    max_energy = max(s.interaction_energy(2) for s in states)
    assert max_energy == 6
    assert all(abs(hopping_matrix_element(a, b)) <= 1 for a in states for b in states)
    assert all(hopping_matrix_element(s, s) == 0 for s in states)  # no 1-hop path
    zero_hop_lower_bound = math.exp(-6 * 0.25)
    two_hop_lower_bound = math.exp(-6 * 0.25) * 0.25**2 / 2
    # Every allowed 2-hop closed sequence has product +1 by real symmetry.
    assert all(hopping_matrix_element(a, b) * hopping_matrix_element(b, a) == 1
               for a in states for b in states if hopping_matrix_element(a, b))
    assert math.isclose(target_path.integrated_weight, analytic_target_wt, rel_tol=1e-14)
    assert zero_hop_lower_bound > abs_target_wt and two_hop_lower_bound > abs_target_wt
    analytic_positive_3hop_lower_bound = math.exp(-0.5) / 384
    assert min_pos_3hop_wt >= analytic_positive_3hop_lower_bound - 1e-16
    # Strict separation also follows without floating point from 2<e<3:
    # 1/6144 < 1/(3*384) < e^-1/384;
    # e^-3/2/32 > 1/(9*32) > 1/(2*384) > e^-1/384.
    assert Fraction(1, 6144) < Fraction(1, 3*384)
    assert Fraction(1, 9*32) > Fraction(1, 2*384)

    four_hop_upper_bound = (0.25 ** 4 / 24.0)  # 1 / 6144

    # Verify strict gap separation:
    # 4-hop bound < |target_wt| < min_pos_3hop_wt
    assert four_hop_upper_bound < abs_target_wt < min_pos_3hop_wt, (
        f"Gap violated: {four_hop_upper_bound} < {abs_target_wt} < {min_pos_3hop_wt}"
    )

    return {
        "total_paths": len(paths),
        "neg_paths": len(neg_paths),
        "pos_paths": len(pos_paths),
        "target_weight": analytic_target_wt,
        "abs_target_weight": abs_target_wt,
        "max_positive_path_energy": max_pos_energy,
        "min_positive_3hop_weight": min_pos_3hop_wt,
        "four_hop_upper_bound": four_hop_upper_bound,
        "zero_hop_lower_bound": zero_hop_lower_bound,
        "two_hop_lower_bound": two_hop_lower_bound,
        "one_hop_paths": 0,
        "analytic_positive_3hop_lower_bound": analytic_positive_3hop_lower_bound,
        "carrier": "rooted discrete hopping sequences with all ordered hop times integrated out",
        "weight_evaluation": "60-digit Decimal analytic series; proof uses analytic energy/amplitude bounds",
        "gap_certified": True,
    }


if __name__ == "__main__":
    res = verify_fock_path_proposition()
    print("=" * 75)
    print("FOCK-SPACE PATH ENUMERATION (FLOATING-POINT DISPLAY)")
    print("=" * 75)
    print(f"Total Rooted 3-Hop Paths: {res['total_paths']}")
    print(f"  - Negative Paths: {res['neg_paths']}")
    print(f"  - Positive Paths: {res['pos_paths']}")
    print("Target Path: |110;111> -> |101;111> -> |011;111> -> |110;111>")
    print(f"  - Exact Weight: -exp(-1) / 384 = {res['target_weight']:.7f}")
    print(f"  - Absolute Magnitude: {res['abs_target_weight']:.7f}")
    print("Positive Path Weight Bounds:")
    print(f"  - Max Interaction Energy in Positive Paths: E_U = {res['max_positive_path_energy']:.1f}")
    print(f"  - Minimum Positive 3-Hop Weight: >= exp(-1/2)/384 = {res['min_positive_3hop_weight']:.7f}")
    print(f"  - 4-or-more-Hop Path Weight Upper Bound: <= 1/6144 = {res['four_hop_upper_bound']:.7f}")
    print("Strict Disjoint Gap Separation:")
    print(f"  1/6144 ({res['four_hop_upper_bound']:.7f}) < |w_target| ({res['abs_target_weight']:.7f}) < exp(-1/2)/384 ({res['min_positive_3hop_weight']:.7f})")
    print("Displayed separation holds; the exact rational check is exact_fock_gap.py.")
    print("=" * 75)


"""Bounded finite sign-gauge search and presentation-keyed candidate retrieval.

AuthorityEffect: None.  These routines check a host-supplied signed rewrite
graph, or an exact matrix adapted by ``sign_graph``.  They do not prove that a
Hamiltonian admits the graph, that a path estimator is sign-free, or that a
different presentation preserves observables.  A retrieved candidate is never
a certificate: the host must run the exact checker again.

The scheduler is deterministic parallel *batch enumeration*, not MCTS.  A
ThreadPoolExecutor checks independent candidates concurrently, but CPython's
GIL means this prototype makes no multicore speedup claim for CPU-bound checks.
"""

from __future__ import annotations

import json
from concurrent.futures import ThreadPoolExecutor
from dataclasses import dataclass
from fractions import Fraction
from hashlib import sha256
from typing import Dict, List, Optional, Sequence, Set, Tuple, Union

if __package__:
    from .sign_graph import (
        GaugeWitness,
        OddCycleWitness,
        SignedRewrite,
        classify_sign_graph,
        matrix_sign_graph,
        verify_gauge,
        verify_odd_cycle,
    )
else:
    from sign_graph import (
        GaugeWitness,
        OddCycleWitness,
        SignedRewrite,
        classify_sign_graph,
        matrix_sign_graph,
        verify_gauge,
        verify_odd_cycle,
    )


CHECKER_VERSION = "finite-sign-graph-v1"
DIAGONAL_Z2_GRAMMAR = "finite-vertex-diagonal-z2-v1"
BATCH_SIZE = 8  # Fixed independently of worker count, including receipt order.
MAX_NODE_BUDGET = 65536


def _canonical_sha256(value: object) -> str:
    data = json.dumps(value, ensure_ascii=False, sort_keys=True, separators=(",", ":"))
    return sha256(data.encode("utf-8")).hexdigest()


def _is_digest(value: object) -> bool:
    return isinstance(value, str) and len(value) == 64 and all(c in "0123456789abcdef" for c in value)


@dataclass(frozen=True)
class PresentationKey:
    """Exact retrieval boundary.  H-to-graph adapter validity is separate."""

    hamiltonian_digest: str
    basis: str
    ensemble: str
    filling: str
    boundary: str
    representation: str
    estimator: str
    observables: Tuple[str, ...]
    beta: str
    parameters: Tuple[Tuple[str, str], ...]
    transformation_grammar: str
    adapter_digest: str
    checker_version: str

    def __post_init__(self) -> None:
        if not _is_digest(self.hamiltonian_digest) or not _is_digest(self.adapter_digest):
            raise ValueError("Hamiltonian and adapter digests must be lowercase SHA-256")
        fields = (self.basis, self.ensemble, self.filling, self.boundary,
                  self.representation, self.estimator, self.beta,
                  self.transformation_grammar, self.checker_version)
        if any(not isinstance(value, str) or not value.strip() for value in fields):
            raise ValueError("every scalar presentation field must be a nonempty string")
        if (not isinstance(self.observables, tuple) or not self.observables
                or any(not isinstance(x, str) or not x.strip() for x in self.observables)
                or tuple(sorted(set(self.observables))) != self.observables):
            raise ValueError("observables must be a sorted, unique, nonempty tuple")
        if (not isinstance(self.parameters, tuple)
                or any(not isinstance(p, tuple) or len(p) != 2
                       or any(not isinstance(x, str) or not x.strip() for x in p)
                       for p in self.parameters)
                or tuple(sorted(set(self.parameters))) != self.parameters
                or len({p[0] for p in self.parameters}) != len(self.parameters)):
            raise ValueError("parameters must be sorted, unique (name, value) pairs")

    def fields(self) -> Tuple[Tuple[str, object], ...]:
        return tuple((name, getattr(self, name)) for name in self.__dataclass_fields__)

    def digest(self) -> str:
        return _canonical_sha256(dict(self.fields()))


@dataclass(frozen=True)
class RetrievedProposal:
    bits: Tuple[int, ...]
    source_note: str
    authority_effect: str = "None"


class PresentationIndex:
    """GIN-style field postings with *full-key* intersection for retrieval.

    A posting can suggest bits but contains no proof of their validity in the
    current graph.  Different representations are distinct keys even when the
    Hamiltonian digest matches.
    """

    def __init__(self) -> None:
        self._records: Dict[PresentationKey, List[RetrievedProposal]] = {}
        self._postings: Dict[Tuple[str, object], Set[PresentationKey]] = {}

    def add(self, key: PresentationKey, bits: Sequence[int], source_note: str) -> None:
        if not isinstance(key, PresentationKey):
            raise TypeError("key must be a PresentationKey")
        proposal = tuple(bits)
        if any(type(bit) is not int or bit not in (0, 1) for bit in proposal):
            raise ValueError("proposal bits must be exactly 0 or 1")
        if not isinstance(source_note, str) or not source_note.strip():
            raise ValueError("source note is required")
        self._records.setdefault(key, []).append(RetrievedProposal(proposal, source_note))
        for token in key.fields():
            self._postings.setdefault(token, set()).add(key)

    def lookup_exact(self, key: PresentationKey) -> Tuple[RetrievedProposal, ...]:
        if not isinstance(key, PresentationKey):
            raise TypeError("key must be a PresentationKey")
        sets = [self._postings.get(token, set()) for token in key.fields()]
        if not sets:
            return ()
        matches = set.intersection(*sets)
        # The equality guard also protects against any future tokenization loss.
        return tuple(self._records[key]) if key in matches and key in self._records else ()


def graph_digest(vertices: Sequence[str], edges: Sequence[SignedRewrite]) -> str:
    vs, es = tuple(vertices), tuple(edges)
    # Reuse the exact checker's input validation before serialization.
    verify_gauge(vs, es, GaugeWitness(vs, tuple(0 for _ in vs)))
    return _canonical_sha256({"vertices": vs, "edges": [(e.source, e.target, e.odd) for e in es]})


def exact_matrix_digest(matrix: Sequence[Sequence[Union[int, Fraction]]]) -> str:
    rows = tuple(tuple(row) for row in matrix)
    matrix_sign_graph(rows)  # validate the same snapshot that is serialized
    canonical = [["{}/{}".format(Fraction(value).numerator, Fraction(value).denominator)
                  for value in row] for row in rows]
    return _canonical_sha256({"exact_real_symmetric_matrix": canonical})


@dataclass(frozen=True)
class GaugeFrontier:
    graph_digest: str
    next_index: int
    stop_index: int


@dataclass(frozen=True)
class CandidateCheck:
    index: int
    bits: Tuple[int, ...]
    valid: bool


@dataclass(frozen=True)
class SearchReceipt:
    status: str  # GAUGE_VERIFIED, RESTRICTED_OBSTRUCTION, or UNKNOWN
    presentation_digest: str
    graph_digest: str
    start_index: int
    node_budget: int
    checks: Tuple[CandidateCheck, ...]
    frontier: GaugeFrontier
    witness: Optional[Union[GaugeWitness, OddCycleWitness]]
    complete_oracle_used: bool
    receipt_sha256: str


def _bits(index: int, width: int) -> Tuple[int, ...]:
    return tuple((index >> (width - offset - 1)) & 1 for offset in range(width))


def _receipt_body(receipt: SearchReceipt) -> dict:
    if isinstance(receipt.witness, GaugeWitness):
        witness = {"type": "gauge", "vertices": receipt.witness.vertices,
                   "bits": receipt.witness.bits}
    elif isinstance(receipt.witness, OddCycleWitness):
        witness = {"type": "odd_cycle", "steps": receipt.witness.steps}
    else:
        witness = None
    return {
        "status": receipt.status,
        "presentation_digest": receipt.presentation_digest,
        "graph_digest": receipt.graph_digest,
        "start_index": receipt.start_index,
        "node_budget": receipt.node_budget,
        "checks": [(c.index, c.bits, c.valid) for c in receipt.checks],
        "frontier": (receipt.frontier.graph_digest, receipt.frontier.next_index,
                     receipt.frontier.stop_index),
        "witness": witness,
        "complete_oracle_used": receipt.complete_oracle_used,
    }


def _seal_receipt(status: str, key: PresentationKey, digest: str, start: int,
                  budget: int, checks: Sequence[CandidateCheck], frontier: GaugeFrontier,
                  witness: Optional[Union[GaugeWitness, OddCycleWitness]],
                  oracle_used: bool) -> SearchReceipt:
    unsealed = SearchReceipt(status, key.digest(), digest, start, budget,
                             tuple(checks), frontier, witness, oracle_used, "")
    return SearchReceipt(status, key.digest(), digest, start, budget,
                         tuple(checks), frontier, witness, oracle_used,
                         _canonical_sha256(_receipt_body(unsealed)))


def search_sign_graph(
    vertices: Sequence[str], edges: Sequence[SignedRewrite], key: PresentationKey,
    node_budget: int, workers: int = 4, frontier: Optional[GaugeFrontier] = None,
    prior_receipts: Sequence[SearchReceipt] = (),
) -> SearchReceipt:
    """Check gauge proposals in fixed batches using independent worker tasks.

    The frontier is the exact untested lexicographic suffix after this call.
    A nonzero starting cursor requires a replayable chain of prior UNKNOWN
    receipts covering every earlier index.  ``UNKNOWN`` leaves every index in
    the remaining suffix available for continuation.
    Thread scheduling cannot change the selected smallest witness or receipt.
    """
    if (not isinstance(key, PresentationKey) or key.checker_version != CHECKER_VERSION
            or key.transformation_grammar != DIAGONAL_Z2_GRAMMAR):
        raise ValueError("presentation must pin this checker and diagonal Z2 grammar")
    if type(node_budget) is not int or not 0 <= node_budget <= MAX_NODE_BUDGET:
        raise ValueError("node_budget must be an integer within the host batch cap")
    if type(workers) is not int or workers < 1 or workers > 64:
        raise ValueError("workers must be an integer from 1 to 64")
    vs, es = tuple(vertices), tuple(edges)
    digest = graph_digest(vs, es)
    total = 1 << len(vs)
    if frontier is None:
        frontier = GaugeFrontier(digest, 0, total)
    if (not isinstance(frontier, GaugeFrontier) or frontier.graph_digest != digest
            or type(frontier.next_index) is not int or type(frontier.stop_index) is not int
            or not 0 <= frontier.next_index < frontier.stop_index == total):
        raise ValueError("frontier does not match this exact graph")
    cursor = _verified_prior_cursor(vs, es, key, prior_receipts)
    if cursor is None:
        raise ValueError("prior receipts do not form a verified UNKNOWN chain")
    if cursor != frontier.next_index:
        raise ValueError("prior receipts do not cover the starting frontier")

    start = frontier.next_index
    limit = min(total, start + node_budget)
    checked: List[CandidateCheck] = []
    first_valid: Optional[GaugeWitness] = None
    position = start

    if position < limit:
        with ThreadPoolExecutor(max_workers=workers) as pool:
            while position < limit:
                end = min(limit, position + BATCH_SIZE)
                # submit all independent checks, then consume in canonical order
                proposals = [(index, _bits(index, len(vs))) for index in range(position, end)]
                futures = [pool.submit(verify_gauge, vs, es, GaugeWitness(vs, bits))
                           for _, bits in proposals]
                for (index, bits), future in zip(proposals, futures):
                    valid = future.result()
                    checked.append(CandidateCheck(index, bits, valid))
                    if valid and first_valid is None:
                        first_valid = GaugeWitness(vs, bits)
                position = end
                if first_valid is not None:
                    break

    remaining = GaugeFrontier(digest, position, total)
    if first_valid is not None:
        if not verify_gauge(vs, es, first_valid):
            raise AssertionError("worker returned an invalid gauge")
        return _seal_receipt("GAUGE_VERIFIED", key, digest, start, node_budget,
                             checked, remaining, first_valid, False)

    if position < total:
        return _seal_receipt("UNKNOWN", key, digest, start, node_budget,
                             checked, remaining, None, False)

    # Complete only for this finite vertex-gauge grammar.  The independent
    # graph oracle supplies a checkable odd cycle (or catches a bad cursor).
    oracle = classify_sign_graph(vs, es)
    if isinstance(oracle, OddCycleWitness):
        if not verify_odd_cycle(vs, es, oracle):
            raise AssertionError("oracle returned an invalid odd cycle")
        return _seal_receipt("RESTRICTED_OBSTRUCTION", key, digest, start,
                             node_budget, checked, remaining, oracle, True)
    # Verified UNKNOWN receipts cover every prior index; this call covered the
    # rest.  A gauge here would contradict the replayed exhaustive search.
    raise AssertionError("exhausted gauge search contradicts graph oracle")


def search_exact_matrix(
    matrix: Sequence[Sequence[Union[int, Fraction]]], key: PresentationKey,
    node_budget: int, workers: int = 4, frontier: Optional[GaugeFrontier] = None,
    prior_receipts: Sequence[SearchReceipt] = (),
) -> SearchReceipt:
    """Pin an exact matrix digest, then search its fixed-basis sign graph."""
    rows = tuple(tuple(row) for row in matrix)
    matrix_digest = exact_matrix_digest(rows)
    if key.hamiltonian_digest != matrix_digest:
        raise ValueError("presentation Hamiltonian digest does not match exact matrix")
    vs, es = matrix_sign_graph(rows)
    return search_sign_graph(vs, es, key, node_budget, workers, frontier,
                             prior_receipts)


def _verify_receipt_segment(
    vertices: Sequence[str], edges: Sequence[SignedRewrite], key: PresentationKey,
    receipt: SearchReceipt,
) -> bool:
    """Replay one segment; callers must separately check its prior coverage."""
    if (not isinstance(receipt, SearchReceipt) or not isinstance(key, PresentationKey)
            or key.checker_version != CHECKER_VERSION
            or key.transformation_grammar != DIAGONAL_Z2_GRAMMAR
            or not isinstance(receipt.frontier, GaugeFrontier)
            or not isinstance(receipt.checks, tuple)
            or type(receipt.complete_oracle_used) is not bool
            or not _is_digest(receipt.receipt_sha256)):
        return False
    vs, es = tuple(vertices), tuple(edges)
    try:
        digest = graph_digest(vs, es)
    except (TypeError, ValueError):
        return False
    total = 1 << len(vs)
    if (receipt.presentation_digest != key.digest() or receipt.graph_digest != digest
            or receipt.frontier.graph_digest != digest or receipt.frontier.stop_index != total
            or type(receipt.frontier.next_index) is not int
            or type(receipt.frontier.stop_index) is not int
            or type(receipt.start_index) is not int
            or not 0 <= receipt.start_index <= receipt.frontier.next_index <= total
            or type(receipt.node_budget) is not int
            or not 0 <= receipt.node_budget <= MAX_NODE_BUDGET
            or len(receipt.checks) > receipt.node_budget
            or receipt.frontier.next_index != receipt.start_index + len(receipt.checks)):
        return False
    saw_valid = False
    first_valid: Optional[Tuple[int, ...]] = None
    first_valid_offset: Optional[int] = None
    for expected, check in enumerate(receipt.checks, receipt.start_index):
        if (not isinstance(check, CandidateCheck) or type(check.index) is not int
                or check.index != expected or not isinstance(check.bits, tuple)
                or any(type(bit) is not int or bit not in (0, 1) for bit in check.bits)
                or check.bits != _bits(expected, len(vs)) or type(check.valid) is not bool):
            return False
        if verify_gauge(vs, es, GaugeWitness(vs, check.bits)) != check.valid:
            return False
        if check.valid and not saw_valid:
            saw_valid, first_valid = True, check.bits
            first_valid_offset = expected - receipt.start_index
    maximum = min(receipt.node_budget, total - receipt.start_index)
    expected_count = maximum
    if first_valid_offset is not None:
        expected_count = min(maximum,
                             (first_valid_offset // BATCH_SIZE + 1) * BATCH_SIZE)
    if len(receipt.checks) != expected_count:
        return False
    if receipt.status == "UNKNOWN":
        if receipt.witness is not None or saw_valid or receipt.complete_oracle_used or receipt.frontier.next_index == total:
            return False
    elif receipt.status == "GAUGE_VERIFIED":
        if not isinstance(receipt.witness, GaugeWitness) or not verify_gauge(vs, es, receipt.witness):
            return False
        if (not saw_valid or receipt.complete_oracle_used
                or receipt.witness.bits != first_valid):
            return False
    elif receipt.status == "RESTRICTED_OBSTRUCTION":
        if (receipt.frontier.next_index != total or saw_valid
                or not receipt.complete_oracle_used
                or not isinstance(receipt.witness, OddCycleWitness)
                or not verify_odd_cycle(vs, es, receipt.witness)):
            return False
    else:
        return False
    return receipt.receipt_sha256 == _canonical_sha256(_receipt_body(receipt))


def _verified_prior_cursor(
    vertices: Sequence[str], edges: Sequence[SignedRewrite], key: PresentationKey,
    prior_receipts: Sequence[SearchReceipt],
) -> Optional[int]:
    """Replay a contiguous UNKNOWN chain from zero, or reject it."""
    if not isinstance(prior_receipts, (tuple, list)):
        return None
    cursor = 0
    for prior in prior_receipts:
        if (not isinstance(prior, SearchReceipt) or prior.status != "UNKNOWN"
                or prior.start_index != cursor
                or not _verify_receipt_segment(vertices, edges, key, prior)
                or prior.frontier.next_index <= cursor):
            return None
        cursor = prior.frontier.next_index
    return cursor


def verify_search_receipt(
    vertices: Sequence[str], edges: Sequence[SignedRewrite], key: PresentationKey,
    receipt: SearchReceipt, prior_receipts: Sequence[SearchReceipt] = (),
) -> bool:
    """Replay a full finite receipt chain; do not certify a physical adapter."""
    cursor = _verified_prior_cursor(vertices, edges, key, prior_receipts)
    if cursor is None or not isinstance(receipt, SearchReceipt):
        return False
    if receipt.start_index != cursor:
        return False
    return _verify_receipt_segment(vertices, edges, key, receipt)


"""Live LLM Proposer & Exact Governor Demo for PFP Paper 002.

Prompts an LLM (via OpenRouter API) to propose diagonal sign gauges (alpha in {0, 1}^V)
or identify odd-cycle obstructions on signed presentation graphs.
All LLM proposals are strictly treated as untrusted and audited by the exact local governor
(verify_gauge / verify_odd_cycle).

Prerequisites:
  Your own OpenRouter key, from the OPENROUTER_API_KEY environment variable or
  from a file named with --env-file (see .env.example). No directory is
  searched for credentials. Without a key the demo refuses and exits nonzero;
  --mock runs a labelled offline check that makes no provider call.
  Zero external dependencies: uses standard library urllib only.
"""

from __future__ import annotations

import argparse
import json
import os
import re
import sys
import time
import urllib.error
import urllib.request
from pathlib import Path
from typing import Dict, List, Optional, Tuple

CODE_DIR = Path(__file__).resolve().parent
if str(CODE_DIR) not in sys.path:
    sys.path.insert(0, str(CODE_DIR))

if __package__:
    from .genesis_alpha.sign_graph import (
        GaugeWitness,
        OddCycleWitness,
        SignedRewrite,
    )
    from .native_sign_graph import (
        classify_sign_graph,
        verify_gauge,
        verify_odd_cycle,
    )
else:
    from genesis_alpha.sign_graph import (
        GaugeWitness,
        OddCycleWitness,
        SignedRewrite,
    )
    from native_sign_graph import (
        classify_sign_graph,
        verify_gauge,
        verify_odd_cycle,
    )

DEFAULT_MODEL = "meta-llama/llama-3.1-8b-instruct"


def find_and_load_api_key(env_file: Optional[Path] = None) -> str:
    """Return OPENROUTER_API_KEY from the environment or one explicitly named file.

    Returns an empty string when neither supplies a usable key. No directory is
    searched, so a key is never picked up from an unrelated .env file.
    """
    key = os.environ.get("OPENROUTER_API_KEY", "").strip()
    if key or env_file is None:
        return key
    try:
        lines = Path(env_file).read_text(encoding="utf-8").splitlines()
    except OSError as error:
        print(f"[!] Cannot read --env-file {env_file}: {error}")
        return ""
    for line in lines:
        line = line.strip()
        if line.startswith("OPENROUTER_API_KEY="):
            val = line.split("=", 1)[1].strip().strip("'\"")
            if val and not val.startswith("your_"):
                return val
    return ""


def call_openrouter(
    messages: List[Dict[str, str]],
    model: str,
    api_key: str,
    temperature: float = 0.0,
    max_tokens: int = 800,
) -> str:
    """Call OpenRouter chat completions via standard library urllib."""
    url = "https://openrouter.ai/api/v1/chat/completions"
    payload = json.dumps({
        "model": model,
        "messages": messages,
        "temperature": temperature,
        "max_tokens": max_tokens,
    }).encode("utf-8")

    req = urllib.request.Request(
        url,
        data=payload,
        headers={
            "Authorization": f"Bearer {api_key}",
            "Content-Type": "application/json",
            "HTTP-Referer": "https://github.com/the-symbol-game/pfp-paper-002",
            "X-Title": "PFP Paper 002 Live Proposer",
        },
    )

    try:
        with urllib.request.urlopen(req, timeout=45) as resp:
            data = json.loads(resp.read().decode("utf-8"))
            return data["choices"][0]["message"]["content"]
    except urllib.error.HTTPError as e:
        body = e.read().decode("utf-8", errors="replace")
        raise RuntimeError(f"OpenRouter API HTTP {e.code}: {body}") from e
    except urllib.error.URLError as e:
        raise RuntimeError(f"Network error connecting to OpenRouter: {e.reason}") from e


def extract_json_block(text: str) -> Optional[dict]:
    """Extract a JSON object from LLM response text."""
    text = text.strip()
    try:
        return json.loads(text)
    except json.JSONDecodeError:
        pass

    matches = re.findall(r"```(?:json)?\s*([\s\S]*?)\s*```", text)
    for m in matches:
        try:
            return json.loads(m.strip())
        except json.JSONDecodeError:
            continue

    first = text.find("{")
    last = text.rfind("}")
    if first != -1 and last != -1 and last > first:
        try:
            return json.loads(text[first:last + 1])
        except json.JSONDecodeError:
            pass

    return None


def run_live_challenge(
    vertices: Tuple[str, ...],
    edges: Tuple[SignedRewrite, ...],
    model: str,
    api_key: str,
    description: str,
) -> bool:
    print(f"\n--- Challenge: {description} ---")
    print(f"Vertices ({len(vertices)}): {vertices}")
    print(f"Edges ({len(edges)}): {[(e.source, e.target, 'odd (1)' if e.odd else 'even (0)') for e in edges]}")

    ground_truth = classify_sign_graph(vertices, edges)
    expected_type = "GAUGE" if isinstance(ground_truth, GaugeWitness) else "ODD_CYCLE"
    print(f"Ground Truth Oracle: {expected_type}")

    prompt = f"""You are an adversarial mathematical reasoning assistant evaluating a signed graph presentation for quantum Monte Carlo sign-gauge elimination.

Graph Vertices: {list(vertices)}
Signed Edges (rewrites):
{[{"source": e.source, "target": e.target, "odd": e.odd} for e in edges]}

Task:
Determine whether this signed presentation admits an exact Z2 diagonal sign gauge alpha in {{0, 1}}^V such that for every edge:
  alpha[source] XOR alpha[target] == edge.odd
Or whether it contains a frustrated odd-cycle obstruction.

You MUST respond strictly with a valid JSON object matching ONE of these formats:

If a valid gauge exists:
{{
  "claim": "GAUGE",
  "bits": [0, 1, ...],  // exactly {len(vertices)} integers (each 0 or 1) ordered matching vertices
  "explanation": "brief reasoning"
}}

If an odd-cycle obstruction exists:
{{
  "claim": "ODD_CYCLE",
  "cycle_steps": [
    {{"edge_index": 0, "departure": "{vertices[0]}", "arrival": "..."}},
    ...
  ],
  "explanation": "brief reasoning"
}}
"""

    print(f"Querying model '{model}' via OpenRouter...")
    t0 = time.time()
    try:
        reply = call_openrouter(
            messages=[
                {"role": "system", "content": "You are a precise discrete mathematics auditor. Always return clean, parseable JSON."},
                {"role": "user", "content": prompt},
            ],
            model=model,
            api_key=api_key,
        )
        elapsed = time.time() - t0
        print(f"Received reply in {elapsed:.2f}s")
    except Exception as e:
        print(f"[!] OpenRouter query failed: {e}")
        return False

    parsed = extract_json_block(reply)
    if not parsed or not isinstance(parsed, dict):
        print(f"[!] Malformed LLM response: expected JSON object, got {type(parsed).__name__ if parsed else 'None'}:\n{reply[:300]}...")
        return False

    raw_claim = parsed.get("claim")
    if not isinstance(raw_claim, str):
        print(f"[!] Malformed LLM response: missing or non-string 'claim' field ({raw_claim!r})")
        return False
    claim = raw_claim.strip().upper()
    print(f"LLM Claim: {claim}")
    print(f"LLM Explanation: {parsed.get('explanation', 'None')}")

    if claim == "GAUGE":
        bits = parsed.get("bits")
        if not isinstance(bits, list):
            print(f"[X] REJECTED: 'bits' field must be a list, got {type(bits).__name__}")
            return False
        if len(bits) != len(vertices):
            print(f"[X] REJECTED: bits array length {len(bits)} does not match vertex count {len(vertices)}")
            return False
        for i, b in enumerate(bits):
            if type(b) is not int or b not in (0, 1):
                print(f"[X] REJECTED: bit at index {i} is not integer 0 or 1 (got {b!r} of type {type(b).__name__})")
                return False
        witness = GaugeWitness(vertices=vertices, bits=tuple(bits))
        is_valid = verify_gauge(vertices, edges, witness)
        if is_valid:
            print(f"[+] AUDIT PASSED: LLM proposed valid gauge witness bits={witness.bits}")
            return True
        else:
            print("[X] AUDIT FAILED: Proposed gauge violates parity constraint on one or more edges!")
            return False

    elif claim == "ODD_CYCLE":
        raw_steps = parsed.get("cycle_steps")
        if not isinstance(raw_steps, list):
            print(f"[X] REJECTED: 'cycle_steps' must be a list, got {type(raw_steps).__name__}")
            return False
        steps = []
        for i, s in enumerate(raw_steps):
            if not isinstance(s, dict):
                print(f"[X] REJECTED: cycle_step at index {i} is not a dictionary (got {s!r})")
                return False
            e_idx = s.get("edge_index")
            dep = s.get("departure")
            arr = s.get("arrival")
            if type(e_idx) is not int or not isinstance(dep, str) or not isinstance(arr, str):
                print(f"[X] REJECTED: malformed cycle_step at index {i}: edge_index={e_idx!r}, departure={dep!r}, arrival={arr!r}")
                return False
            if not (0 <= e_idx < len(edges)):
                print(f"[X] REJECTED: cycle_step edge_index {e_idx} out of range [0, {len(edges)-1}]")
                return False
            if dep not in vertices or arr not in vertices:
                print(f"[X] REJECTED: cycle_step vertices ({dep!r}, {arr!r}) not in vertex set")
                return False
            steps.append((e_idx, dep, arr))
        witness = OddCycleWitness(steps=tuple(steps))
        is_valid = verify_odd_cycle(vertices, edges, witness)
        if is_valid:
            print("[+] AUDIT PASSED: LLM provided valid odd cycle witness!")
            return True
        else:
            print("[X] AUDIT FAILED: Proposed cycle steps do not form a valid closed odd walk!")
            return False
    else:
        print(f"[X] REJECTED: Unknown claim type '{claim}'")
        return False


def run_live_demo(model: str = DEFAULT_MODEL, env_file: Optional[Path] = None) -> bool:
    print("=" * 72)
    print("LIVE PROPOSER & EXACT GOVERNOR DEMO (PAPER 002)")
    print("=" * 72)

    api_key = find_and_load_api_key(env_file)
    if not api_key:
        print("\nREFUSED: no OpenRouter key was supplied, so no live call was made.")
        print("To run the live demo with your own key, either export OPENROUTER_API_KEY or")
        print("copy .env.example to a private file, replace the placeholder, and pass it:")
        print("  py -3.12 code/run_demos.py --live --env-file .env")
        print("For a labelled offline check without a provider call, use:")
        print("  py -3.12 code/live_proposer_demo.py --mock")
        return False

    print(f"[*] API Key detected. Target Model: {model}")

    # Challenge 1: Frustration-free 4-cycle
    v1 = ("v0", "v1", "v2", "v3")
    e1 = (
        SignedRewrite("v0", "v1", 1),
        SignedRewrite("v1", "v2", 0),
        SignedRewrite("v2", "v3", 1),
        SignedRewrite("v0", "v3", 0),
    )
    res1 = run_live_challenge(v1, e1, model, api_key, "Gaugeable 4-Cycle (Product of Parities = Even)")

    # Challenge 2: Frustrated 3-cycle
    v2 = ("u0", "u1", "u2")
    e2 = (
        SignedRewrite("u0", "u1", 1),
        SignedRewrite("u1", "u2", 0),
        SignedRewrite("u2", "u0", 0),
    )
    res2 = run_live_challenge(v2, e2, model, api_key, "Frustrated 3-Cycle (Product of Parities = Odd)")

    print("\n" + "=" * 72)
    print("LIVE DEMO SUMMARY")
    print(f"  Challenge 1 Result: {'PASS' if res1 else 'FAIL/REFUSED'}")
    print(f"  Challenge 2 Result: {'PASS' if res2 else 'FAIL/REFUSED'}")
    print("=" * 72)
    return bool(res1 and res2)


def run_offline_mock() -> bool:
    print("\n--- Offline mock mode: no provider call; this is not a live result ---")
    v = ("v0", "v1", "v2")
    e = (
        SignedRewrite("v0", "v1", 1),
        SignedRewrite("v1", "v2", 0),
    )
    print("Mock Proposer: Suggests gauge bits (0, 1, 1)")
    witness = GaugeWitness(v, (0, 1, 1))
    valid = verify_gauge(v, e, witness)
    print(f"Local Governor Check: {'PASS' if valid else 'FAIL'}")
    return bool(valid)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description="Live Proposer Demo for Paper 002")
    parser.add_argument("--model", default=DEFAULT_MODEL, help=f"OpenRouter model ID (default: {DEFAULT_MODEL})")
    parser.add_argument("--env-file", type=Path, help="File containing OPENROUTER_API_KEY=... (environment is read first)")
    parser.add_argument("--mock", action="store_true", help="Run the labelled offline check; no provider call")
    args = parser.parse_args()
    ok = run_offline_mock() if args.mock else run_live_demo(model=args.model, env_file=args.env_file)
    raise SystemExit(0 if ok else 1)


"""Transport sign graph inputs to the self-contained Rust solve_sign_graph binary.

Provides an exact interface to the native Rust binary solve_sign_graph.
Uses the exact Python classifier only when no native binary exists; a found
binary decides, and its refusals propagate as NativeSignGraphRefused.
"""

from __future__ import annotations

import json
import os
import subprocess
from fractions import Fraction
from pathlib import Path
from typing import Optional, Sequence, Union

if __package__:
    from .genesis_alpha.sign_graph import (
        GaugeWitness,
        OddCycleWitness,
        SignedRewrite,
        SignResult,
    )
    from .genesis_alpha.sign_graph import (
        classify_sign_graph as py_classify_sign_graph,
    )
    from .genesis_alpha.sign_graph import (
        matrix_sign_graph as py_matrix_sign_graph,
    )
    from .genesis_alpha.sign_graph import (
        verify_gauge as py_verify_gauge,
    )
    from .genesis_alpha.sign_graph import (
        verify_odd_cycle as py_verify_odd_cycle,
    )
else:
    from genesis_alpha.sign_graph import (
        GaugeWitness,
        OddCycleWitness,
        SignedRewrite,
        SignResult,
    )
    from genesis_alpha.sign_graph import (
        classify_sign_graph as py_classify_sign_graph,
    )
    from genesis_alpha.sign_graph import (
        matrix_sign_graph as py_matrix_sign_graph,
    )
    from genesis_alpha.sign_graph import (
        verify_gauge as py_verify_gauge,
    )
    from genesis_alpha.sign_graph import (
        verify_odd_cycle as py_verify_odd_cycle,
    )

PAPER_DIR = Path(__file__).resolve().parent.parent
RUST_DIR = PAPER_DIR / "code" / "rust"


class NativeSignGraphUnavailable(RuntimeError):
    """The native binary is required but absent, could not run, or answered malformed output."""

    code = "NATIVE_SIGN_GRAPH_UNAVAILABLE"


class NativeSignGraphRefused(RuntimeError):
    """The native binary ran and refused the request; its refusal is never replaced."""

    code = "NATIVE_SIGN_GRAPH_REFUSED"


def find_binary() -> Optional[Path]:
    """Return an explicitly configured or package-local compiled executable.

    CORE_SIGN_GRAPH_BIN may name the executable; otherwise only this crate's
    own target/release and target/debug directories are searched.
    """
    env_bin = os.environ.get("CORE_SIGN_GRAPH_BIN")
    if env_bin and Path(env_bin).is_file():
        return Path(env_bin)

    candidates = [
        RUST_DIR / "target" / "release" / "solve_sign_graph.exe",
        RUST_DIR / "target" / "release" / "solve_sign_graph",
        RUST_DIR / "target" / "debug" / "solve_sign_graph.exe",
        RUST_DIR / "target" / "debug" / "solve_sign_graph",
    ]
    for c in candidates:
        if c.is_file():
            return c
    return None


def _run_native(binary: Path, request: dict, timeout: int) -> dict:
    """Run one native request and return its PASS payload; raise a typed error otherwise."""
    try:
        completed = subprocess.run(
            [str(binary)],
            input=json.dumps(request),
            text=True,
            capture_output=True,
            check=False,
            timeout=timeout,
        )
    except (OSError, subprocess.TimeoutExpired) as error:
        raise NativeSignGraphUnavailable(f"native solve_sign_graph could not run: {error}") from error
    try:
        payload = json.loads(completed.stdout)
    except json.JSONDecodeError as error:
        if completed.returncode != 0:
            raise NativeSignGraphRefused(
                f"native solve_sign_graph exited {completed.returncode}: {completed.stderr.strip()[:200]}"
            ) from error
        raise NativeSignGraphUnavailable("native solve_sign_graph returned malformed output") from error
    if completed.returncode != 0 or not isinstance(payload, dict) or payload.get("status") != "PASS":
        detail = payload.get("error") if isinstance(payload, dict) else None
        raise NativeSignGraphRefused(
            f"native solve_sign_graph refused (exit {completed.returncode}): {detail or completed.stderr.strip()[:200]}"
        )
    return payload


def _edges(edges: Sequence[SignedRewrite]) -> list:
    return [{"source": e.source, "target": e.target, "odd": e.odd} for e in edges]


def classify_sign_graph(
    vertices: Sequence[str],
    edges: Sequence[SignedRewrite],
    require_native: bool = False,
) -> SignResult:
    """Return an exact gauge or odd cycle witness.

    A found native binary decides, and its refusals propagate. The exact Python
    classifier is used only when no binary exists and native is not required.
    """
    binary = find_binary()
    if binary is None:
        if require_native:
            raise NativeSignGraphUnavailable("solve_sign_graph binary not found")
        return py_classify_sign_graph(vertices, edges)
    payload = _run_native(binary, {"mode": "classify", "vertices": list(vertices), "edges": _edges(edges)}, 30)
    witness_data = payload.get("witness")
    if not isinstance(witness_data, dict):
        raise NativeSignGraphUnavailable("native solve_sign_graph returned a malformed witness")
    if payload.get("result_type") == "gauge":
        names, bits = witness_data.get("vertices"), witness_data.get("bits")
        if (not isinstance(names, list) or not isinstance(bits, list)
                or len(names) != len(bits)
                or any(not isinstance(name, str) for name in names)
                or len(set(names)) != len(names)
                or any(type(bit) is not int or bit not in (0, 1) for bit in bits)):
            raise NativeSignGraphUnavailable("native solve_sign_graph returned a malformed gauge")
        return GaugeWitness(
            vertices=tuple(names),
            bits=tuple(bits),
        )
    if payload.get("result_type") == "odd_cycle":
        raw_steps = witness_data.get("steps")
        if (not isinstance(raw_steps, list) or not raw_steps
                or any(not isinstance(step, list) or len(step) != 3
                       or type(step[0]) is not int or step[0] < 0
                       or not isinstance(step[1], str) or not isinstance(step[2], str)
                       for step in raw_steps)):
            raise NativeSignGraphUnavailable("native solve_sign_graph returned malformed walk steps")
        return OddCycleWitness(steps=tuple((s[0], s[1], s[2]) for s in raw_steps))
    raise NativeSignGraphUnavailable("native solve_sign_graph returned an unknown result type")


def _native_validity(payload: dict) -> bool:
    valid = payload.get("valid")
    if type(valid) is not bool:
        raise NativeSignGraphUnavailable("native solve_sign_graph returned no Boolean verdict")
    return valid


def verify_gauge(
    vertices: Sequence[str],
    edges: Sequence[SignedRewrite],
    witness: GaugeWitness,
    require_native: bool = False,
) -> bool:
    """Verify gauge equation alpha(u) XOR alpha(v) = odd for all edges."""
    binary = find_binary()
    if binary is None:
        if require_native:
            raise NativeSignGraphUnavailable("solve_sign_graph binary not found")
        return py_verify_gauge(vertices, edges, witness)
    request = {
        "mode": "verify_gauge",
        "vertices": list(vertices),
        "edges": _edges(edges),
        "witness_gauge": {"vertices": list(witness.vertices), "bits": list(witness.bits)},
    }
    return _native_validity(_run_native(binary, request, 10))


def verify_odd_cycle(
    vertices: Sequence[str],
    edges: Sequence[SignedRewrite],
    witness: OddCycleWitness,
    require_native: bool = False,
) -> bool:
    """Verify odd cycle witness independently."""
    binary = find_binary()
    if binary is None:
        if require_native:
            raise NativeSignGraphUnavailable("solve_sign_graph binary not found")
        return py_verify_odd_cycle(vertices, edges, witness)
    request = {
        "mode": "verify_odd_cycle",
        "vertices": list(vertices),
        "edges": _edges(edges),
        "witness_odd_cycle": {"steps": [list(s) for s in witness.steps]},
    }
    return _native_validity(_run_native(binary, request, 10))


def classify_matrix_sign_gauge(
    matrix: Sequence[Sequence[Union[int, Fraction]]],
    require_native: bool = False,
) -> SignResult:
    """Adapt matrix to signed graph and classify."""
    vertices, edges = py_matrix_sign_graph(matrix)
    return classify_sign_graph(vertices, edges, require_native=require_native)


#!/usr/bin/env python3
"""Unified Demo Runner for PFP Paper 002.

Runs self-contained demos demonstrating:
  Demo 1: Exact Z2 sign-gauge classification and odd-cycle obstruction (Rust & Python)
  Demo 2: Bounded frontier search and SHA-256 receipt replay chain
  Demo 3: 64-state exact Fock space path-weight gap on triangular Hubbard plaquette
  Live:   Optional OpenRouter proposer audited by the exact local checker
          (needs your own key; see .env.example)

Usage (from the package root):
  py -3.12 code/run_demos.py --all
  py -3.12 code/run_demos.py --demo 1
  py -3.12 code/run_demos.py --demo 2
  py -3.12 code/run_demos.py --demo 3
  py -3.12 code/run_demos.py --live --env-file .env
  py -3.12 code/run_demos.py --rust
"""

from __future__ import annotations

import argparse
import sys
from pathlib import Path

_code_dir = Path(__file__).resolve().parent
if str(_code_dir) not in sys.path:
    sys.path.insert(0, str(_code_dir))

import demo1_signed_gauge  # noqa: E402
import demo2_frontier_search  # noqa: E402
import demo3_fock_obstruction  # noqa: E402
import live_proposer_demo  # noqa: E402
from native_sign_graph import find_binary  # noqa: E402


def main():
    parser = argparse.ArgumentParser(description="PFP Paper 002 Unified Demo Runner")
    parser.add_argument("--all", action="store_true", help="Run demos 1, 2, and 3")
    parser.add_argument("--demo", type=int, choices=[1, 2, 3], help="Run a specific demo (1, 2, or 3)")
    parser.add_argument("--live", action="store_true", help="Run live OpenRouter LLM proposer demo")
    parser.add_argument("--rust", action="store_true", help="Check native Rust solver binary status")
    parser.add_argument("--model", default="meta-llama/llama-3.1-8b-instruct", help="OpenRouter model for live demo")
    parser.add_argument("--env-file", type=Path, help="File containing OPENROUTER_API_KEY=... (environment is read first)")

    args = parser.parse_args()

    if args.rust:
        bin_path = find_binary()
        print("=" * 72)
        print("NATIVE RUST SOLVER STATUS")
        print("=" * 72)
        if bin_path:
            print(f"[+] Found native executable: {bin_path}")
        else:
            print("[-] Native binary not found. Build with:")
            print("    cargo build -j 1 --manifest-path code/rust/Cargo.toml --bin solve_sign_graph")
        return

    if args.live:
        if not live_proposer_demo.run_live_demo(model=args.model, env_file=args.env_file):
            print("\n[!] Live demo failed or proposal rejected!")
            sys.exit(1)
        return

    if args.demo == 1:
        if not demo1_signed_gauge.run_demo():
            print("\n[!] Demo 1 failed!")
            sys.exit(1)
        return

    if args.demo == 2:
        if not demo2_frontier_search.run_demo():
            print("\n[!] Demo 2 failed!")
            sys.exit(1)
        return

    if args.demo == 3:
        if not demo3_fock_obstruction.run_demo():
            print("\n[!] Demo 3 failed!")
            sys.exit(1)
        return

    # Default or --all: run demos 1, 2, 3
    print("Running all Paper 002 core verification demos...\n")
    if not demo1_signed_gauge.run_demo():
        print("\n[!] Demo 1 failed!")
        sys.exit(1)
    print("\n")
    if not demo2_frontier_search.run_demo():
        print("\n[!] Demo 2 failed!")
        sys.exit(1)
    print("\n")
    if not demo3_fock_obstruction.run_demo():
        print("\n[!] Demo 3 failed!")
        sys.exit(1)
    print("\n" + "=" * 72)
    print("ALL CORE DEMOS COMPLETED SUCCESSFULLY")
    print("=" * 72)


if __name__ == "__main__":
    main()


"""Exact finite sign holonomy for declared presentation rewrites.

AuthorityEffect: None. This is a host checker for a supplied signed graph. It
does not derive exchange, a Hamiltonian path integral, or a physical FSP claim.
An odd self-loop is permitted: it models a presentation identified with itself
by a sign-changing rewrite, and is the smallest failure of sign descent.
"""

from __future__ import annotations

from collections import deque
from dataclasses import dataclass
from fractions import Fraction
from typing import Sequence, Union


@dataclass(frozen=True)
class SignedRewrite:
    source: str
    target: str
    odd: int


@dataclass(frozen=True)
class GaugeWitness:
    vertices: tuple[str, ...]
    bits: tuple[int, ...]


@dataclass(frozen=True)
class OddCycleWitness:
    # Each step is (edge index, departure vertex, arrival vertex).
    steps: tuple[tuple[int, str, str], ...]


SignResult = Union[GaugeWitness, OddCycleWitness]


def _validate(vertices: tuple[str, ...], edges: tuple[SignedRewrite, ...]) -> None:
    if any(not isinstance(v, str) for v in vertices) or len(set(vertices)) != len(vertices):
        raise ValueError("vertices must be distinct strings")
    names = set(vertices)
    for edge in edges:
        if not isinstance(edge, SignedRewrite):
            raise ValueError("rewrite must be a SignedRewrite record")
        if not isinstance(edge.source, str) or not isinstance(edge.target, str):
            raise ValueError("rewrite endpoints must be strings")
        if edge.source not in names or edge.target not in names:
            raise ValueError("rewrite endpoint outside declared carrier")
        if type(edge.odd) is not int or edge.odd not in (0, 1):
            raise ValueError("rewrite parity must be exactly 0 or 1")


def verify_gauge(
    vertices: Sequence[str], edges: Sequence[SignedRewrite], witness: GaugeWitness
) -> bool:
    """Check every equation alpha(source) XOR alpha(target) = odd."""
    vs, es = tuple(vertices), tuple(edges)
    _validate(vs, es)
    if not isinstance(witness, GaugeWitness):
        return False
    if not isinstance(witness.vertices, tuple) or not isinstance(witness.bits, tuple):
        return False
    if witness.vertices != vs or len(witness.bits) != len(vs):
        return False
    if any(type(bit) is not int or bit not in (0, 1) for bit in witness.bits):
        return False
    alpha = dict(zip(vs, witness.bits))
    return all((alpha[e.source] ^ alpha[e.target]) == e.odd for e in es)


def verify_odd_cycle(
    vertices: Sequence[str], edges: Sequence[SignedRewrite], witness: OddCycleWitness
) -> bool:
    """Check a closed edge walk with odd parity, independent of the solver."""
    vs, es = tuple(vertices), tuple(edges)
    _validate(vs, es)
    if not isinstance(witness, OddCycleWitness):
        return False
    if not isinstance(witness.steps, tuple) or not witness.steps:
        return False
    parity = 0
    first_step = witness.steps[0]
    if not isinstance(first_step, tuple) or len(first_step) != 3:
        return False
    first = first_step[1]
    previous = first
    for step in witness.steps:
        if not isinstance(step, tuple) or len(step) != 3:
            return False
        edge_id, departure, arrival = step
        if not isinstance(departure, str) or not isinstance(arrival, str):
            return False
        if type(edge_id) is not int or not 0 <= edge_id < len(es):
            return False
        edge = es[edge_id]
        if departure != previous or {departure, arrival} != {edge.source, edge.target}:
            return False
        parity ^= edge.odd
        previous = arrival
    return previous == first and parity == 1


def classify_sign_graph(
    vertices: Sequence[str], edges: Sequence[SignedRewrite]
) -> SignResult:
    """Return an exact gauge or a checkable odd closed walk.

    This exhausts only vertex Z2 gauges on this finite graph. It says nothing
    about alternative representations, determinant positivity, or regrouping.
    """
    vs, es = tuple(vertices), tuple(edges)
    _validate(vs, es)
    adjacency: dict[str, list[tuple[str, int, int]]] = {v: [] for v in vs}
    for edge_id, edge in enumerate(es):
        adjacency[edge.source].append((edge.target, edge_id, edge.odd))
        if edge.target != edge.source:
            adjacency[edge.target].append((edge.source, edge_id, edge.odd))

    alpha: dict[str, int] = {}
    parent: dict[str, tuple[str, int] | None] = {}
    for root in vs:
        if root in alpha:
            continue
        alpha[root] = 0
        parent[root] = None
        queue = deque([root])
        while queue:
            source = queue.popleft()
            for target, edge_id, odd in adjacency[source]:
                required = alpha[source] ^ odd
                if target not in alpha:
                    alpha[target] = required
                    parent[target] = (source, edge_id)
                    queue.append(target)
                elif alpha[target] != required:
                    cycle = _conflict_cycle(source, target, edge_id, parent)
                    witness = OddCycleWitness(cycle)
                    if not verify_odd_cycle(vs, es, witness):
                        raise RuntimeError("internal odd-cycle construction failed verification")
                    return witness
    witness = GaugeWitness(vs, tuple(alpha[v] for v in vs))
    if not verify_gauge(vs, es, witness):
        raise RuntimeError("internal gauge construction failed verification")
    return witness


def _conflict_cycle(
    source: str, target: str, chord_id: int,
    parent: dict[str, tuple[str, int] | None],
) -> tuple[tuple[int, str, str], ...]:
    ancestors: dict[str, int] = {}
    up_source: list[tuple[int, str, str]] = []
    current = source
    ancestors[current] = 0
    while parent[current] is not None:
        ancestor, edge_id = parent[current]
        up_source.append((edge_id, current, ancestor))
        current = ancestor
        ancestors[current] = len(up_source)

    up_target: list[tuple[int, str, str]] = []
    current = target
    while current not in ancestors:
        item = parent[current]
        if item is None:
            raise AssertionError("conflict endpoints must share a tree root")
        ancestor, edge_id = item
        up_target.append((edge_id, current, ancestor))
        current = ancestor
    tree_to_lca = up_source[:ancestors[current]]
    lca_to_target = [(i, b, a) for i, a, b in reversed(up_target)]
    return tuple(tree_to_lca + lca_to_target + [(chord_id, target, source)])


def matrix_sign_graph(matrix: Sequence[Sequence[int | Fraction]]) -> tuple[tuple[str, ...], tuple[SignedRewrite, ...]]:
    """Adapt a pinned real symmetric matrix to the diagonal sign-gauge graph.

    A positive off-diagonal entry requires an odd gauge difference. This is
    only a fixed-basis stoquasticity adapter; the matrix-to-physics adapter is
    a separate obligation.
    """
    rows = tuple(tuple(row) for row in matrix)
    size = len(rows)
    if any(len(row) != size for row in rows):
        raise ValueError("matrix must be square")
    if any(type(value) not in (int, Fraction) for row in rows for value in row):
        raise ValueError("matrix entries must be exact integers or Fractions")
    if any(rows[i][j] != rows[j][i] for i in range(size) for j in range(i)):
        raise ValueError("matrix must be symmetric")
    vertices = tuple(str(i) for i in range(size))
    edges = tuple(
        SignedRewrite(str(i), str(j), int(rows[i][j] > 0))
        for i in range(size) for j in range(i + 1, size) if rows[i][j] != 0
    )
    return vertices, edges


def classify_matrix_sign_gauge(matrix: Sequence[Sequence[int | Fraction]]) -> SignResult:
    vertices, edges = matrix_sign_graph(matrix)
    return classify_sign_graph(vertices, edges)


"""Rational separation, enumeration, and input rejection regressions."""
import subprocess
import sys
from fractions import Fraction
from pathlib import Path

import pytest

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
from certificate_gate import BqnfCertificateGate
from exact_fock_gap import exp_minus_bounds, hopping_amplitude, verify_exact_gap


def test_exact_gap_covers_every_length_class():
    result = verify_exact_gap()
    assert result["total_3hop_paths"] == 192
    assert result["positive_3hop_paths"] == result["negative_3hop_paths"] == 96
    lo, hi = Fraction(result["target_lower"]), Fraction(result["target_upper"])
    assert Fraction(result["four_or_more_hop_upper"]) < lo <= hi
    assert all(hi < Fraction(result[key]) for key in (
        "zero_hop_lower", "two_hop_lower", "positive_three_hop_lower"))
    assert result["physical_sign_problem_classification"] is False


def test_alternating_bounds_nest_without_numeric_exponentials():
    assert exp_minus_bounds(Fraction(0)) == (Fraction(1), Fraction(1))
    lo1, hi1 = exp_minus_bounds(Fraction(1), 2)
    lo2, hi2 = exp_minus_bounds(Fraction(1), 3)
    assert lo1 < lo2 < hi2 < hi1


@pytest.mark.parametrize("invalid", [True, "1/2", Fraction(-1), Fraction(3, 2)])
def test_outside_exact_exponential_domain_rejected(invalid):
    with pytest.raises(ValueError):
        exp_minus_bounds(invalid)


def test_hopping_rejects_cross_spin_and_diagonal_moves():
    a = (1, 0, 0, 0, 0, 0)
    assert hopping_amplitude(a, a) == 0
    assert hopping_amplitude(a, (0, 0, 0, 1, 0, 0)) == 0
    assert hopping_amplitude(a, (0, 1, 0, 0, 0, 0)) == 1


def test_optimized_python_retains_certificate_rejection():
    code = "import exact_fock_gap as g; g.hopping_amplitude = lambda a,b: 0; g.verify_exact_gap()"
    result = subprocess.run(
        [sys.executable, "-O", "-B", "-c", code],
        cwd=Path(__file__).resolve().parents[1], capture_output=True, text=True, check=False,
    )
    assert result.returncode != 0
    assert "Unexpected signed path counts" in result.stderr


def test_active_gate_uses_exact_gap_without_numeric_display(monkeypatch):
    import fock_path_enumerator

    def forbidden_display():
        raise AssertionError("Numerical display cannot be the certification route")

    monkeypatch.setattr(fock_path_enumerator, "verify_fock_path_proposition", forbidden_display)
    gate = BqnfCertificateGate("c3_triangular", {"t": 1, "U": 2, "beta": Fraction(1, 4), "mu": 0})
    status, admitted, _ = gate.verify_proposal_item({
        "move_type": "OPEN_SIGN_OBSTRUCTION",
        "obstruction_witness": {"type": "c3_integrated_path_gap"},
    })
    assert admitted and status == "OpenSignObstruction"


"""Finite, representation-scoped tests for frontier_search."""

import sys
import unittest
from dataclasses import replace
from fractions import Fraction
from pathlib import Path

_here = Path(__file__).resolve().parent
_candidates = [
    _here,
    _here.parent / "genesis_alpha",
    _here.parent / "code" / "genesis_alpha",
    _here.parents[1] / "code" / "genesis_alpha",
]
_module_dir = next((p for p in _candidates if (p / "frontier_search.py").is_file()), None)
if _module_dir is None:
    raise FileNotFoundError("frontier_search.py not found beside test or under code/genesis_alpha")
sys.path.insert(0, str(_module_dir))

from frontier_search import (  # noqa: E402
    CHECKER_VERSION,
    DIAGONAL_Z2_GRAMMAR,
    CandidateCheck,
    GaugeFrontier,
    PresentationIndex,
    PresentationKey,
    _seal_receipt,
    exact_matrix_digest,
    search_exact_matrix,
    search_sign_graph,
    verify_search_receipt,
)
from sign_graph import (  # noqa: E402
    GaugeWitness,
    OddCycleWitness,
    SignedRewrite,
    verify_gauge,
    verify_odd_cycle,
)


def key(hamiltonian_digest="0" * 64, representation="ordered_paths"):
    return PresentationKey(
        hamiltonian_digest=hamiltonian_digest,
        basis="occupation:0,1,2",
        ensemble="canonical",
        filling="N=1",
        boundary="open",
        representation=representation,
        estimator="finite path sum",
        observables=("partition",),
        beta="1/2",
        parameters=(("U", "0"), ("t", "1")),
        transformation_grammar=DIAGONAL_Z2_GRAMMAR,
        adapter_digest="a" * 64,
        checker_version=CHECKER_VERSION,
    )


class FrontierSearchTests(unittest.TestCase):
    def setUp(self):
        self.vertices = ("a", "b", "c")
        self.edges = (SignedRewrite("a", "b", 1), SignedRewrite("b", "c", 0))

    def test_parallel_search_finds_exact_gauge_and_replays_receipt(self):
        result = search_sign_graph(self.vertices, self.edges, key(), node_budget=8, workers=4)
        self.assertEqual(result.status, "GAUGE_VERIFIED")
        self.assertIsInstance(result.witness, GaugeWitness)
        self.assertEqual(result.witness.bits, (0, 1, 1))
        self.assertTrue(verify_gauge(self.vertices, self.edges, result.witness))
        self.assertTrue(verify_search_receipt(self.vertices, self.edges, key(), result))
        self.assertFalse(result.complete_oracle_used)

    def test_parallel_schedule_does_not_change_selected_result_or_receipt(self):
        single = search_sign_graph(self.vertices, self.edges, key(), node_budget=8, workers=1)
        parallel = search_sign_graph(self.vertices, self.edges, key(), node_budget=8, workers=4)
        self.assertEqual(single, parallel)
        self.assertEqual(single.receipt_sha256, parallel.receipt_sha256)
        self.assertEqual(tuple(c.index for c in parallel.checks), tuple(range(8)))

    def test_budget_unknown_retains_exact_untested_frontier_for_resume(self):
        first = search_sign_graph(self.vertices, self.edges, key(), node_budget=2, workers=4)
        self.assertEqual(first.status, "UNKNOWN")
        self.assertEqual(first.frontier.next_index, 2)
        self.assertEqual(first.frontier.stop_index, 8)
        self.assertIsNone(first.witness)
        self.assertFalse(first.complete_oracle_used)
        self.assertTrue(verify_search_receipt(self.vertices, self.edges, key(), first))
        second = search_sign_graph(self.vertices, self.edges, key(), node_budget=2,
                                   workers=4, frontier=first.frontier,
                                   prior_receipts=(first,))
        self.assertEqual(second.status, "GAUGE_VERIFIED")
        self.assertEqual(tuple(c.index for c in second.checks), (2, 3))
        self.assertEqual(second.witness.bits, (0, 1, 1))
        self.assertFalse(verify_search_receipt(self.vertices, self.edges, key(), second))
        self.assertTrue(verify_search_receipt(self.vertices, self.edges, key(),
                                              second, prior_receipts=(first,)))

    def test_zero_budget_does_not_advance_frontier(self):
        initial = search_sign_graph(self.vertices, self.edges, key(), node_budget=0)
        self.assertEqual(initial.status, "UNKNOWN")
        self.assertEqual(initial.frontier, GaugeFrontier(initial.graph_digest, 0, 8))
        self.assertEqual(initial.checks, ())

    def test_odd_cycle_only_after_exhausting_finite_grammar(self):
        triangle = (SignedRewrite("a", "b", 1), SignedRewrite("b", "c", 1),
                    SignedRewrite("c", "a", 1))
        partial = search_sign_graph(self.vertices, triangle, key(), node_budget=7)
        self.assertEqual(partial.status, "UNKNOWN")
        self.assertFalse(partial.complete_oracle_used)
        final = search_sign_graph(self.vertices, triangle, key(), node_budget=1,
                                  frontier=partial.frontier,
                                  prior_receipts=(partial,))
        self.assertEqual(final.status, "RESTRICTED_OBSTRUCTION")
        self.assertIsInstance(final.witness, OddCycleWitness)
        self.assertTrue(final.complete_oracle_used)
        self.assertTrue(verify_odd_cycle(self.vertices, triangle, final.witness))
        self.assertFalse(verify_search_receipt(self.vertices, triangle, key(), final))
        self.assertTrue(verify_search_receipt(self.vertices, triangle, key(),
                                              final, prior_receipts=(partial,)))

    def test_resealed_final_suffix_needs_independently_replayed_prior_chain(self):
        triangle = (SignedRewrite("a", "b", 1), SignedRewrite("b", "c", 1),
                    SignedRewrite("c", "a", 1))
        partial = search_sign_graph(self.vertices, triangle, key(), node_budget=7)
        final = search_sign_graph(self.vertices, triangle, key(), node_budget=1,
                                  frontier=partial.frontier,
                                  prior_receipts=(partial,))
        forged_suffix = _seal_receipt("RESTRICTED_OBSTRUCTION", key(),
                                      final.graph_digest, 7, 1, final.checks,
                                      final.frontier, final.witness, True)
        self.assertFalse(verify_search_receipt(self.vertices, triangle,
                                               key(), forged_suffix))
        self.assertTrue(verify_search_receipt(self.vertices, triangle,
                                              key(), forged_suffix,
                                              prior_receipts=(partial,)))
        self.assertFalse(verify_search_receipt(self.vertices, triangle,
                                               key(), forged_suffix,
                                               prior_receipts=(replace(partial, checks=()),)))

    def test_matrix_digest_pins_exact_input(self):
        matrix = ((0, Fraction(1, 2)), (Fraction(1, 2), 0))
        pinned = key(exact_matrix_digest(matrix))
        result = search_exact_matrix(matrix, pinned, node_budget=4)
        self.assertEqual(result.status, "GAUGE_VERIFIED")
        with self.assertRaisesRegex(ValueError, "digest"):
            search_exact_matrix(matrix, key(), node_budget=4)

    def test_one_shot_matrix_is_digested_and_checked_from_one_snapshot(self):
        triangle = ((0, 1, 1), (1, 0, 1), (1, 1, 0))
        pinned = key(exact_matrix_digest(triangle))
        self.assertEqual(exact_matrix_digest(iter(triangle)), pinned.hamiltonian_digest)
        result = search_exact_matrix(iter(triangle), pinned, node_budget=8)
        self.assertEqual(result.status, "RESTRICTED_OBSTRUCTION")
        self.assertTrue(verify_odd_cycle(("0", "1", "2"),
                                         (SignedRewrite("0", "1", 1),
                                          SignedRewrite("0", "2", 1),
                                          SignedRewrite("1", "2", 1)), result.witness))
        with self.assertRaisesRegex(ValueError, "digest"):
            search_exact_matrix(iter(triangle), key(exact_matrix_digest(())), node_budget=8)

    def test_graph_entrypoint_records_but_cannot_bind_hamiltonian_digest(self):
        first = search_sign_graph(self.vertices, self.edges, key("0" * 64), node_budget=8)
        second = search_sign_graph(self.vertices, self.edges, key("1" * 64), node_budget=8)
        self.assertEqual(first.graph_digest, second.graph_digest)
        self.assertNotEqual(first.presentation_digest, second.presentation_digest)
        self.assertEqual(first.witness, second.witness)
        # This demonstrates why H-to-graph import needs a separate adapter proof.

    def test_changing_transformation_grammar_cannot_run_or_replay(self):
        pinned = key()
        other = replace(pinned, transformation_grammar="arbitrary-basis-change-v1")
        valid = search_sign_graph(self.vertices, self.edges, pinned, node_budget=8)
        with self.assertRaisesRegex(ValueError, "grammar"):
            search_sign_graph(self.vertices, self.edges, other, node_budget=8)
        self.assertFalse(verify_search_receipt(self.vertices, self.edges, other, valid))
        resealed = _seal_receipt(valid.status, other, valid.graph_digest,
                                 valid.start_index, valid.node_budget, valid.checks,
                                 valid.frontier, valid.witness,
                                 valid.complete_oracle_used)
        self.assertFalse(verify_search_receipt(self.vertices, self.edges, other, resealed))

    def test_changed_or_malformed_frontier_is_refused(self):
        partial = search_sign_graph(self.vertices, self.edges, key(), node_budget=2)
        with self.assertRaisesRegex(ValueError, "frontier"):
            search_sign_graph(self.vertices, self.edges, key(), node_budget=2,
                              frontier=replace(partial.frontier, graph_digest="f" * 64))
        with self.assertRaisesRegex(ValueError, "frontier"):
            search_sign_graph(self.vertices, self.edges, key(), node_budget=2,
                              frontier=replace(partial.frontier, next_index=9))
        with self.assertRaisesRegex(ValueError, "prior receipts"):
            search_sign_graph(self.vertices, self.edges, key(), node_budget=1,
                              frontier=GaugeFrontier(partial.graph_digest, 7, 8))
        with self.assertRaisesRegex(ValueError, "prior receipts"):
            search_sign_graph(self.vertices, self.edges, key(), node_budget=1,
                              frontier=GaugeFrontier(partial.graph_digest, 7, 8),
                              prior_receipts=(partial,))
        with self.assertRaisesRegex(ValueError, "prior receipts"):
            search_sign_graph(self.vertices, self.edges, key(), node_budget=1,
                              frontier=partial.frontier,
                              prior_receipts=(replace(partial, checks=()),))

    def test_resume_chain_covers_every_prior_index(self):
        first = search_sign_graph(self.vertices, self.edges, key(), node_budget=2)
        second = search_sign_graph(self.vertices, self.edges, key(), node_budget=1,
                                   frontier=first.frontier, prior_receipts=(first,))
        self.assertEqual(second.status, "UNKNOWN")
        self.assertEqual(second.frontier.next_index, 3)
        third = search_sign_graph(self.vertices, self.edges, key(), node_budget=1,
                                  frontier=second.frontier,
                                  prior_receipts=(first, second))
        self.assertEqual(third.status, "GAUGE_VERIFIED")
        self.assertEqual(tuple(c.index for c in third.checks), (3,))
        self.assertFalse(verify_search_receipt(self.vertices, self.edges, key(), third,
                                               prior_receipts=(second,)))
        self.assertTrue(verify_search_receipt(self.vertices, self.edges, key(), third,
                                              prior_receipts=(first, second)))

    def test_index_separates_presentations_and_does_not_certify(self):
        index = PresentationIndex()
        path_key = key(representation="ordered_paths")
        determinant_key = key(representation="determinant")
        index.add(path_key, (0, 0, 0), "unchecked model hint")
        self.assertEqual(index.lookup_exact(determinant_key), ())
        retrieved = index.lookup_exact(path_key)
        self.assertEqual(len(retrieved), 1)
        self.assertEqual(retrieved[0].authority_effect, "None")
        self.assertFalse(verify_gauge(self.vertices, self.edges,
                                      GaugeWitness(self.vertices, retrieved[0].bits)))
        # A malicious hint does not change the exact search result.
        result = search_sign_graph(self.vertices, self.edges, path_key, node_budget=8)
        self.assertEqual(result.witness.bits, (0, 1, 1))

    def test_receipt_replay_detects_modified_checks(self):
        result = search_sign_graph(self.vertices, self.edges, key(), node_budget=8)
        tampered = replace(result, checks=())
        self.assertFalse(verify_search_receipt(self.vertices, self.edges, key(), tampered))

    def test_receipt_replay_requires_canonical_batch_even_when_resealed(self):
        result = search_sign_graph(self.vertices, self.edges, key(), node_budget=8)
        impossible = _seal_receipt("GAUGE_VERIFIED", key(), result.graph_digest,
                                   0, 8, result.checks[:4],
                                   GaugeFrontier(result.graph_digest, 4, 8),
                                   result.witness, False)
        self.assertFalse(verify_search_receipt(self.vertices, self.edges,
                                               key(), impossible))

    def test_malformed_receipt_fails_closed(self):
        result = search_sign_graph(self.vertices, self.edges, key(), node_budget=1)
        malformed = _seal_receipt("UNKNOWN", key(), result.graph_digest, 0, 1,
                                  (CandidateCheck(0.0, (False, False, False), False),),
                                  GaugeFrontier(result.graph_digest, 1, 8), None, False)
        self.assertFalse(verify_search_receipt(self.vertices, self.edges,
                                               key(), malformed))
        self.assertFalse(verify_search_receipt(self.vertices, self.edges,
                                               key(), replace(result, checks=None)))


if __name__ == "__main__":
    unittest.main()


"""Worked examples of Sections 1, 2 and 4 of the manuscript, checked exactly."""

import sys
from itertools import product
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "genesis_alpha"))

from frontier_search import (
    CHECKER_VERSION,
    DIAGONAL_Z2_GRAMMAR,
    PresentationKey,
    exact_matrix_digest,
    search_exact_matrix,
    verify_search_receipt,
)
from sign_graph import (
    GaugeWitness,
    OddCycleWitness,
    SignedRewrite,
    classify_matrix_sign_gauge,
    classify_sign_graph,
    matrix_sign_graph,
    verify_gauge,
    verify_odd_cycle,
)

RUNNING = ((0, 1, -1), (1, 0, 1), (-1, 1, 0))
ALL_POSITIVE = ((0, 1, 1), (1, 0, 1), (1, 1, 0))


def _key(matrix):
    return PresentationKey(
        hamiltonian_digest=exact_matrix_digest(matrix),
        basis="declared-three-state-basis",
        ensemble="toy-none",
        filling="toy-not-defined",
        boundary="finite-three-state",
        representation="fixed-real-matrix",
        estimator="off-diagonal-sign-only",
        observables=("toy-matrix-sign",),
        beta="not-used",
        parameters=(),
        transformation_grammar=DIAGONAL_Z2_GRAMMAR,
        adapter_digest="0" * 64,
        checker_version=CHECKER_VERSION,
    )


def test_running_matrix_gauge_and_sign_change():
    signs = (1, -1, 1)
    for i, j in ((0, 1), (0, 2), (1, 2)):
        assert signs[i] * RUNNING[i][j] * signs[j] < 0
    vertices, edges = matrix_sign_graph(RUNNING)
    assert {(e.source, e.target): e.odd for e in edges} == {("0", "1"): 1, ("0", "2"): 0, ("1", "2"): 1}
    assert verify_gauge(vertices, edges, GaugeWitness(vertices, (0, 1, 0)))
    result = classify_matrix_sign_gauge(RUNNING)
    assert isinstance(result, GaugeWitness) and verify_gauge(vertices, edges, result)


def test_all_positive_triangle_and_odd_self_loop_are_obstructions():
    vertices, edges = matrix_sign_graph(ALL_POSITIVE)
    assert all(e.odd == 1 for e in edges)
    assert not any(verify_gauge(vertices, edges, GaugeWitness(vertices, bits))
                   for bits in product((0, 1), repeat=3))
    result = classify_matrix_sign_gauge(ALL_POSITIVE)
    assert isinstance(result, OddCycleWitness) and verify_odd_cycle(vertices, edges, result)
    loop = (SignedRewrite("v", "v", 1),)
    witness = classify_sign_graph(("v",), loop)
    assert isinstance(witness, OddCycleWitness) and verify_odd_cycle(("v",), loop, witness)


def test_frontier_worked_trace_of_section_4():
    key = _key(RUNNING)
    vertices, edges = matrix_sign_graph(RUNNING)
    first = search_exact_matrix(RUNNING, key, node_budget=2)
    assert first.status == "UNKNOWN" and first.witness is None
    assert [(c.index, c.bits, c.valid) for c in first.checks] == [
        (0, (0, 0, 0), False), (1, (0, 0, 1), False)]
    assert (first.frontier.next_index, first.frontier.stop_index) == (2, 8)
    second = search_exact_matrix(RUNNING, key, node_budget=1,
                                 frontier=first.frontier, prior_receipts=(first,))
    assert second.status == "GAUGE_VERIFIED"
    assert [(c.index, c.bits, c.valid) for c in second.checks] == [(2, (0, 1, 0), True)]
    assert second.frontier.next_index == 3
    assert verify_search_receipt(vertices, edges, key, second, prior_receipts=(first,))
    assert not verify_search_receipt(vertices, edges, key, second)


"""A found native sign-graph binary decides; its refusals are never replaced.

The exact Python classifier runs only when no binary exists. When a binary is
found, a refusal (nonzero exit or a non-PASS status) raises NativeSignGraphRefused
and malformed output raises NativeSignGraphUnavailable, instead of silently
returning a Python answer.
"""

import json
import os
import sys
from pathlib import Path

import pytest

_code_dir = Path(__file__).resolve().parents[1]
if str(_code_dir) not in sys.path:
    sys.path.insert(0, str(_code_dir))

import native_sign_graph as nsg  # noqa: E402
from genesis_alpha.sign_graph import GaugeWitness, SignedRewrite  # noqa: E402

VERTICES = ("0", "1", "2")
EDGES = (SignedRewrite("0", "1", 1), SignedRewrite("1", "2", 1), SignedRewrite("2", "0", 0))


def _fake_binary(tmp_path, stdout_line: str, exit_code: int):
    if os.name == "nt":
        path = tmp_path / "fake_solver.cmd"
        path.write_text(f"@echo off\r\necho {stdout_line}\r\nexit /b {exit_code}\r\n", encoding="ascii")
    else:
        path = tmp_path / "fake_solver.sh"
        path.write_text(f"#!/bin/sh\necho '{stdout_line}'\nexit {exit_code}\n", encoding="ascii")
        path.chmod(0o755)
    return path


def test_python_classifier_runs_only_without_a_binary(monkeypatch):
    monkeypatch.setattr(nsg, "find_binary", lambda: None)
    result = nsg.classify_sign_graph(VERTICES, EDGES)
    assert isinstance(result, GaugeWitness)


def test_native_refusal_is_not_replaced(monkeypatch, tmp_path):
    fake = _fake_binary(tmp_path, '{"status": "REFUSED", "error": "fixture refusal"}', 2)
    monkeypatch.setattr(nsg, "find_binary", lambda: fake)
    with pytest.raises(nsg.NativeSignGraphRefused):
        nsg.classify_sign_graph(VERTICES, EDGES)
    with pytest.raises(nsg.NativeSignGraphRefused):
        nsg.verify_gauge(VERTICES, EDGES, GaugeWitness(vertices=VERTICES, bits=(0, 1, 0)))


def test_malformed_native_output_is_not_replaced(monkeypatch, tmp_path):
    fake = _fake_binary(tmp_path, '{"status": "PASS", "result_type": "unexpected"}', 0)
    monkeypatch.setattr(nsg, "find_binary", lambda: fake)
    with pytest.raises(nsg.NativeSignGraphUnavailable):
        nsg.classify_sign_graph(VERTICES, EDGES)
    with pytest.raises(nsg.NativeSignGraphUnavailable):
        nsg.verify_gauge(VERTICES, EDGES, GaugeWitness(vertices=VERTICES, bits=(0, 1, 0)))


@pytest.mark.parametrize("result_type,witness", [
    ("gauge", None),
    ("gauge", {}),
    ("gauge", {"vertices": ["0"], "bits": [True]}),
    ("gauge", {"vertices": ["0"], "bits": []}),
    ("gauge", {"vertices": [["0"]], "bits": [0]}),
    ("odd_cycle", None),
    ("odd_cycle", {"steps": []}),
    ("odd_cycle", {"steps": [[0, "0"]]}),
    ("odd_cycle", {"steps": [[True, "0", "0"]]}),
    ("odd_cycle", {"steps": [[0, "0", None]]}),
])
def test_malformed_native_witness_is_typed_and_not_replaced(
    monkeypatch, tmp_path, result_type, witness,
):
    payload = json.dumps({"status": "PASS", "result_type": result_type, "witness": witness})
    fake = _fake_binary(tmp_path, payload, 0)
    monkeypatch.setattr(nsg, "find_binary", lambda: fake)

    def forbidden_fallback(*args, **kwargs):
        raise AssertionError("Malformed native output must not invoke the Python classifier")

    monkeypatch.setattr(nsg, "py_classify_sign_graph", forbidden_fallback)
    with pytest.raises(nsg.NativeSignGraphUnavailable):
        nsg.classify_sign_graph(VERTICES, EDGES)


"""Classifier results through the native adapter, with the Python checker as fallback."""

import sys
from pathlib import Path

import pytest

_code_dir = Path(__file__).resolve().parent.parent
if str(_code_dir) not in sys.path:
    sys.path.insert(0, str(_code_dir))

from genesis_alpha.sign_graph import GaugeWitness, OddCycleWitness, SignedRewrite  # noqa: E402
from native_sign_graph import (  # noqa: E402
    classify_matrix_sign_gauge,
    classify_sign_graph,
    find_binary,
    verify_gauge,
    verify_odd_cycle,
)


def test_native_or_py_classify_tree():
    vertices = ("0", "1", "2")
    edges = (
        SignedRewrite("0", "1", 1),
        SignedRewrite("1", "2", 0),
    )
    res = classify_sign_graph(vertices, edges)
    assert isinstance(res, GaugeWitness)
    assert res.bits == (0, 1, 1)
    assert verify_gauge(vertices, edges, res)


def test_native_or_py_classify_odd_triangle():
    vertices = ("0", "1", "2")
    edges = (
        SignedRewrite("0", "1", 1),
        SignedRewrite("1", "2", 0),
        SignedRewrite("2", "0", 0),
    )
    res = classify_sign_graph(vertices, edges)
    assert isinstance(res, OddCycleWitness)
    assert verify_odd_cycle(vertices, edges, res)


def test_native_matrix_classification():
    matrix = [
        [0, -1, 1],
        [-1, 0, -1],
        [1, -1, 0],
    ]
    res = classify_matrix_sign_gauge(matrix)
    assert isinstance(res, OddCycleWitness)


def test_native_binary_discovered():
    bin_path = find_binary()
    if bin_path is None:
        pytest.skip(
            "solve_sign_graph is not built; run "
            "cargo build -j 1 --manifest-path code/rust/Cargo.toml --bin solve_sign_graph"
        )
    assert bin_path.is_file()


"""Finite controls for signed presentation rewrites and matrix sign gauges."""

import sys
import unittest
from fractions import Fraction
from importlib.util import module_from_spec, spec_from_file_location
from pathlib import Path

_here = Path(__file__).resolve().parent
_candidates = [
    _here.parent / "genesis_alpha" / "sign_graph.py",
    _here.parents[1] / "code" / "genesis_alpha" / "sign_graph.py",
    _here.parent / "code" / "genesis_alpha" / "sign_graph.py",
]
_source = next((p for p in _candidates if p.is_file()), None)
if _source is None:
    raise FileNotFoundError("sign_graph.py not found beside test or under code/genesis_alpha")

_spec = spec_from_file_location("genesis_sign_graph_under_test", _source)
assert _spec is not None and _spec.loader is not None
_module = module_from_spec(_spec)
sys.modules[_spec.name] = _module
_spec.loader.exec_module(_module)
GaugeWitness = _module.GaugeWitness
OddCycleWitness = _module.OddCycleWitness
SignedRewrite = _module.SignedRewrite
classify_matrix_sign_gauge = _module.classify_matrix_sign_gauge
classify_sign_graph = _module.classify_sign_graph
matrix_sign_graph = _module.matrix_sign_graph
verify_gauge = _module.verify_gauge
verify_odd_cycle = _module.verify_odd_cycle


class SignGraphTests(unittest.TestCase):
    def test_presentation_swap_is_gauge_exact_but_negative_quotient_loop_is_not(self) -> None:
        # An ordered two-presentation swap can be gauged at the presentation level.
        presentations = ("r0", "r1")
        swap = (SignedRewrite("r0", "r1", 1),)
        result = classify_sign_graph(presentations, swap)
        self.assertIsInstance(result, GaugeWitness)
        self.assertTrue(verify_gauge(presentations, swap, result))
        self.assertNotEqual(result.bits[0], result.bits[1])

        # A chosen B(C2)-type one-object carrier can retain an odd swap loop.
        # It is NOT the canonical quotient or action groupoid of this free swap.
        # That added loop cannot be gauged by a scalar on one node.
        quotient = ("[r0]=[r1]",)
        loop = (SignedRewrite(quotient[0], quotient[0], 1),)
        blocked = classify_sign_graph(quotient, loop)
        self.assertIsInstance(blocked, OddCycleWitness)
        self.assertTrue(verify_odd_cycle(quotient, loop, blocked))

        # The bosonic/trivial-character control has no odd holonomy.
        boson = (SignedRewrite(quotient[0], quotient[0], 0),)
        self.assertIsInstance(classify_sign_graph(quotient, boson), GaugeWitness)

    def test_odd_triangle_and_gaugeable_matrix_have_distinct_receipts(self) -> None:
        odd_triangle = ((0, 1, -1), (1, 0, -1), (-1, -1, 0))
        result = classify_matrix_sign_gauge(odd_triangle)
        vertices, edges = matrix_sign_graph(odd_triangle)
        self.assertIsInstance(result, OddCycleWitness)
        self.assertTrue(verify_odd_cycle(vertices, edges, result))
        self.assertFalse(verify_odd_cycle(vertices, edges, OddCycleWitness(((0, "0", "1"),))))

        gaugeable = ((0, Fraction(1, 2), -1), (Fraction(1, 2), 0, 2), (-1, 2, 0))
        result = classify_matrix_sign_gauge(gaugeable)
        vertices, edges = matrix_sign_graph(gaugeable)
        self.assertIsInstance(result, GaugeWitness)
        self.assertTrue(verify_gauge(vertices, edges, result))
        for i in range(3):
            for j in range(i + 1, 3):
                transformed = (-1) ** (result.bits[i] ^ result.bits[j]) * gaugeable[i][j]
                self.assertLessEqual(transformed, 0)

    def test_exact_input_and_carrier_checks(self) -> None:
        with self.assertRaisesRegex(ValueError, "exact"):
            matrix_sign_graph(((0, 0.5), (0.5, 0)))
        with self.assertRaisesRegex(ValueError, "symmetric"):
            matrix_sign_graph(((0, 1), (-1, 0)))
        with self.assertRaisesRegex(ValueError, "outside"):
            classify_sign_graph(("a",), (SignedRewrite("a", "b", 1),))
        with self.assertRaisesRegex(ValueError, "parity"):
            classify_sign_graph(("a",), (SignedRewrite("a", "a", True),))
        with self.assertRaisesRegex(ValueError, "distinct strings"):
            classify_sign_graph((["unhashable"],), ())
        self.assertFalse(verify_odd_cycle(("a",), (SignedRewrite("a", "a", 1),), OddCycleWitness(((),))))


if __name__ == "__main__":
    unittest.main()


