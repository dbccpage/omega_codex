# code bundle for atlas/archive/080_projection_obstruction/080_certified_adaptive_quantum_dynamics

Part 1. Unique sources: 33.

## `atlas/archive/080_projection_obstruction/080_certified_adaptive_quantum_dynamics/verify_deposit.py.md`

- original: `atlas/archive/080_projection_obstruction/080_certified_adaptive_quantum_dynamics/verify_deposit.py`
- sha256: `bffc6cb6ee3cc6e2236f48088e61903d073bd9b420883e5e866580c0bc682efa`
- words: 1237

```python
#!/usr/bin/env python3
"""Self-contained verification script for Paper 1 (certified_adaptive_quantum_dynamics).

Audits cryptographic checksums (SHA256SUMS), Zenodo deposit metadata (.zenodo.json),
claim ledger mappings, executes the non-vacuous pytest suite with coverage,
and builds the Lean 4 formalization.

AuthorityEffect: None.
"""

import argparse
import ast
import re
import tempfile
from pathlib import Path
import hashlib
import json
import os
import subprocess
import sys

from scripts.rebuild_release import ARCHIVE_NAME, verify_release


REQUIRED_FILES = ['.gitignore', '.zenodo.json', 'certified_adaptive_quantum_dynamics.aux', 'certified_adaptive_quantum_dynamics.log', 'certified_adaptive_quantum_dynamics.md', 'certified_adaptive_quantum_dynamics.pdf', 'certified_adaptive_quantum_dynamics.tex', '033_certified_adaptive_quantum_dynamics_change_log.md', '033_certified_adaptive_quantum_dynamics_claim_ledger.md', 'LICENSE', 'LICENSE-CODE', 'MANIFEST.sha256', 'README.md', 'SHA256SUMS', 'claim_ledger.yaml', 'code/caqd/__init__.py', 'code/caqd/adaptive.py', 'code/caqd/bounds.py', 'code/caqd/dynamics.py', 'code/caqd/residuals.py', 'code/caqd/spin_chains.py', 'code/pyproject.toml', 'code/tests/__init__.py', 'code/tests/conftest.py', 'code/tests/test_adaptive.py', 'code/tests/test_bounds.py', 'code/tests/test_causal_adaptive_dynamics.py', 'code/tests/test_coverage_edge_cases.py', 'code/tests/test_dynamics.py', 'code/tests/test_e2e_scenarios.py', 'code/tests/test_numerical_refusal.py', 'code/tests/test_release_integrity.py', 'code/tests/test_residuals.py', 'code/tests/test_review_regressions.py', 'code/tests/test_spin_chains.py', 'jupyter_notebooks/001_reviewer_adaptive_quantum.ipynb', 'lean4/CAQD.lean', 'lean4/CAQD/AxiomAudit.lean', 'lean4/CAQD/Core.lean', 'lean4/CAQD/Duhamel.lean', 'lean4/CAQD/ErrorBound.lean', 'lean4/CAQD/LocalDecomposition.lean', 'lean4/CAQD/ShortTimeRate.lean', 'lean4/README.md', 'lean4/axiom_report.txt', 'lean4/lake-manifest.json', 'lean4/lakefile.lean', 'lean4/lean-toolchain', 'review_observations.json', 'review_report.md', 'scripts/build_paper_artifacts.py', 'scripts/obstruction-preamble.tex', 'scripts/rebuild_release.py', 'scripts/replay_notebook.py', 'scripts/reproduce_review.py', 'tools/rebuild_release.py', 'verify_deposit.py', 'zenodo_metadata.json']

def log(msg: str) -> None:
    print(f"[VERIFY-DEPOSIT] {msg}")


def check_sha256(paper_dir) -> bool:
    """Check the entire declared inventory, rejecting empty or malformed manifests."""
    base = Path(paper_dir).resolve()
    expected = set(REQUIRED_FILES) - {"SHA256SUMS"}
    seen = set()
    try:
        lines = (base / "SHA256SUMS").read_text(encoding="utf-8").splitlines()
        for line in lines:
            if not line.strip() or line.startswith("#"):
                continue
            match = re.fullmatch(r"([0-9a-f]{64})  (.+)", line)
            if match is None:
                raise ValueError("Malformed checksum record")
            digest, relative = match.groups()
            if relative not in expected or relative in seen:
                raise ValueError(f"Unexpected or duplicate manifest path: {relative}")
            target = (base / relative).resolve()
            if not target.is_relative_to(base) or not target.is_file():
                raise ValueError(f"Missing or escaping file: {relative}")
            if hashlib.sha256(target.read_bytes()).hexdigest() != digest:
                raise ValueError(f"Hash mismatch: {relative}")
            seen.add(relative)
        if not expected or seen != expected:
            raise ValueError(f"Manifest inventory mismatch; missing: {sorted(expected - seen)}")
    except (OSError, ValueError) as exc:
        print(f"FAIL: {exc}")
        return False
    print(f"OK: all {len(seen)} declared package hashes match")
    return True


def check_zenodo_metadata(paper_dir: Path) -> bool:
    """Check aligned deposit metadata, declared licenses, and package version."""
    zenodo_file = paper_dir / ".zenodo.json"
    if not zenodo_file.exists():
        log("FAIL: .zenodo.json not found.")
        return False

    try:
        with open(zenodo_file, "r", encoding="utf-8") as f:
            data = json.load(f)
    except Exception as e:
        log(f"FAIL: JSON parse error in .zenodo.json: {e}")
        return False

    required_keys = ["title", "description", "creators", "access_right", "license", "keywords"]
    for k in required_keys:
        if k not in data or not data[k]:
            log(f"FAIL: Missing required Zenodo field: {k}")
            return False

    try:
        companion = json.loads((paper_dir / "zenodo_metadata.json").read_text(encoding="utf-8"))
        shared = [*required_keys, "version", "publication_date", "upload_type", "publication_type"]
        if any(data.get(key) != companion.get(key) for key in shared):
            raise ValueError("deposit metadata files disagree")
        if data["license"] != "cc-by-4.0" or data["publication_type"] != "preprint":
            raise ValueError("unexpected document license or publication type")
        if "HEURISTIC_UNCERTIFIED" not in data["description"]:
            raise ValueError("numerical certification scope missing from description")
        if {item["id"] for item in companion["rights"]} != {"cc-by-4.0", "apache-2.0"}:
            raise ValueError("rights must match LICENSE and LICENSE-CODE")
        init_tree = ast.parse((paper_dir / "code/caqd/__init__.py").read_text(encoding="utf-8"))
        init_version = next(ast.literal_eval(node.value) for node in init_tree.body
                            if isinstance(node, ast.Assign)
                            and any(isinstance(t, ast.Name) and t.id == "__version__" for t in node.targets))
        project = (paper_dir / "code/pyproject.toml").read_text(encoding="utf-8")
        project_version = re.search(r'^version = "([^"]+)"$', project, re.M).group(1)
        if init_version != project_version or data["version"] != project_version:
            raise ValueError("package and deposit versions disagree")
        if 'license = { text = "Apache-2.0" }' not in project:
            raise ValueError("project license declaration disagrees")
        if "Apache License" not in (paper_dir / "LICENSE-CODE").read_text(encoding="utf-8"):
            raise ValueError("code license file disagrees")
    except (OSError, ValueError, KeyError, TypeError, StopIteration, AttributeError) as exc:
        log(f"FAIL: metadata consistency: {exc}")
        return False
    log("OK: deposit descriptions, authors, licenses, and versions agree.")
    return True


def check_claim_ledger(paper_dir) -> bool:
    """Check stable IDs and real source/test associations; not proof entailment."""
    base = Path(paper_dir)
    try:
        import yaml
        data = yaml.safe_load((base / "claim_ledger.yaml").read_text(encoding="utf-8"))
        claims = data["claims"]
        ids = [claim.get("id", claim.get("claim_id")) for claim in claims]
        markdown = (base / "033_certified_adaptive_quantum_dynamics_claim_ledger.md").read_text(encoding="utf-8")
        manuscript = (base / "certified_adaptive_quantum_dynamics.md").read_text(encoding="utf-8")
        expected = [f"PO033-C{i}" for i in range(1, 7)]
        if len(ids) != len(set(ids)) or set(ids) != set(expected):
            raise ValueError("Missing, duplicate, or unexpected claim IDs")
        if any(re.search(r"(?<![A-Za-z0-9_-])" + re.escape(cid) + r"(?![A-Za-z0-9_-])", markdown) is None for cid in ids):
            raise ValueError("Claim ID missing from Markdown ledger")
        for claim in claims:
            if claim["id"] not in manuscript or not claim["status"] or not claim["assumptions"]:
                raise ValueError("claim scope or manuscript association missing")
            evidence = claim.get("code_evidence")
            if evidence:
                module = evidence["module"]
                module_file = base / "code" / (module.replace(".", "/") + ".py")
                definitions = {node.name for node in ast.walk(ast.parse(module_file.read_text(encoding="utf-8")))
                               if isinstance(node, (ast.FunctionDef, ast.ClassDef))}
                if not set(evidence["functions"]) <= definitions:
                    raise ValueError(f"unknown function in {module}")
                for selector in evidence["tests"]:
                    path, function = selector.split("::")
                    target = (base / "code" / path).resolve()
                    if not target.is_relative_to((base / "code/tests").resolve()):
                        raise ValueError("escaping test mapping")
                    names = {node.name for node in ast.walk(ast.parse(target.read_text(encoding="utf-8")))
                             if isinstance(node, ast.FunctionDef)}
                    if function not in names:
                        raise ValueError(f"unknown test selector: {selector}")
            formal = claim.get("lean4_formalization")
            if formal:
                source = (base / "lean4" / (formal["module"].replace(".", "/") + ".lean")).read_text(encoding="utf-8")
                if not formal["scope"] or not formal["audit_status"]:
                    raise ValueError("Lean scope or audit provenance missing")
                for theorem in formal["theorems"]:
                    if re.search(r"\btheorem\s+" + re.escape(theorem) + r"\b", source) is None:
                        raise ValueError(f"unknown Lean theorem: {theorem}")
    except Exception as exc:
        print(f"FAIL: claim ledger structure: {exc}")
        return False
    print("OK: six claim IDs and source/test associations agree; no semantic entailment check")
    return True


def run_pytest(paper_dir) -> bool:
    """Run package tests with an enforced coverage threshold and isolated scratch."""
    with tempfile.TemporaryDirectory(prefix="coda-caqd-verify-") as scratch:
        env = dict(os.environ, PYTHONDONTWRITEBYTECODE="1", OPENBLAS_NUM_THREADS="1", OMP_NUM_THREADS="1",
                   COVERAGE_FILE=str(Path(scratch) / ".coverage"))
        cmd = [sys.executable, "-m", "pytest", "-q",
               "-p", "no:cacheprovider", "--basetemp=" + str(Path(scratch) / "pytest"),
               "--cov=caqd", "--cov-report=term", "--cov-fail-under=95"]
        result = subprocess.run(cmd, cwd=Path(paper_dir) / "code", env=env,
                                capture_output=True, text=True, encoding="utf-8", errors="replace")
        print(result.stdout)
        if result.returncode:
            print(result.stderr)
        return result.returncode == 0


def run_lake(paper_dir) -> bool:
    """Build from the package root; a stored report is not a live proof audit."""
    try:
        result = subprocess.run(["lake", "build"], cwd=Path(paper_dir) / "lean4",
                                capture_output=True, text=True, encoding="utf-8", errors="replace")
    except OSError as exc:
        print(f"FAIL: Lean unavailable: {exc}")
        return False
    output = result.stdout + result.stderr
    print(output)
    if result.returncode or "sorryAx" in output or "declaration uses 'sorry'" in output:
        return False
    audit = subprocess.run(["lake", "env", "lean", "CAQD/AxiomAudit.lean"],
                           cwd=Path(paper_dir) / "lean4", capture_output=True, text=True,
                           encoding="utf-8", errors="replace")
    audit_output = audit.stdout + audit.stderr
    print(audit_output)
    selectors = re.findall(r"#print axioms (CAQD\.\w+)", (Path(paper_dir) / "lean4/CAQD/AxiomAudit.lean").read_text())
    if (audit.returncode or "sorryAx" in audit_output
            or any(f"'{name}'" not in audit_output for name in selectors)):
        return False
    print("OK: fresh Lean build and axiom audit; conditional scope is recorded in the ledger")
    return True


def check_artifact_association(paper_dir: Path) -> bool:
    """Check the recorded source digest, not mathematical correctness or layout."""
    digest = hashlib.sha256((paper_dir / "certified_adaptive_quantum_dynamics.md").read_bytes()).hexdigest()
    marker = "manuscript-sha256:" + digest
    try:
        tex = (paper_dir / "certified_adaptive_quantum_dynamics.tex").read_text(encoding="utf-8")
        if marker not in tex:
            raise ValueError("TeX source digest differs from manuscript")
        info = subprocess.run(["pdfinfo", str(paper_dir / "certified_adaptive_quantum_dynamics.pdf")],
                              capture_output=True, text=True, check=True)
        if marker not in info.stdout:
            raise ValueError("PDF source digest differs from manuscript")
    except (OSError, ValueError, subprocess.CalledProcessError) as exc:
        log(f"FAIL: artifact association: {exc}")
        return False
    log("OK: TeX and PDF carry the canonical manuscript digest; layout requires visual review")
    return True


def run_review_replays(paper_dir: Path) -> bool:
    env = dict(os.environ, PYTHONDONTWRITEBYTECODE="1", MPLBACKEND="Agg",
               OPENBLAS_NUM_THREADS="1", OMP_NUM_THREADS="1")
    for args in [("scripts/reproduce_review.py", "--check"),
                 ("scripts/replay_notebook.py",),
                 ("scripts/replay_notebook.py", "--from-notebook-dir")]:
        process = subprocess.run([sys.executable, *args], cwd=paper_dir, env=env,
                                 capture_output=True, text=True, encoding="utf-8", errors="replace")
        print(process.stdout)
        if process.returncode:
            print(process.stderr)
            return False
    return True


def main() -> int:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--skip-lean", action="store_true", help="Explicit scoped verification without a fresh Lean build/audit")
    parser.add_argument("--extracted", action="store_true", help="Verify the extracted payload without its outer ZIP")
    args = parser.parse_args()
    paper_dir = Path(__file__).resolve().parent
    log(f"Starting deposit verification in: {paper_dir}")

    step1 = check_zenodo_metadata(paper_dir)
    step2 = check_claim_ledger(paper_dir)
    step3 = run_pytest(paper_dir)
    if args.skip_lean:
        log("SKIPPED: fresh Lean build and axiom audit (--skip-lean explicitly selected)")
        step4 = True
    else:
        step4 = run_lake(paper_dir)
    step5 = check_sha256(paper_dir)
    step6 = verify_release(paper_dir, None if args.extracted else paper_dir / ARCHIVE_NAME)
    step7 = check_artifact_association(paper_dir)
    step8 = run_review_replays(paper_dir)

    all_passed = all((step1, step2, step3, step4, step5, step6, step7, step8))
    if all_passed:
        scope = "Lean SKIPPED; " if args.skip_lean else "fresh conditional Lean checks included; "
        log(f"SUCCESS: Scoped package checks passed ({scope}not numerical certification or publication sign-off).")
        return 0
    else:
        log("FAILURE: One or more deposit checks failed.")
        return 1


if __name__ == "__main__":
    sys.stdout.reconfigure(encoding="utf-8", errors="replace")
    sys.stderr.reconfigure(encoding="utf-8", errors="replace")
    sys.exit(main())

```

## `atlas/archive/080_projection_obstruction/080_certified_adaptive_quantum_dynamics/code/caqd/adaptive.py.md`

- original: `atlas/archive/080_projection_obstruction/080_certified_adaptive_quantum_dynamics/code/caqd/adaptive.py`
- sha256: `7aa95fac936e32d2a07d43665bd3035595435b5352e4a971b4a678854c0a3dba`
- words: 2323

```python
"""Certified Adaptive Quantum Dynamics (CAQD) solver.

Dynamically allocates variational degrees of freedom by cluster merging
based on local projection residuals nu_e(t),
using a heuristic target tolerance; sampled residuals do not certify the trajectory error.

AuthorityEffect: None.
"""

from __future__ import annotations

from typing import Dict, List, Sequence, Tuple
import numpy as np
import scipy.linalg

from caqd.dynamics import SimulationResult
from caqd.residuals import compute_edge_residual
from caqd.spin_chains import (
    SpinChainModel,
    operator_norm,
    partial_trace,
    validate_times,
    validate_density_matrix,
)


class QuantumCluster:
    """Represents a coherent subsystem of sites in the partitioned quantum lattice."""
    def __init__(self, sites: Sequence[int], rho: np.ndarray):
        raw_sites = list(sites)
        if (not raw_sites or len(set(raw_sites)) != len(raw_sites)
                or any(not isinstance(s, (int, np.integer)) or isinstance(s, bool) or s < 0 for s in raw_sites)):
            raise ValueError("cluster sites must be distinct nonnegative integer indices")
        self.sites = sorted(raw_sites)
        self.dim = 2 ** len(self.sites)
        self.rho = validate_density_matrix(rho, self.dim)
        if raw_sites != self.sites:
            k = len(raw_sites)
            perm = [raw_sites.index(site) for site in self.sites]
            self.rho = self.rho.reshape([2] * (2*k)).transpose(perm + [i+k for i in perm]).reshape((self.dim, self.dim))

    def contains_site(self, site: int) -> bool:
        return site in self.sites

    def local_index(self, site: int) -> int:
        return self.sites.index(site)

    def single_site_marginal(self, site: int) -> np.ndarray:
        """Extract 2x2 density matrix for a specific qubit site within this cluster."""
        idx = self.local_index(site)
        return partial_trace(self.rho, [idx], len(self.sites))


def _merge_clusters(c1: QuantumCluster, c2: QuantumCluster) -> QuantumCluster:
    """Merge two clusters into a single joint cluster with tensor product state."""
    if set(c1.sites) & set(c2.sites):
        raise ValueError("cannot merge overlapping clusters")
    # To keep canonical site ordering, determine permutation if necessary
    all_sites = sorted(c1.sites + c2.sites)
    
    # Form raw kron rho_c1 (x) rho_c2
    raw_rho = np.kron(c1.rho, c2.rho)
    
    # Re-order qubits if c1.sites and c2.sites are interleaved
    raw_sites = c1.sites + c2.sites
    if raw_sites != all_sites:
        k = len(all_sites)
        perm = [raw_sites.index(s) for s in all_sites]
        # Reshape to (2, 2, ..., 2, 2, ...) and transpose
        tensor = raw_rho.reshape([2] * (2 * k))
        # permute rows and cols
        transpose_axes = perm + [p + k for p in perm]
        tensor = np.transpose(tensor, axes=transpose_axes)
        raw_rho = tensor.reshape((2**k, 2**k))
        
    return QuantumCluster(all_sites, raw_rho)


def _build_cluster_effective_h(
    cluster: QuantumCluster,
    clusters: List[QuantumCluster],
    model: SpinChainModel,
) -> np.ndarray:
    """Build effective Hamiltonian for cluster including internal interactions and mean fields."""
    k = len(cluster.sites)
    dim = 2 ** k
    h_eff = np.zeros((dim, dim), dtype=complex)
    
    # 1. 1-local terms inside cluster
    for site in cluster.sites:
        for t1 in model.get_terms_for_site(site):
            loc_idx = cluster.local_index(site)
            h_eff += _embed_single_site_op(t1.matrix, loc_idx, k)
            
    # 2. 2-local terms
    for edge in model.edges:
        s1, s2 = edge
        in1 = cluster.contains_site(s1)
        in2 = cluster.contains_site(s2)
        
        terms = model.get_terms_for_edge(edge)
        if not terms:
            continue
        h_edge = sum((t.matrix for t in terms), np.zeros((4, 4), dtype=complex))
        
        if in1 and in2:
            # Fully internal to this cluster: exact 2-body interaction
            loc1 = cluster.local_index(s1)
            loc2 = cluster.local_index(s2)
            h_eff += _embed_two_site_op(h_edge, loc1, loc2, k)
        elif in1 and not in2:
            # Boundary interaction: contract with marginal of s2 from its containing cluster
            c_other = next(c for c in clusters if c.contains_site(s2))
            rho_s2 = c_other.single_site_marginal(s2)
            # Contract second site of h_edge
            t_tensor = h_edge.reshape((2, 2, 2, 2))
            m_s1 = np.einsum("abcd,db->ac", t_tensor, rho_s2)
            loc1 = cluster.local_index(s1)
            h_eff += _embed_single_site_op(m_s1, loc1, k)
        elif in2 and not in1:
            # Boundary interaction: contract with marginal of s1
            c_other = next(c for c in clusters if c.contains_site(s1))
            rho_s1 = c_other.single_site_marginal(s1)
            t_tensor = h_edge.reshape((2, 2, 2, 2))
            m_s2 = np.einsum("abcd,ca->bd", t_tensor, rho_s1)
            loc2 = cluster.local_index(s2)
            h_eff += _embed_single_site_op(m_s2, loc2, k)
            
    return h_eff


def _embed_single_site_op(op: np.ndarray, loc_idx: int, k: int) -> np.ndarray:
    """Embed 2x2 operator at loc_idx in a k-qubit cluster."""
    I2 = np.eye(2, dtype=complex)
    res = np.array([[1.0]], dtype=complex)
    for i in range(k):
        curr = op if i == loc_idx else I2
        res = np.kron(res, curr)
    return res


def _embed_two_site_op(op4: np.ndarray, loc1: int, loc2: int, k: int) -> np.ndarray:
    """Embed 4x4 two-site operator acting on (loc1, loc2) in a k-qubit cluster."""
    I2 = np.eye(2, dtype=complex)
    if loc1 > loc2:
        loc1, loc2 = loc2, loc1
        # Swap sites in 4x4 matrix
        tensor = op4.reshape((2, 2, 2, 2))
        tensor = np.transpose(tensor, (1, 0, 3, 2))
        op4 = tensor.reshape((4, 4))
        
    # Full embedding via Kronecker product with canonical transposition
    full = np.zeros((2**k, 2**k), dtype=complex)
    # Decompose op4 into sum of tensor products of single-qubit matrices
    paulis = [np.eye(2, dtype=complex),
              np.array([[0, 1], [1, 0]], dtype=complex),
              np.array([[0, -1j], [1j, 0]], dtype=complex),
              np.array([[1, 0], [0, -1]], dtype=complex)]
    for p1 in paulis:
        for p2 in paulis:
            basis_op = np.kron(p1, p2)
            coeff = 0.25 * np.trace(basis_op.conj().T @ op4)
            if coeff != 0:
                term = np.array([[1.0]], dtype=complex)
                for i in range(k):
                    if i == loc1:
                        term = np.kron(term, p1)
                    elif i == loc2:
                        term = np.kron(term, p2)
                    else:
                        term = np.kron(term, I2)
                full += coeff * term
    return full


def _cluster_residual_rates(model: SpinChainModel, clusters: List[QuantumCluster]) -> Dict[Tuple[int, int], float]:
    """Sample boundary normal residuals on full cluster factors, not site marginals.

    Internally correlated clusters can have maximally mixed boundary marginals
    while their full boundary commutator is nonzero. Use the same bipartite
    retraction on the cluster density matrices and the embedded edge operator.
    """
    rates = {}
    for edge in model.edges:
        a, b = edge
        c_a = next(c for c in clusters if c.contains_site(a))
        c_b = next(c for c in clusters if c.contains_site(b))
        terms = model.get_terms_for_edge(edge)
        if c_a is c_b or not terms:
            rates[edge] = 0.0
            continue
        h_ab = sum((t.matrix for t in terms), np.zeros((4, 4), dtype=complex))
        size_a, size_b = len(c_a.sites), len(c_b.sites)
        h_cluster = _embed_two_site_op(h_ab, c_a.local_index(a),
                                      size_a + c_b.local_index(b), size_a + size_b)
        _, rate = compute_edge_residual(c_a.rho, c_b.rho, h_cluster, c_a.dim, c_b.dim)
        rates[edge] = rate
    return rates


def compute_edge_hop_distance(
    model: SpinChainModel,
    edge: Tuple[int, int],
    source_sites: Sequence[int],
) -> int:
    """Compute minimum graph hop distance from edge vertices to declared source sites."""
    if not source_sites:
        return 0
    N = model.num_sites
    adj: Dict[int, List[int]] = {i: [] for i in range(N)}
    for u, v in model.edges:
        adj[u].append(v)
        adj[v].append(u)

    distances: Dict[int, int] = {}
    queue = [int(s) for s in source_sites]
    for s in queue:
        distances[s] = 0

    head = 0
    while head < len(queue):
        curr = queue[head]
        head += 1
        d_curr = distances[curr]
        for neighbor in adj.get(curr, []):
            if neighbor not in distances:
                distances[neighbor] = d_curr + 1
                queue.append(neighbor)

    u, v = edge
    return min(distances.get(u, N), distances.get(v, N))


def is_edge_in_causal_cone(
    model: SpinChainModel,
    edge: Tuple[int, int],
    source_sites: Sequence[int],
    current_time: float,
    v_lr: float,
    causal_margin: float = 0.0,
) -> bool:
    """Determine whether edge lies within the forward causal light cone r <= v_LR * t + margin."""
    if isinstance(v_lr, bool) or not isinstance(v_lr, (int, float, np.number)) or not np.isfinite(v_lr) or v_lr <= 0.0:
        raise ValueError("v_lr must be a positive finite real")
    if isinstance(current_time, bool) or not isinstance(current_time, (int, float, np.number)) or not np.isfinite(current_time) or current_time < 0.0:
        raise ValueError("current_time must be a nonnegative finite real")
    if isinstance(causal_margin, bool) or not isinstance(causal_margin, (int, float, np.number)) or not np.isfinite(causal_margin) or causal_margin < 0.0:
        raise ValueError("causal_margin must be a nonnegative finite real")
    if not source_sites:
        return True
    dist = compute_edge_hop_distance(model, edge, source_sites)
    r_light = float(v_lr) * float(current_time) + float(causal_margin)
    return bool(dist <= r_light)


def evaluate_causal_envelope_metrics(
    result: SimulationResult,
    model: SpinChainModel,
    source_sites: Sequence[int],
    v_lr: float,
    causal_margin: float = 0.0,
) -> Dict[str, float | int | bool]:
    """Audit adaptive trajectory to verify absence of acausal merges outside the light cone."""
    if isinstance(v_lr, bool) or not isinstance(v_lr, (int, float, np.number)) or not np.isfinite(v_lr) or v_lr <= 0.0:
        raise ValueError("v_lr must be a positive finite real")
    if isinstance(causal_margin, bool) or not isinstance(causal_margin, (int, float, np.number)) or not np.isfinite(causal_margin) or causal_margin < 0.0:
        raise ValueError("causal_margin must be a nonnegative finite real")
    spacelike_merges = 0
    max_spacelike_res = 0.0

    cluster_hist = result.metadata.get("cluster_history", [])
    times = result.times

    for step_idx, t in enumerate(times):
        r_cone = float(v_lr) * float(t) + float(causal_margin)
        clusters_at_t = cluster_hist[step_idx] if step_idx < len(cluster_hist) else []
        for edge in model.edges:
            dist = compute_edge_hop_distance(model, edge, source_sites)
            if dist > r_cone:
                res_val = float(result.residuals[edge][step_idx])
                if res_val > max_spacelike_res:
                    max_spacelike_res = res_val
                for c in clusters_at_t:
                    if edge[0] in c and edge[1] in c:
                        spacelike_merges += 1
                        break

    return {
        "spacelike_merges_count": spacelike_merges,
        "max_spacelike_residual": max_spacelike_res,
        "causal_purity_verified": bool(spacelike_merges == 0),
    }


def evolve_adaptive(
    model: SpinChainModel,
    rho0: np.ndarray | Sequence[np.ndarray],
    obs_dict: Dict[str, np.ndarray] | Sequence[np.ndarray] | None = None,
    t_span: Sequence[float] = (0.0, 0.1, 0.2, 0.5, 1.0),
    tol: float = 0.2,
    max_bond: int = 4,
    refine_threshold: float = 0.05,
    v_lr: float | None = None,
    source_sites: Sequence[int] | None = None,
    causal_margin: float = 0.0,
) -> SimulationResult:
    """Execute Certified Adaptive Quantum Dynamics (CAQD) simulation.
    
    Dynamically identifies bottleneck entanglement cuts where local defect rate
    nu_e = ||n_e||_1 is large, and adaptively refines the variational manifold
    by merging clusters across those edges. The target is heuristic; this finite
    implementation does not certify B_O(t) <= tol or integration error.
    
    Args:
        model: SpinChainModel instance.
        rho0: Initial state (full density matrix or single-site marginals).
        obs_dict: Dictionary or sequence of physical observables.
        t_span: Evaluation time sequence.
        tol: Target observable error tolerance epsilon.
        max_bond: Maximum allowed cluster size (in number of qubits) during adaptation.
        refine_threshold: Local rate threshold triggering proactive bond expansion.
        v_lr: Optional Lieb-Robinson velocity enforcing causal cone refinement.
        source_sites: Optional sequence of perturbation/source site indices.
        causal_margin: Optional distance buffer added to the causal light-cone radius.
        
    Returns:
        SimulationResult containing adaptive trajectory, observables, and error bounds.
    """
    times = validate_times(t_span)
    N = model.num_sites
    if not isinstance(max_bond, (int, np.integer)) or isinstance(max_bond, bool) or max_bond < 1:
        raise ValueError("max_bond must be a positive integer cluster-size ceiling")
    if not np.isfinite(tol) or tol < 0 or not np.isfinite(refine_threshold) or refine_threshold < 0:
        raise ValueError("tol and refine_threshold must be finite and nonnegative")
    if v_lr is not None:
        if isinstance(v_lr, bool) or not isinstance(v_lr, (int, float, np.number)) or not np.isfinite(v_lr) or v_lr <= 0.0:
            raise ValueError("v_lr must be a positive finite real")
        v_lr = float(v_lr)
    if source_sites is not None:
        raw_sources = list(source_sites)
        if any(isinstance(s, bool) or not isinstance(s, (int, np.integer)) or not (0 <= s < N) for s in raw_sources):
            raise ValueError("source_sites must be integers in range [0, N-1]")
        source_sites = sorted(set(raw_sources))
    if isinstance(causal_margin, bool) or not isinstance(causal_margin, (int, float, np.number)) or not np.isfinite(causal_margin) or causal_margin < 0:
        raise ValueError("causal_margin must be a nonnegative finite real")
    causal_margin = float(causal_margin)
    
    # Format observables
    if obs_dict is None:
        obs_map: Dict[str, np.ndarray] = {}
    elif isinstance(obs_dict, (list, tuple)):
        obs_map = {f"obs_{i}": np.array(o, dtype=complex) for i, o in enumerate(obs_dict)}
    else:
        obs_map = {k: np.array(v, dtype=complex) for k, v in obs_dict.items()}
        
    max_obs_norm = max([operator_norm(o) for o in obs_map.values()], default=1.0)
    
    # Initialize clusters: initially each site is an independent cluster (chi=1)
    if isinstance(rho0, np.ndarray) and rho0.shape == (2**N, 2**N):
        rho0 = validate_density_matrix(rho0, model.dim)
        init_marginals = [partial_trace(rho0, [i], N) for i in range(N)]
        product = np.array([[1.0]], dtype=complex)
        for marginal in init_marginals:
            product = np.kron(product, marginal)
        if not np.allclose(rho0, product, atol=1e-10, rtol=1e-10):
            raise ValueError("Product-state initialization required; correlated rho0 would introduce unaccounted initial error.")
    elif isinstance(rho0, (list, tuple)) and len(rho0) == N:
        init_marginals = [np.array(m, dtype=complex) for m in rho0]
    else:
        raise ValueError("rho0 must be full state (2^N, 2^N) or list of N single-site density matrices.")
        
    clusters: List[QuantumCluster] = [QuantumCluster([i], init_marginals[i]) for i in range(N)]
    
    states: List[np.ndarray] = []
    obs_trajs: Dict[str, List[float]] = {name: [] for name in obs_map}
    residual_history: Dict[Tuple[int, int], List[float]] = {e: [] for e in model.edges}
    total_rates_list: List[float] = []
    cluster_history: List[List[List[int]]] = []
    
    current_time = times[0]
    cumulative_integral = 0.0
    integral_history: List[float] = []
    incoming_rate_history: List[float] = []
    prev_outgoing_rate = 0.0

    for target_time in times:
        dt = target_time - current_time

        # Advance the previous partition first. All effective Hamiltonians use
        # the same pre-substep state so arbitrary cluster order cannot bias it.
        if dt > 0:
            # Avoid an extra substep caused solely by translating a time grid
            # (e.g. 2.1 - 2.0 is slightly larger than 0.1 in binary arithmetic).
            n_substeps = max(2, int(np.ceil(dt / 0.005 - 1e-12)))
            sub_dt = dt / n_substeps
            for _ in range(n_substeps):
                effective_h = [_build_cluster_effective_h(c, clusters, model) for c in clusters]
                for c, h_eff in zip(clusters, effective_h):
                    u = scipy.linalg.expm(-1.0j * h_eff * sub_dt)
                    c.rho = u @ c.rho @ u.conj().T
                    c.rho = 0.5 * (c.rho + c.rho.conj().T)
                    c.rho /= np.real(np.trace(c.rho))
        current_time = target_time

        # Incoming rate belongs to this time and the partition used over the
        # preceding interval. A merge must not erase its accumulated estimate.
        edge_rates = _cluster_residual_rates(model, clusters)
        incoming_rate = float(sum(edge_rates.values()))
        if dt > 0:
            cumulative_integral += 0.5 * (prev_outgoing_rate + incoming_rate) * dt
        incoming_rate_history.append(incoming_rate)
        integral_history.append(cumulative_integral)

        horizon_remaining = times[-1] - target_time
        predicted = max_obs_norm * (cumulative_integral + incoming_rate * horizon_remaining)
        if predicted > tol or max(edge_rates.values(), default=0.0) > refine_threshold:
            # A blocked strongest edge must not hide a feasible weaker merge.
            feasible = []
            for edge, rate in edge_rates.items():
                if v_lr is not None and source_sites is not None:
                    if not is_edge_in_causal_cone(model, edge, source_sites, target_time, v_lr, causal_margin):
                        continue
                c1 = next(c for c in clusters if c.contains_site(edge[0]))
                c2 = next(c for c in clusters if c.contains_site(edge[1]))
                if c1 is not c2 and len(c1.sites) + len(c2.sites) <= max_bond and rate > 1e-12:
                    feasible.append((rate, edge, c1, c2))
            if feasible:
                _, _, c1, c2 = max(feasible, key=lambda candidate: candidate[0])
                merged = _merge_clusters(c1, c2)
                clusters.remove(c1)
                clusters.remove(c2)
                clusters.append(merged)
                # Recompute every edge for the new partition, including other
                # edges that have become internal and changed boundary factors.
                edge_rates = _cluster_residual_rates(model, clusters)
        tot_rate = float(sum(edge_rates.values()))
        prev_outgoing_rate = tot_rate

        # Reconstruct full state representation for metrics & observables
        # Sort clusters by minimum site index
        sorted_clusters = sorted(clusters, key=lambda c: c.sites[0])
        full_rho = np.array([[1.0]], dtype=complex)
        for c in sorted_clusters:
            full_rho = np.kron(full_rho, c.rho)
            
        # Periodic/nonadjacent merges can interleave cluster site indices.
        raw_sites = [site for cluster in sorted_clusters for site in cluster.sites]
        if raw_sites != list(range(N)):
            order = [raw_sites.index(site) for site in range(N)]
            full_rho = full_rho.reshape([2] * (2 * N)).transpose(order + [i + N for i in order]).reshape((2**N, 2**N))
        states.append(full_rho)
        cluster_history.append([list(c.sites) for c in clusters])
        
        for name, O in obs_map.items():
            exp_val = float(np.real(np.trace(O @ full_rho)))
            obs_trajs[name].append(exp_val)
            
        for e in model.edges:
            residual_history[e].append(edge_rates.get(e, 0.0))
        total_rates_list.append(tot_rate)
        
    return SimulationResult(
        times=times,
        states=states,
        observables={k: np.array(v) for k, v in obs_trajs.items()},
        residuals={k: np.array(v) for k, v in residual_history.items()},
        total_rates=np.array(total_rates_list),
        method="adaptive",
        metadata={
            "cluster_history": cluster_history,
            "final_clusters": [c.sites for c in clusters],
            "max_bond": max_bond,
            "target_tolerance": tol,
            "certificate_status": "HEURISTIC_UNCERTIFIED",
            "residual_scope": "full cluster factors; sampled ideal tangent residual",
            "cumulative_residual_estimates": np.array(integral_history),
            "pre_refinement_total_rates": np.array(incoming_rate_history),
            "estimated_target_met": bool(max_obs_norm * cumulative_integral <= tol),
            "v_lr": v_lr,
            "source_sites": list(source_sites) if source_sites is not None else None,
            "causal_filtering_active": bool(v_lr is not None and source_sites is not None),
        },
    )

```

## `atlas/archive/080_projection_obstruction/080_certified_adaptive_quantum_dynamics/code/caqd/bounds.py.md`

- original: `atlas/archive/080_projection_obstruction/080_certified_adaptive_quantum_dynamics/code/caqd/bounds.py`
- sha256: `cca2b054c7091d2ee071cb6940fcff65f20e213f95ee52d17e54c7fd4b8e0aab`
- words: 1106

```python
"""Sampled estimates of the conditional analytic residual bound.

Trapezoidal quadrature and comparisons with a dense numerical reference do not
certify a continuous-time trajectory. Integration and quadrature errors are not
bounded here. Historical API names containing "certificate" are retained.

AuthorityEffect: None.
"""

from __future__ import annotations

from dataclasses import dataclass
from typing import Dict, Sequence, Tuple
import numpy as np

from caqd.dynamics import SimulationResult
from caqd.spin_chains import operator_norm


class NumericalRefusalError(ValueError):
    """Finite inputs exceeded the range of the sampled-estimate arithmetic."""


def _finite_result(value, name: str):
    if not np.all(np.isfinite(value)):
        raise NumericalRefusalError(f"{name} is not representable as a finite estimate")
    return value


def _area(left: float, right: float, start: float, stop: float) -> float:
    # Halve before adding: two finite large rates can have a finite mean even
    # when their unscaled sum overflows. No interval enclosure is implied.
    width = _finite_result(float(stop) - float(start), "interval width")
    mean = 0.5 * float(left) + 0.5 * float(right)
    return _finite_result(mean * width, "trapezoidal area")


def _nonnegative(value: float, name: str) -> float:
    result = float(value)
    if not np.isfinite(result) or result < 0:
        raise ValueError(f"{name} must be finite and nonnegative")
    return result


def _rates(values: Sequence[float]) -> np.ndarray:
    result = np.asarray(values, dtype=float)
    if result.ndim != 1 or not np.all(np.isfinite(result)) or np.any(result < 0):
        raise ValueError("rates must be a finite nonnegative one-dimensional sequence")
    return result


def _times(values: Sequence[float], length: int) -> np.ndarray:
    result = np.asarray(values, dtype=float)
    if (result.ndim != 1 or len(result) != length
            or not np.all(np.isfinite(result)) or np.any(result[1:] < result[:-1])):
        raise ValueError("times must be finite, nondecreasing, and match the rate history")
    return result


def evaluate_bound(
    residuals_history: Dict[Tuple[int, int], Sequence[float]] | Sequence[float] | np.ndarray,
    obs_norm: float,
    times: Sequence[float] | None = None,
) -> float:
    """Estimate the residual integral; this is not a numerical certificate.
    
    Args:
        residuals_history: Either a dict mapping edge (a, b) -> sequence of rates nu_e(t),
                           or an array of total instantaneous rates sum_e nu_e(t).
        obs_norm: Spectral norm ||O||_inf of the target observable.
        times: Sample times. If None, retain the legacy sum of unit-width bins.
        
    Returns:
        Scalar sampled estimate of B_O(T).
    """
    obs_norm = _nonnegative(obs_norm, "obs_norm")
    if isinstance(residuals_history, dict):
        if not residuals_history:
            total_rates = np.zeros(len(times) if times is not None else 0)
        else:
            histories = [_rates(values) for values in residuals_history.values()]
            if any(len(values) != len(histories[0]) for values in histories):
                raise ValueError("edge rate histories must have equal lengths")
            with np.errstate(over="ignore", invalid="ignore"):
                total_rates = _finite_result(np.sum(histories, axis=0), "total rates")
    else:
        total_rates = _rates(residuals_history)

    t_arr = _times(times, len(total_rates)) if times is not None else None
        
    if len(total_rates) == 0:
        return 0.0
        
    if times is None:
        # Simple rectangular sum if times not provided
        integral = _finite_result(sum(map(float, total_rates)), "residual sum")
    else:
        if len(t_arr) <= 1:
            integral = 0.0
        else:
            # Trapezoidal integration along trajectory
            integral = _finite_result(sum(
                _area(left, right, start, stop)
                for left, right, start, stop in zip(
                    total_rates[:-1], total_rates[1:], t_arr[:-1], t_arr[1:]
                )
            ), "residual integral")
            
    return _finite_result(float(obs_norm * integral), "observable estimate")


def compute_cumulative_bounds(
    sim_result: SimulationResult,
    obs: np.ndarray | float,
) -> np.ndarray:
    """Compute cumulative sampled estimates of B_O(t_k).

    Adaptive results store interval areas with the incoming rate before a merge
    and the previous outgoing rate. Reintegrating only post-merge samples would
    erase part of the estimate accumulated on the preceding partition.
    
    Args:
        sim_result: SimulationResult from variational or adaptive simulation.
        obs: Observable matrix O (to compute ||O||_inf) or float operator norm.
        
    Returns:
        1D numpy array of B_O(t_k) for k = 0, ..., K-1.
    """
    o_norm = _nonnegative(float(obs) if np.isscalar(obs) else operator_norm(obs), "obs_norm")
    total_rates = _rates(sim_result.total_rates)
    times = _times(sim_result.times, len(total_rates))

    if "cumulative_residual_estimates" in sim_result.metadata:
        integral = _rates(sim_result.metadata["cumulative_residual_estimates"])
        if (len(integral) != len(times) or np.any(np.diff(integral) < 0)
                or (len(integral) and integral[0] != 0)):
            raise ValueError("cumulative residual estimates must match times, start at zero, and be nondecreasing")
        with np.errstate(over="ignore", invalid="ignore"):
            return _finite_result(o_norm * integral, "observable estimates")
    
    if len(times) == 0:
        return np.array([])
        
    bounds = np.zeros(len(times), dtype=float)
    cumulative_integral = 0.0
    
    for i in range(1, len(times)):
        # Trapezoidal step increment
        step_area = _area(total_rates[i - 1], total_rates[i], times[i - 1], times[i])
        cumulative_integral = _finite_result(cumulative_integral + step_area, "residual integral")
        bounds[i] = _finite_result(o_norm * cumulative_integral, "observable estimate")
        
    return bounds


@dataclass
class ObservableVerification:
    """Numerical reference comparison; certified_bounds is a legacy field name."""
    name: str
    obs_norm: float
    true_errors: np.ndarray
    certified_bounds: np.ndarray
    margins: np.ndarray
    min_margin: float
    is_honest: bool
    tightness_ratios: np.ndarray
    max_tightness: float


def verify_bound_honesty(
    exact_res: SimulationResult,
    approx_res: SimulationResult,
    obs_dict: Dict[str, np.ndarray],
    tol: float = 1e-5,
) -> Dict[str, ObservableVerification]:
    """Compare sampled residual estimates with numerical reference errors.
    
    A nonnegative margin is a regression observation, not a proof or assertion.
    
    Args:
        exact_res: Exact unitary benchmark simulation.
        approx_res: Approximate (mean-field or adaptive) simulation.
        obs_dict: Dictionary of observables {"O_name": O_matrix}.
        tol: Small numerical tolerance for floating-point comparisons.
        
    Returns:
        Dictionary mapping observable name to ObservableVerification report.
    """
    tol = _nonnegative(tol, "tol")
    approx_times = _times(approx_res.times, len(approx_res.total_rates))
    exact_times = _times(exact_res.times, len(exact_res.total_rates))
    if not np.array_equal(exact_times, approx_times):
        raise ValueError("reference and approximate trajectories must use identical time grids")
    report: Dict[str, ObservableVerification] = {}
    
    for name, O in obs_dict.items():
        exact_vals = exact_res.expectation(name)
        approx_vals = approx_res.expectation(name)
        for values in (exact_vals, approx_vals):
            if (np.asarray(values).shape != approx_times.shape
                    or not np.all(np.isfinite(values))):
                raise ValueError("observable histories must be finite and match the time grid")
        with np.errstate(over="ignore", invalid="ignore"):
            true_errors = _finite_result(np.abs(exact_vals - approx_vals), "reference errors")
        
        o_norm = operator_norm(O)
        bounds = compute_cumulative_bounds(approx_res, o_norm)
        margins = bounds - true_errors
        min_margin = float(np.min(margins)) if len(margins) else 0.0
        is_honest = bool(min_margin >= -tol)
        
        # A zero estimate hides a real error. Dust within tol does not:
        # the opening sample is a zero integral before any rate is accumulated.
        with np.errstate(divide="ignore", invalid="ignore"):
            tightness = np.where(bounds > 0, true_errors / bounds,
                                 np.where(true_errors <= tol, 0.0, np.inf))
        max_tightness = float(np.max(tightness)) if len(tightness) > 0 else 0.0
        
        report[name] = ObservableVerification(
            name=name,
            obs_norm=o_norm,
            true_errors=true_errors,
            certified_bounds=bounds,
            margins=margins,
            min_margin=min_margin,
            is_honest=is_honest,
            tightness_ratios=tightness,
            max_tightness=max_tightness,
        )
        
    return report


class CertificateTracker:
    """Legacy-named streaming accumulator for sampled residual estimates."""
    def __init__(self, obs_norm: float):
        self.obs_norm = _nonnegative(obs_norm, "obs_norm")
        self.prev_time: float | None = None
        self.prev_rate: float = 0.0
        self.cumulative_bound: float = 0.0
        
    def step(self, t: float, current_edge_rates: Dict[Tuple[int, int], float] | float) -> float:
        """Record instantaneous rate at time t and update cumulative bound."""
        if isinstance(current_edge_rates, dict):
            current_rate = _finite_result(
                float(sum(_nonnegative(rate, "rate") for rate in current_edge_rates.values())),
                "total rate",
            )
        else:
            current_rate = _nonnegative(current_edge_rates, "rate")
        t = float(t)
        if not np.isfinite(t) or (self.prev_time is not None and t < self.prev_time):
            raise ValueError("time must be finite and must not move backwards")
            
        next_bound = self.cumulative_bound
        if self.prev_time is not None and t > self.prev_time:
            inc = _area(self.prev_rate, current_rate, self.prev_time, t)
            next_bound = _finite_result(self.cumulative_bound + self.obs_norm * inc,
                                        "streaming estimate")
                
        self.prev_time = t
        self.prev_rate = current_rate
        self.cumulative_bound = next_bound
        return self.cumulative_bound

    def predict_horizon_error(self, horizon_t: float) -> float:
        """Extrapolate the estimate assuming the current rate persists."""
        horizon_t = float(horizon_t)
        if not np.isfinite(horizon_t):
            raise ValueError("horizon must be finite")
        if self.prev_time is None or horizon_t <= self.prev_time:
            return self.cumulative_bound
        dt = _finite_result(horizon_t - self.prev_time, "horizon width")
        return _finite_result(self.cumulative_bound + self.obs_norm * self.prev_rate * dt,
                              "horizon estimate")

```

## `atlas/archive/080_projection_obstruction/080_certified_adaptive_quantum_dynamics/code/caqd/dynamics.py.md`

- original: `atlas/archive/080_projection_obstruction/080_certified_adaptive_quantum_dynamics/code/caqd/dynamics.py`
- sha256: `22e0af8f683631d874e4bb40cb437c81236879c466adc4061a2525ea046220b1`
- words: 1103

```python
"""Quantum dynamical solvers: exact unitary evolution and product-state mean field.

Provides exact matrix-exponential evolution and variational product-state
mean-field dynamics for numerical reference comparisons of residual estimates.

AuthorityEffect: None.
"""

from __future__ import annotations

from dataclasses import dataclass, field
from typing import Dict, List, Sequence, Tuple
import numpy as np
import scipy.linalg

from caqd.residuals import compute_local_residuals
from caqd.spin_chains import (
    SpinChainModel,
    operator_norm,
    partial_trace,
    trace_norm,
    validate_times,
    validate_density_matrix,
)


@dataclass
class SimulationResult:
    """Stores trajectory data from a quantum dynamics simulation."""
    times: np.ndarray
    states: List[np.ndarray]
    observables: Dict[str, np.ndarray]
    residuals: Dict[Tuple[int, int], np.ndarray]
    total_rates: np.ndarray
    method: str
    metadata: Dict[str, object] = field(default_factory=dict)

    def expectation(self, name: str) -> np.ndarray:
        """Retrieve expectation array for a named observable."""
        if name not in self.observables:
            raise KeyError(f"Observable {name} not found in results: {list(self.observables.keys())}")
        return self.observables[name]


def evolve_exact(
    model: SpinChainModel,
    rho0: np.ndarray,
    t_span: Sequence[float],
    obs_dict: Dict[str, np.ndarray] | None = None,
) -> SimulationResult:
    """Compute dense unitary reference evolution from rho0 at t_span[0].

    rho(t) = exp(-i H (t-t_0)) rho0 exp(i H (t-t_0)); floating-point
    diagonalization is a numerical reference, not interval-certified arithmetic.
    
    Args:
        model: SpinChainModel containing system Hamiltonian H and edges.
        rho0: Initial density matrix (2^N x 2^N).
        t_span: Monotonically increasing sequence of evaluation times [t_0, t_1, ...].
        obs_dict: Optional dictionary of observable matrices {"O_name": O_matrix}.
        
    Returns:
        SimulationResult containing exact trajectory, observables, and local residuals.
    """
    times = validate_times(t_span)
    rho0 = validate_density_matrix(rho0, model.dim)
        
    H = model.H
    # Spectral decomposition of Hermitian Hamiltonian for efficient unitary exponentiation
    evals, evecs = scipy.linalg.eigh(H)
    evecs_adj = evecs.conj().T
    
    # Pre-transform rho0 into eigenbasis
    rho0_diag = evecs_adj @ rho0 @ evecs
    
    if obs_dict is None:
        obs_dict = {}
        
    states: List[np.ndarray] = []
    obs_trajs: Dict[str, List[float]] = {name: [] for name in obs_dict}
    residual_history: Dict[Tuple[int, int], List[float]] = {e: [] for e in model.edges}
    total_rates_list: List[float] = []
    
    for t in times:
        # rho0 is the state at the first sampling time, consistently with the
        # mean-field and adaptive solvers (including translated time grids).
        phase = np.exp(-1.0j * evals * (t - times[0]))
        rho_t_diag = phase[:, None] * rho0_diag * phase[None, :].conj()
        rho_t = evecs @ rho_t_diag @ evecs_adj
        
        # Enforce exact Hermiticity
        rho_t = 0.5 * (rho_t + rho_t.conj().T)
        states.append(rho_t)
        
        # Evaluate observables
        for name, O in obs_dict.items():
            exp_val = float(np.real(np.trace(O @ rho_t)))
            obs_trajs[name].append(exp_val)
            
        # Compute instantaneous local residuals across edges
        rates = compute_local_residuals(model, rho_t)
        tot_rate = 0.0
        for e in model.edges:
            r = rates.get(e, 0.0)
            residual_history[e].append(r)
            tot_rate += r
        total_rates_list.append(tot_rate)
        
    return SimulationResult(
        times=times,
        states=states,
        observables={k: np.array(v) for k, v in obs_trajs.items()},
        residuals={k: np.array(v) for k, v in residual_history.items()},
        total_rates=np.array(total_rates_list),
        method="exact",
    )


def _mean_field_derivatives(
    marginals: List[np.ndarray],
    model: SpinChainModel,
) -> List[np.ndarray]:
    """Compute variational equations of motion d(rho_i)/dt for product state.
    
    Derivation from Tangent Projection P_e:
        d(rho_i)/dt = -i [h_i^eff, rho_i]
    where:
        h_i^eff = h_i^(1-local) + sum_{j in N(i)} Tr_j( h_ij (I (x) rho_j) )
    """
    N = model.num_sites
    derivs: List[np.ndarray] = []
    
    for i in range(N):
        # 1-local contribution
        h_eff = np.zeros((2, 2), dtype=complex)
        for t1 in model.get_terms_for_site(i):
            h_eff += t1.matrix
            
        # 2-local mean-field contractions
        for edge in model.edges:
            if i not in edge:
                continue
            j = edge[1] if edge[0] == i else edge[0]
            rho_j = marginals[j]
            
            terms = model.get_terms_for_edge(edge)
            h_ij = sum((t.matrix for t in terms), np.zeros((4, 4), dtype=complex))
            
            # h_ij acts on C^2 (x) C^2 with site order (edge[0], edge[1])
            # We contract site j with rho_j
            if edge[0] == i:
                # i is first site: contract second site
                # h_ij shape (2_i, 2_j, 2_i, 2_j)
                t_tensor = h_ij.reshape((2, 2, 2, 2))
                # contract index 1 and 3 with rho_j
                h_eff += np.einsum("abcd,db->ac", t_tensor, rho_j)
            else:
                # i is second site: contract first site
                t_tensor = h_ij.reshape((2, 2, 2, 2))
                h_eff += np.einsum("abcd,ca->bd", t_tensor, rho_j)
                
        # Commutator -i [h_eff, rho_i]
        d_rho_i = -1.0j * (h_eff @ marginals[i] - marginals[i] @ h_eff)
        # Symmetrize derivative to maintain Hermiticity
        d_rho_i = 0.5 * (d_rho_i + d_rho_i.conj().T)
        derivs.append(d_rho_i)
        
    return derivs


def evolve_mean_field(
    model: SpinChainModel,
    rho0: np.ndarray | Sequence[np.ndarray],
    t_span: Sequence[float],
    obs_dict: Dict[str, np.ndarray] | None = None,
) -> SimulationResult:
    """Propagate product-state mean field dynamics (chi=1 tangent projection).
    
    Integrates the self-consistent single-site von Neumann equations via 4th-order
    Runge-Kutta, strictly maintaining trace-preservation and Hermiticity.
    
    Args:
        model: SpinChainModel instance.
        rho0: Initial state (full density matrix or list of N single-site density matrices).
        t_span: Monotonically increasing evaluation times.
        obs_dict: Optional dictionary of target observables.
        
    Returns:
        SimulationResult containing mean-field trajectory and observable expectations.
    """
    times = validate_times(t_span)
    N = model.num_sites
    
    # Initialize single-site marginals
    if isinstance(rho0, np.ndarray) and rho0.shape == (2**N, 2**N):
        rho0 = validate_density_matrix(rho0, model.dim)
        curr_marginals = [partial_trace(rho0, [i], N) for i in range(N)]
        product = np.array([[1.0]], dtype=complex)
        for marginal in curr_marginals:
            product = np.kron(product, marginal)
        if not np.allclose(rho0, product, atol=1e-10, rtol=1e-10):
            raise ValueError("Product-state initialization required; correlated rho0 would introduce unaccounted initial error.")
    elif isinstance(rho0, (list, tuple)) and len(rho0) == N:
        curr_marginals = [np.array(m, dtype=complex) for m in rho0]
    else:
        raise ValueError("rho0 must be full state (2^N, 2^N) or list of N single-site density matrices.")
        
    # Ensure pure / physical initial marginals
    curr_marginals = [validate_density_matrix(m, 2) for m in curr_marginals]
    
    if obs_dict is None:
        obs_dict = {}
        
    states: List[np.ndarray] = []
    obs_trajs: Dict[str, List[float]] = {name: [] for name in obs_dict}
    residual_history: Dict[Tuple[int, int], List[float]] = {e: [] for e in model.edges}
    total_rates_list: List[float] = []
    
    current_time = times[0]
    
    for idx, target_time in enumerate(times):
        dt = target_time - current_time
        if dt > 0:
            # Sub-step RK4 if dt is large for numerical stability
            n_substeps = max(1, int(np.ceil(dt / 0.01 - 1e-12)))
            sub_dt = dt / n_substeps
            
            for _ in range(n_substeps):
                # RK4 integration step for list of matrices
                k1 = _mean_field_derivatives(curr_marginals, model)
                
                m_k2 = [curr_marginals[i] + 0.5 * sub_dt * k1[i] for i in range(N)]
                k2 = _mean_field_derivatives(m_k2, model)
                
                m_k3 = [curr_marginals[i] + 0.5 * sub_dt * k2[i] for i in range(N)]
                k3 = _mean_field_derivatives(m_k3, model)
                
                m_k4 = [curr_marginals[i] + sub_dt * k3[i] for i in range(N)]
                k4 = _mean_field_derivatives(m_k4, model)
                
                new_marginals = []
                for i in range(N):
                    step_i = (k1[i] + 2.0 * k2[i] + 2.0 * k3[i] + k4[i]) / 6.0
                    m_new = curr_marginals[i] + sub_dt * step_i
                    # Re-symmetrize and re-normalize trace
                    m_new = 0.5 * (m_new + m_new.conj().T)
                    tr = np.real(np.trace(m_new))
                    if tr > 1e-14:
                        m_new = m_new / tr
                    new_marginals.append(m_new)
                curr_marginals = new_marginals
                
            current_time = target_time
            
        # Reconstruct full product state rho = rho_0 (x) ... (x) rho_{N-1}
        full_rho = np.array([[1.0]], dtype=complex)
        for m in curr_marginals:
            full_rho = np.kron(full_rho, m)
        states.append(full_rho)
        
        # Evaluate observables
        for name, O in obs_dict.items():
            exp_val = float(np.real(np.trace(O @ full_rho)))
            obs_trajs[name].append(exp_val)
            
        # Compute local residuals
        rates = compute_local_residuals(model, curr_marginals)
        tot_rate = 0.0
        for e in model.edges:
            r = rates.get(e, 0.0)
            residual_history[e].append(r)
            tot_rate += r
        total_rates_list.append(tot_rate)
        
    return SimulationResult(
        times=times,
        states=states,
        observables={k: np.array(v) for k, v in obs_trajs.items()},
        residuals={k: np.array(v) for k, v in residual_history.items()},
        total_rates=np.array(total_rates_list),
        method="mean_field",
    )

```

## `atlas/archive/080_projection_obstruction/080_certified_adaptive_quantum_dynamics/code/caqd/residuals.py.md`

- original: `atlas/archive/080_projection_obstruction/080_certified_adaptive_quantum_dynamics/code/caqd/residuals.py`
- sha256: `154a8090f3682e153c3da1f050896a2ba912566e0f440c9569482aa6f3dcd4ef`
- words: 785

```python
"""Projection residuals, tangent retractors, and Schatten-1 dual witness certification.

Implements the retraction differential P_e, normal projector Q_e, local normal
residual n_e = Q_e L_e, and defect rate nu_e = ||n_e||_1, along with the Schatten-1
dual witness matrix W in subgradient partial ||.||_1(Q).

AuthorityEffect: None.
"""

from __future__ import annotations

from typing import Dict, List, Sequence, Tuple
import numpy as np
import scipy.linalg

from caqd.spin_chains import (
    SpinChainModel,
    operator_norm,
    partial_trace,
    trace_norm,
)


def retraction_tangent_projector(
    rho_a: np.ndarray,
    rho_b: np.ndarray,
    Z_ab: np.ndarray,
    da: int = 2,
    db: int = 2,
) -> np.ndarray:
    """Evaluate retraction differential P_e(Z_ab) at product point rho_a (x) rho_b.
    
    Formula:
        P_e(Z_ab) = (Tr_B Z_ab) (x) rho_b + rho_a (x) (Tr_A Z_ab) - Tr(Z_ab) (rho_a (x) rho_b)
        
    Properties:
        1. P_e^2 = P_e when rho_a and rho_b have unit trace.
        2. Tr_B(P_e Z_ab) = Tr_B(Z_ab), Tr_A(P_e Z_ab) = Tr_A(Z_ab) (marginal preservation).
        3. For traceless Z_ab (Tr(Z_ab)=0), the third term vanishes.

    This is the differential of (Tr_B sigma (x) Tr_A sigma) / Tr(sigma).
    Its restriction to traceless Hermitian inputs gives the algebraic product
    tangent space; at full-rank factors this is the normalized density manifold
    tangent. On the full ambient space its range also includes the scaling
    direction rho_a (x) rho_b.
    """
    tensor = Z_ab.reshape((da, db, da, db))
    tr_B = np.trace(tensor, axis1=1, axis2=3) # shape (da, da)
    tr_A = np.trace(tensor, axis1=0, axis2=2) # shape (db, db)
    tr_total = np.trace(Z_ab)
    
    res = np.kron(tr_B, rho_b) + np.kron(rho_a, tr_A)
    res -= tr_total * np.kron(rho_a, rho_b)
    return res


def normal_projector(
    rho_a: np.ndarray,
    rho_b: np.ndarray,
    Z_ab: np.ndarray,
    da: int = 2,
    db: int = 2,
) -> np.ndarray:
    """Evaluate normal projector Q_e(Z_ab) = (I - P_e)(Z_ab)."""
    return Z_ab - retraction_tangent_projector(rho_a, rho_b, Z_ab, da, db)


def compute_edge_residual(
    rho_a: np.ndarray,
    rho_b: np.ndarray,
    h_ab: np.ndarray,
    da: int = 2,
    db: int = 2,
) -> Tuple[np.ndarray, float]:
    """Compute local normal residual operator n_e and defect rate nu_e for a bipartite edge.
    
    Args:
        rho_a: Density matrix of subsystem A (da x da).
        rho_b: Density matrix of subsystem B (db x db).
        h_ab: Interaction Hamiltonian term across edge (da*db x da*db).
        
    Returns:
        n_e: Normal residual matrix (da*db x da*db).
        nu_e: Schatten-1 norm ||n_e||_1.
    """
    rho_prod = np.kron(rho_a, rho_b)
    comm = -1.0j * (h_ab @ rho_prod - rho_prod @ h_ab)
    n_e = normal_projector(rho_a, rho_b, comm, da, db)
    nu_e = trace_norm(n_e)
    return n_e, float(nu_e)


def compute_local_residuals(
    model: SpinChainModel,
    rho_state: np.ndarray | Sequence[np.ndarray],
) -> Dict[Tuple[int, int], float]:
    """Compute product-of-site-marginals residual rates for all model edges.

    For a correlated input this is a diagnostic of its product marginals, not
    the global trajectory defect. Adaptive cluster boundaries require the full
    cluster factors instead (see adaptive._cluster_residual_rates).
    
    Args:
        model: SpinChainModel instance with lattice edges and local terms.
        rho_state: Either the full N-qubit density matrix, or a sequence of single-site
                   reduced density matrices [rho_0, rho_1, ..., rho_{N-1}].
                   
    Returns:
        Dictionary mapping edge (a, b) to local rate nu_e.
    """
    rates: Dict[Tuple[int, int], float] = {}
    N = model.num_sites
    
    if isinstance(rho_state, np.ndarray) and rho_state.shape == (2**N, 2**N):
        marginals = [partial_trace(rho_state, [i], N) for i in range(N)]
    elif isinstance(rho_state, (list, tuple)) and len(rho_state) == N:
        marginals = list(rho_state)
    else:
        raise ValueError("rho_state must be full state (2^N, 2^N) or list of N single-site density matrices.")
        
    for edge in model.edges:
        a, b = edge
        terms = model.get_terms_for_edge(edge)
        if not terms:
            rates[edge] = 0.0
            continue
        h_ab = sum((t.matrix for t in terms), np.zeros((4, 4), dtype=complex))
        _, nu_e = compute_edge_residual(marginals[a], marginals[b], h_ab, da=2, db=2)
        rates[edge] = nu_e
        
    return rates


def dual_witness_schatten1(Q: np.ndarray, tol: float = 1e-12) -> Tuple[np.ndarray, float]:
    """Construct and certify the Schatten-1 dual witness matrix W in partial ||.||_1(Q).
    
    By Schatten norm duality:
        ||W||_inf <= 1,
        Re(Tr(W^dagger Q)) = ||Q||_1.
        
    Constructed via SVD polar decomposition:
        Q = U Sigma V^dagger  =>  W = U V^dagger.
        
    Returns:
        W: The dual witness matrix.
        gap: Absolute duality gap |Re(Tr(W^dagger Q)) - ||Q||_1|.

    This certifies the norm of Q, not optimality of a trace-norm projection onto
    a tangent space. That separate statement needs tangent annihilation.
    """
    U, s, Vh = scipy.linalg.svd(Q, full_matrices=False)
    W = U @ Vh
    
    w_norm = operator_norm(W)
    if w_norm > 1.0 + 1e-7:
        raise RuntimeError(f"Dual witness violates unit ball condition: ||W||_inf = {w_norm}")
        
    trace_val = float(np.real(np.trace(W.conj().T @ Q)))
    true_norm = float(np.sum(s))
    gap = abs(trace_val - true_norm)
    return W, gap


def verify_lemma_5_3_tangent_isolation(
    rho_a: np.ndarray,
    rho_b: np.ndarray,
    h_a: np.ndarray,
) -> float:
    """Verify PO-000 Lemma 5.3: one-local terms generate motion strictly inside the tangent space.
    
    For single-site generator -i [h_a (x) I, rho_a (x) rho_b], the normal residual
    Q_e(-i [h_a (x) I, rho_a (x) rho_b]) is identically zero.
    
    Returns:
        The trace norm of the normal residual (must be approx 0.0).
    """
    I_b = np.eye(rho_b.shape[0], dtype=complex)
    h_embedded = np.kron(h_a, I_b)
    rho_prod = np.kron(rho_a, rho_b)
    comm = -1.0j * (h_embedded @ rho_prod - rho_prod @ h_embedded)
    n_normal = normal_projector(rho_a, rho_b, comm, da=rho_a.shape[0], db=rho_b.shape[0])
    return trace_norm(n_normal)

```

## `atlas/archive/080_projection_obstruction/080_certified_adaptive_quantum_dynamics/code/caqd/spin_chains.py.md`

- original: `atlas/archive/080_projection_obstruction/080_certified_adaptive_quantum_dynamics/code/caqd/spin_chains.py`
- sha256: `f727b7f0a4f437b1454418e84f7dcb00c52ef881ae7b91421b00c9a297a53619`
- words: 1421

```python
"""Spin chain models, Pauli operators, and Hilbert space metrics for CAQD.

Provides constructors for 1D Transverse-Field Ising Models (TFIM) and
XXZ Heisenberg chains, along with exact partial traces, Schatten-1 norms,
and physical observables.

AuthorityEffect: None.
"""

from __future__ import annotations

from dataclasses import dataclass
from typing import List, Sequence, Tuple
import numpy as np
import scipy.linalg


# Single-qubit Pauli matrices (2x2 complex numpy arrays)
I2 = np.array([[1.0, 0.0], [0.0, 1.0]], dtype=complex)
SIGMA_X = np.array([[0.0, 1.0], [1.0, 0.0]], dtype=complex)
SIGMA_Y = np.array([[0.0, -1.0j], [1.0j, 0.0]], dtype=complex)
SIGMA_Z = np.array([[1.0, 0.0], [0.0, -1.0]], dtype=complex)


def validate_times(times: Sequence[float]) -> np.ndarray:
    """Require a finite, nonempty, nondecreasing sampling grid."""
    result = np.asarray(times, dtype=float)
    if result.ndim != 1 or not len(result) or not np.all(np.isfinite(result)) or np.any(np.diff(result) < 0):
        raise ValueError("t_span must be a nonempty finite nondecreasing sequence")
    return result


def validate_density_matrix(rho: np.ndarray, dim: int, tol: float = 1e-10) -> np.ndarray:
    """Validate the finite density-matrix domain; allow roundoff at tolerance."""
    result = np.array(rho, dtype=complex, copy=True)
    if result.shape != (dim, dim) or not np.all(np.isfinite(result)):
        raise ValueError(f"density matrix must be finite with shape ({dim}, {dim})")
    if not np.allclose(result, result.conj().T, atol=tol, rtol=0):
        raise ValueError("density matrix must be Hermitian")
    if not np.isclose(np.trace(result), 1, atol=tol, rtol=0):
        raise ValueError("density matrix must have unit trace")
    if scipy.linalg.eigvalsh(result).min() < -tol:
        raise ValueError("density matrix must be positive semidefinite")
    return result


def pauli_matrices() -> dict[str, np.ndarray]:
    """Return dictionary of single-qubit Pauli matrices."""
    return {"I": I2.copy(), "X": SIGMA_X.copy(), "Y": SIGMA_Y.copy(), "Z": SIGMA_Z.copy()}


def operator_norm(O: np.ndarray) -> float:
    """Compute operator norm (spectral norm, ||O||_inf = largest singular value)."""
    s = scipy.linalg.svdvals(O)
    return float(np.max(s)) if len(s) > 0 else 0.0


def trace_norm(X: np.ndarray) -> float:
    """Compute Schatten-1 trace norm (||X||_1 = sum of singular values)."""
    s = scipy.linalg.svdvals(X)
    return float(np.sum(s))


def hilbert_schmidt_norm(X: np.ndarray) -> float:
    """Compute Hilbert-Schmidt (Frobenius) norm ||X||_HS = sqrt(Tr(X^dagger X))."""
    return float(np.sqrt(np.real(np.trace(X.conj().T @ X))))


def pauli_on_site(op: np.ndarray, site: int, num_sites: int) -> np.ndarray:
    """Embed single-site operator `op` at `site` in a chain of `num_sites` qubits."""
    if not (0 <= site < num_sites):
        raise ValueError(f"Site {site} out of range for {num_sites} sites.")
    res = np.array([[1.0]], dtype=complex)
    for i in range(num_sites):
        curr = op if i == site else I2
        res = np.kron(res, curr)
    return res


def two_body_op(op1: np.ndarray, op2: np.ndarray, site1: int, site2: int, num_sites: int) -> np.ndarray:
    """Embed two single-site operators on site1 and site2 in a chain of `num_sites` qubits."""
    if site1 == site2:
        raise ValueError(f"Sites must be distinct, got site1={site1}, site2={site2}.")
    if not (0 <= site1 < num_sites and 0 <= site2 < num_sites):
        raise ValueError(f"Sites ({site1}, {site2}) out of range for {num_sites} sites.")
    res = np.array([[1.0]], dtype=complex)
    for i in range(num_sites):
        if i == site1:
            curr = op1
        elif i == site2:
            curr = op2
        else:
            curr = I2
        res = np.kron(res, curr)
    return res


def partial_trace(rho: np.ndarray, keep_sites: Sequence[int], num_sites: int, d: int = 2) -> np.ndarray:
    """Compute reduced density matrix by tracing out sites not in `keep_sites`.
    
    Args:
        rho: Density matrix of dimension (d^num_sites, d^num_sites).
        keep_sites: Sequence of site indices to keep.
        num_sites: Total number of sites in the chain.
        d: Local site Hilbert space dimension (default 2 for qubits).
        
    Returns:
        Reduced density matrix of shape (d^k, d^k) where k = len(keep_sites).
    """
    keep = sorted(list(keep_sites))
    if len(set(keep)) != len(keep) or any(not isinstance(i, (int, np.integer)) or isinstance(i, bool)
                                       or not 0 <= i < num_sites for i in keep):
        raise ValueError("keep_sites must contain distinct valid site indices")
    if np.shape(rho) != (d**num_sites, d**num_sites):
        raise ValueError("rho shape does not match the declared subsystem dimensions")
    k = len(keep)
    if k == num_sites:
        return rho.copy()
    if k == 0:
        return np.array([[np.trace(rho)]], dtype=complex)
    
    trace_out = [i for i in range(num_sites) if i not in keep]
    
    # Reshape into tensor with indices (row_0, ..., row_{N-1}, col_0, ..., col_{N-1})
    shape = [d] * (2 * num_sites)
    tensor = rho.reshape(shape)
    
    # Trace out indices in trace_out from highest to lowest to avoid index shifting
    for site in sorted(trace_out, reverse=True):
        tensor = np.trace(tensor, axis1=site, axis2=site + num_sites)
        num_sites -= 1
        
    dim_keep = d ** k
    return tensor.reshape((dim_keep, dim_keep))


@dataclass(frozen=True)
class LocalTerm:
    """Represents a local term in a Hamiltonian."""
    term_type: str        # e.g. "1-local" or "2-local"
    sites: Tuple[int, ...] # tuple of site indices
    matrix: np.ndarray    # matrix on the local subsystem
    full_matrix: np.ndarray # matrix embedded into full Hilbert space


class SpinChainModel:
    """Base class for 1D spin chain models."""
    def __init__(self, num_sites: int, periodic: bool = False):
        if num_sites < 2:
            raise ValueError(f"Number of sites N must be >= 2, got {num_sites}.")
        self.num_sites = num_sites
        self.dim = 2 ** num_sites
        self.periodic = periodic
        self.terms: List[LocalTerm] = []
        self._H: np.ndarray | None = None

    @property
    def H(self) -> np.ndarray:
        """Full system Hamiltonian matrix."""
        if self._H is None:
            self._H = sum((term.full_matrix for term in self.terms), np.zeros((self.dim, self.dim), dtype=complex))
        return self._H

    @property
    def edges(self) -> List[Tuple[int, int]]:
        """List of interacting edges (a, b) in the lattice."""
        edg = [(i, i + 1) for i in range(self.num_sites - 1)]
        if self.periodic:
            edg.append((self.num_sites - 1, 0))
        return edg

    def get_terms_for_edge(self, edge: Tuple[int, int]) -> List[LocalTerm]:
        """Return Hamiltonian terms acting across `edge`."""
        a, b = edge
        # Ordered bonds distinguish the two declared periodic N=2 terms.
        # Matching both orientations here counted each term twice per site.
        return [t for t in self.terms if t.term_type == "2-local" and t.sites == (a, b)]

    def get_terms_for_site(self, site: int) -> List[LocalTerm]:
        """Return 1-local Hamiltonian terms acting strictly at `site`."""
        return [t for t in self.terms if t.term_type == "1-local" and t.sites == (site,)]


class TFIMChain(SpinChainModel):
    """1D Transverse-Field Ising Model:
    
    H = -J sum_{i=0}^{N-2} sigma_i^z sigma_{i+1}^z - h sum_{i=0}^{N-1} sigma_i^x
    """
    def __init__(self, num_sites: int, J: float = 1.0, h: float = 1.0, periodic: bool = False):
        super().__init__(num_sites, periodic)
        self.J = float(J)
        self.h = float(h)
        self._build_terms()

    def _build_terms(self) -> None:
        N = self.num_sites
        # 1-local transverse field terms: -h sigma_x
        for i in range(N):
            m_loc = -self.h * SIGMA_X
            m_full = pauli_on_site(m_loc, i, N)
            self.terms.append(LocalTerm(term_type="1-local", sites=(i,), matrix=m_loc, full_matrix=m_full))

        # 2-local Ising interaction terms: -J sigma_z sigma_z
        num_bonds = N if self.periodic else N - 1
        for i in range(num_bonds):
            j = (i + 1) % N
            m_loc = -self.J * np.kron(SIGMA_Z, SIGMA_Z)
            m_full = two_body_op(-self.J * SIGMA_Z, SIGMA_Z, i, j, N)
            self.terms.append(LocalTerm(term_type="2-local", sites=(i, j), matrix=m_loc, full_matrix=m_full))


class XXZChain(SpinChainModel):
    """1D XXZ Heisenberg Spin Chain:
    
    H = -J sum_{i=0}^{N-2} (sigma_i^x sigma_{i+1}^x + sigma_i^y sigma_{i+1}^y + delta sigma_i^z sigma_{i+1}^z)
        - h sum_{i=0}^{N-1} sigma_i^z
    """
    def __init__(self, num_sites: int, J: float = 1.0, delta: float = 1.0, h: float = 0.2, periodic: bool = False):
        super().__init__(num_sites, periodic)
        self.J = float(J)
        self.delta = float(delta)
        self.h = float(h)
        self._build_terms()

    def _build_terms(self) -> None:
        N = self.num_sites
        # 1-local longitudinal magnetic field: -h sigma_z
        if abs(self.h) > 1e-14:
            for i in range(N):
                m_loc = -self.h * SIGMA_Z
                m_full = pauli_on_site(m_loc, i, N)
                self.terms.append(LocalTerm(term_type="1-local", sites=(i,), matrix=m_loc, full_matrix=m_full))

        # 2-local XXZ exchange terms: -J (XX + YY + delta ZZ)
        num_bonds = N if self.periodic else N - 1
        for i in range(num_bonds):
            j = (i + 1) % N
            m_loc = -self.J * (
                np.kron(SIGMA_X, SIGMA_X) +
                np.kron(SIGMA_Y, SIGMA_Y) +
                self.delta * np.kron(SIGMA_Z, SIGMA_Z)
            )
            m_full = (
                two_body_op(-self.J * SIGMA_X, SIGMA_X, i, j, N) +
                two_body_op(-self.J * SIGMA_Y, SIGMA_Y, i, j, N) +
                two_body_op(-self.J * self.delta * SIGMA_Z, SIGMA_Z, i, j, N)
            )
            self.terms.append(LocalTerm(term_type="2-local", sites=(i, j), matrix=m_loc, full_matrix=m_full))


# Standard Observables
def staggered_magnetization(num_sites: int) -> np.ndarray:
    """Return staggered magnetization operator M_stag = (1/N) sum_i (-1)^i sigma_i^z."""
    res = np.zeros((2**num_sites, 2**num_sites), dtype=complex)
    for i in range(num_sites):
        sign = (-1.0) ** i
        res += (sign / num_sites) * pauli_on_site(SIGMA_Z, i, num_sites)
    return res


def center_correlation(num_sites: int) -> np.ndarray:
    """Return nearest-neighbor sigma^z correlation across center bond."""
    mid = num_sites // 2
    return two_body_op(SIGMA_Z, SIGMA_Z, mid - 1, mid, num_sites)


def transverse_magnetization(num_sites: int) -> np.ndarray:
    """Return total transverse magnetization operator M_x = (1/N) sum_i sigma_i^x."""
    res = np.zeros((2**num_sites, 2**num_sites), dtype=complex)
    for i in range(num_sites):
        res += (1.0 / num_sites) * pauli_on_site(SIGMA_X, i, num_sites)
    return res


# Standard Initial States
def neel_state(num_sites: int) -> np.ndarray:
    """Return pure Néel density matrix |1010...> <1010...|."""
    # Basis: |0> = [1, 0]^T, |1> = [0, 1]^T
    ket0 = np.array([1.0, 0.0], dtype=complex)
    ket1 = np.array([0.0, 1.0], dtype=complex)
    psi = np.array([1.0], dtype=complex)
    for i in range(num_sites):
        curr = ket1 if i % 2 == 0 else ket0
        psi = np.kron(psi, curr)
    return np.outer(psi, psi.conj())


def polarized_x_state(num_sites: int) -> np.ndarray:
    """Return pure +X polarized state |+...+> <+...+|."""
    plus = np.array([1.0, 1.0], dtype=complex) / np.sqrt(2.0)
    psi = np.array([1.0], dtype=complex)
    for _ in range(num_sites):
        psi = np.kron(psi, plus)
    return np.outer(psi, psi.conj())


def all_up_state(num_sites: int) -> np.ndarray:
    """Return pure ferromagnetic ground state |0...0> <0...0|."""
    ket0 = np.array([1.0, 0.0], dtype=complex)
    psi = np.array([1.0], dtype=complex)
    for _ in range(num_sites):
        psi = np.kron(psi, ket0)
    return np.outer(psi, psi.conj())

```

## `atlas/archive/080_projection_obstruction/080_certified_adaptive_quantum_dynamics/code/caqd/__init__.py.md`

- original: `atlas/archive/080_projection_obstruction/080_certified_adaptive_quantum_dynamics/code/caqd/__init__.py`
- sha256: `098d86827ee15b6803cc663a0a73ac9b949e84e2b2e9f61df7a4389de86be380`
- words: 146

```python
"""Certified Adaptive Quantum Dynamics from Projection Residuals (CAQD).

Finite cluster-product research prototype with sampled residual estimates.
The implemented numerical trajectory is HEURISTIC_UNCERTIFIED.

AuthorityEffect: None.
"""

from caqd.spin_chains import (
    SpinChainModel,
    TFIMChain,
    XXZChain,
    pauli_matrices,
    operator_norm,
    trace_norm,
    hilbert_schmidt_norm,
    partial_trace,
    pauli_on_site,
    two_body_op,
    staggered_magnetization,
    center_correlation,
    transverse_magnetization,
    neel_state,
    polarized_x_state,
    all_up_state,
)

from caqd.residuals import (
    retraction_tangent_projector,
    normal_projector,
    compute_edge_residual,
    compute_local_residuals,
    dual_witness_schatten1,
    verify_lemma_5_3_tangent_isolation,
)

from caqd.dynamics import (
    SimulationResult,
    evolve_exact,
    evolve_mean_field,
)

from caqd.bounds import (
    evaluate_bound,
    compute_cumulative_bounds,
    verify_bound_honesty,
    ObservableVerification,
    CertificateTracker,
)

from caqd.adaptive import (
    evolve_adaptive,
    QuantumCluster,
    compute_edge_hop_distance,
    is_edge_in_causal_cone,
    evaluate_causal_envelope_metrics,
)

__version__ = "1.0.1"

__all__ = [
    # Models & Pauli algebra
    "SpinChainModel",
    "TFIMChain",
    "XXZChain",
    "pauli_matrices",
    "operator_norm",
    "trace_norm",
    "hilbert_schmidt_norm",
    "partial_trace",
    "pauli_on_site",
    "two_body_op",
    "staggered_magnetization",
    "center_correlation",
    "transverse_magnetization",
    "neel_state",
    "polarized_x_state",
    "all_up_state",
    # Residuals & Projections
    "retraction_tangent_projector",
    "normal_projector",
    "compute_edge_residual",
    "compute_local_residuals",
    "dual_witness_schatten1",
    "verify_lemma_5_3_tangent_isolation",
    # Dynamics
    "SimulationResult",
    "evolve_exact",
    "evolve_mean_field",
    # Bounds & Certificates
    "evaluate_bound",
    "compute_cumulative_bounds",
    "verify_bound_honesty",
    "ObservableVerification",
    "CertificateTracker",
    # Adaptive Refinement
    "evolve_adaptive",
    "QuantumCluster",
    "compute_edge_hop_distance",
    "is_edge_in_causal_cone",
    "evaluate_causal_envelope_metrics",
    "__version__",
]


```

## `atlas/archive/080_projection_obstruction/080_certified_adaptive_quantum_dynamics/code/tests/conftest.py.md`

- original: `atlas/archive/080_projection_obstruction/080_certified_adaptive_quantum_dynamics/code/tests/conftest.py`
- sha256: `472b2ca6f73cdda6d3c323a297ebc731efa89d0d70437c918926a0c16211bad0`
- words: 110

```python
"""Shared fixtures for CAQD test suite.

AuthorityEffect: None.
"""

import pytest
import numpy as np

from caqd.spin_chains import (
    TFIMChain,
    XXZChain,
    neel_state,
    polarized_x_state,
    all_up_state,
    staggered_magnetization,
    center_correlation,
    transverse_magnetization,
)


@pytest.fixture
def tfim_n4():
    """4-site open-boundary TFIM chain (J=1.0, h=1.0)."""
    return TFIMChain(num_sites=4, J=1.0, h=1.0, periodic=False)


@pytest.fixture
def xxz_n4():
    """4-site open-boundary XXZ Heisenberg chain (J=1.0, delta=1.0, h=0.2)."""
    return XXZChain(num_sites=4, J=1.0, delta=1.0, h=0.2, periodic=False)


@pytest.fixture
def tfim_n6():
    """6-site open-boundary TFIM chain (J=1.0, h=0.5)."""
    return TFIMChain(num_sites=6, J=1.0, h=0.5, periodic=False)


@pytest.fixture
def standard_observables_n4():
    """Standard observables for N=4 chain."""
    return {
        "M_stag": staggered_magnetization(4),
        "C_mid": center_correlation(4),
        "M_x": transverse_magnetization(4),
    }


@pytest.fixture
def initial_states_n4():
    """Collection of initial pure density matrices for N=4."""
    return {
        "neel": neel_state(4),
        "polarized_x": polarized_x_state(4),
        "all_up": all_up_state(4),
    }

```

## `atlas/archive/080_projection_obstruction/080_certified_adaptive_quantum_dynamics/code/tests/test_adaptive.py.md`

- original: `atlas/archive/080_projection_obstruction/080_certified_adaptive_quantum_dynamics/code/tests/test_adaptive.py`
- sha256: `e09bcd31e8b168b4ec1df022e3fb55d4b4613d9e31b48a28410f42bf59bf4e5d`
- words: 415

```python
"""Tests for Certified Adaptive Quantum Dynamics (CAQD) solver.

AuthorityEffect: None.
"""

import pytest
import numpy as np

from caqd.adaptive import evolve_adaptive, QuantumCluster, _merge_clusters
from caqd.dynamics import evolve_exact, evolve_mean_field
from caqd.bounds import verify_bound_honesty
from caqd.spin_chains import (
    TFIMChain,
    neel_state,
    polarized_x_state,
    staggered_magnetization,
    center_correlation,
)


def test_quantum_cluster_basics():
    """Verify QuantumCluster creation, marginal extraction, and merging."""
    c0 = QuantumCluster([0], 0.5 * np.eye(2))
    c1 = QuantumCluster([1], np.diag([1.0, 0.0]))
    
    assert c0.contains_site(0)
    assert not c0.contains_site(1)
    
    # Merge c0 and c1
    c01 = _merge_clusters(c0, c1)
    assert c01.sites == [0, 1]
    assert c01.dim == 4
    
    # Marginal on site 1 must be |0><0|
    m1 = c01.single_site_marginal(1)
    np.testing.assert_allclose(m1, np.diag([1.0, 0.0]), atol=1e-12)


def test_adaptive_refinement_reduces_residual(tfim_n4):
    """Verify that adaptive cluster merging reduces cumulative projection residual."""
    rho0 = polarized_x_state(4)
    obs = {"M_stag": staggered_magnetization(4)}
    times = [0.0, 0.1, 0.2, 0.3]
    
    # Fixed chi=1 mean field
    mf_res = evolve_mean_field(tfim_n4, rho0, times, obs)
    
    # Adaptive CAQD with tight threshold forcing cluster merging
    adapt_res = evolve_adaptive(
        tfim_n4,
        rho0,
        obs,
        times,
        tol=0.01, # strict tolerance forces merging
        max_bond=4,
        refine_threshold=0.01,
    )
    
    # At least one cluster merger must have occurred
    final_clusters = adapt_res.metadata["final_clusters"]
    assert any(len(c) > 1 for c in final_clusters)
    
    # Total accumulated residual rate in adaptive run should be <= mean field rate
    assert adapt_res.total_rates[-1] <= mf_res.total_rates[-1] + 1e-12


def test_adaptive_certificate_honesty(tfim_n4):
    """Verify that CAQD adaptive trajectories satisfy Margin_O(t) >= 0."""
    rho0 = neel_state(4)
    obs = {"C_mid": center_correlation(4)}
    times = np.linspace(0.0, 0.3, 7)
    
    exact_res = evolve_exact(tfim_n4, rho0, times, obs)
    adapt_res = evolve_adaptive(tfim_n4, rho0, obs, times, tol=0.1, max_bond=4)
    
    report = verify_bound_honesty(exact_res, adapt_res, obs)
    for name, verif in report.items():
        assert verif.is_honest, f"Certificate violated in adaptive run for {name}"
        assert np.all(verif.margins >= -1e-5)


def test_adaptive_max_bond_constraint(tfim_n4):
    """Verify max_bond ceiling is strictly respected during adaptation."""
    rho0 = polarized_x_state(4)
    times = [0.0, 0.1, 0.2]
    # Set max_bond = 2 (clusters cannot exceed 2 sites)
    adapt_res = evolve_adaptive(tfim_n4, rho0, {}, times, tol=0.001, max_bond=2, refine_threshold=0.001)
    
    for c in adapt_res.metadata["final_clusters"]:
        assert len(c) <= 2


def test_correlated_initial_state_cannot_have_zero_initial_error():
    import pytest
    from caqd.dynamics import evolve_mean_field
    from caqd.spin_chains import TFIMChain
    psi = np.array([1, 0, 0, 1], dtype=complex) / np.sqrt(2)
    rho = np.outer(psi, psi.conj())
    model = TFIMChain(2)
    with pytest.raises(ValueError, match="Product-state"):
        evolve_adaptive(model, rho, t_span=[0.0, 0.01])
    with pytest.raises(ValueError, match="Product-state"):
        evolve_mean_field(model, rho, t_span=[0.0, 0.01])


def test_periodic_cluster_reconstruction_preserves_site_order():
    from caqd.spin_chains import TFIMChain
    model = TFIMChain(3, h=0.0, periodic=True)
    for term in model.terms:
        if term.term_type == "2-local" and set(term.sites) != {0, 2}:
            term.matrix[:] = 0
    plus = np.ones((2, 2), dtype=complex) / 2
    zero = np.diag([1.0, 0.0]).astype(complex)
    initial = np.kron(np.kron(plus, zero), plus)
    result = evolve_adaptive(model, [plus, zero, plus], t_span=[0.0], max_bond=2, refine_threshold=0.01)
    assert any(set(cluster) == {0, 2} for cluster in result.metadata["final_clusters"])
    assert np.allclose(result.states[0], initial)
    assert result.metadata["certificate_status"] == "HEURISTIC_UNCERTIFIED"

```

## `atlas/archive/080_projection_obstruction/080_certified_adaptive_quantum_dynamics/code/tests/test_bounds.py.md`

- original: `atlas/archive/080_projection_obstruction/080_certified_adaptive_quantum_dynamics/code/tests/test_bounds.py`
- sha256: `7d2c8bedefcdfc0dba118748189bdc554d36a8b701b0e33d7651a9031e09c3c7`
- words: 260

```python
"""Tests for computable observable error bound B_O(t) and certificate honesty.

AuthorityEffect: None.
"""

import pytest
import numpy as np

from caqd.bounds import (
    evaluate_bound,
    compute_cumulative_bounds,
    verify_bound_honesty,
    CertificateTracker,
)
from caqd.dynamics import evolve_exact, evolve_mean_field
from caqd.spin_chains import (
    TFIMChain,
    operator_norm,
    polarized_x_state,
    staggered_magnetization,
    center_correlation,
    transverse_magnetization,
)


def test_evaluate_bound_scalar_and_dict():
    """Verify evaluate_bound handles dicts, arrays, and scalar integrals correctly."""
    res_dict = {(0, 1): [0.1, 0.2, 0.3], (1, 2): [0.05, 0.1, 0.15]}
    times = [0.0, 0.5, 1.0]
    
    bound = evaluate_bound(res_dict, obs_norm=1.0, times=times)
    assert bound > 0.0
    
    # Boundary: empty input returns 0.0
    assert evaluate_bound({}, obs_norm=1.0) == 0.0
    assert evaluate_bound([], obs_norm=1.0) == 0.0


def test_certificate_tracker_online():
    """Verify streaming CertificateTracker matches batch evaluation."""
    tracker = CertificateTracker(obs_norm=2.0)
    
    b0 = tracker.step(0.0, 0.1)
    assert b0 == 0.0
    
    b1 = tracker.step(0.5, 0.2)
    # Area = 0.5 * (0.1 + 0.2) * 0.5 = 0.075 * 2.0 = 0.15
    assert b1 == pytest.approx(0.15)
    
    pred = tracker.predict_horizon_error(1.0)
    # Remaining dt = 0.5, rate = 0.2, additional = 2.0 * 0.2 * 0.5 = 0.20 => total = 0.35
    assert pred == pytest.approx(0.35)


def test_bound_honesty_kill_test_tfim(tfim_n4):
    """MANDATORY KILL-TEST: Verify Margin_O(t) >= 0 at all times for physical observables."""
    rho0 = polarized_x_state(4)
    obs = {
        "M_stag": staggered_magnetization(4),
        "C_mid": center_correlation(4),
        "M_x": transverse_magnetization(4),
    }
    times = np.linspace(0.0, 0.4, 9)
    
    exact_res = evolve_exact(tfim_n4, rho0, times, obs)
    mf_res = evolve_mean_field(tfim_n4, rho0, times, obs)
    
    report = verify_bound_honesty(exact_res, mf_res, obs)
    
    for name, verif in report.items():
        assert verif.is_honest, f"Certificate violated for {name}: min_margin = {verif.min_margin}"
        assert verif.min_margin >= -1e-12
        # Bound at t=0 must be 0
        assert verif.certified_bounds[0] == pytest.approx(0.0, abs=1e-12)
        # Margins at all steps must be >= 0
        assert np.all(verif.margins >= -1e-12)

```

## `atlas/archive/080_projection_obstruction/080_certified_adaptive_quantum_dynamics/code/tests/test_causal_adaptive_dynamics.py.md`

- original: `atlas/archive/080_projection_obstruction/080_certified_adaptive_quantum_dynamics/code/tests/test_causal_adaptive_dynamics.py`
- sha256: `42417b5e9fa14025828a840b085d8f382666e20b731f5f765063597e0e7f038a`
- words: 708

```python
"""Tests for coupling CAQD adaptive cluster updates with the Lieb-Robinson causal envelope.

AuthorityEffect: None.
"""

from __future__ import annotations

import numpy as np
import pytest
from caqd.adaptive import (
    compute_edge_hop_distance,
    evaluate_causal_envelope_metrics,
    evolve_adaptive,
    is_edge_in_causal_cone,
)
from caqd.spin_chains import (
    TFIMChain,
    XXZChain,
    partial_trace,
    trace_norm,
)

RHO0 = np.array([[1.0, 0.0], [0.0, 0.0]], dtype=complex)
RHO_PLUS = np.array([[0.5, 0.5], [0.5, 0.5]], dtype=complex)


def test_compute_edge_hop_distance_open_and_periodic():
    """Hop distance from edges to source sites on open and periodic chains."""
    # Open chain N=5: edges (0, 1), (1, 2), (2, 3), (3, 4)
    model_open = TFIMChain(num_sites=5, periodic=False)

    # Source at site 0
    assert compute_edge_hop_distance(model_open, (0, 1), [0]) == 0
    assert compute_edge_hop_distance(model_open, (1, 2), [0]) == 1
    assert compute_edge_hop_distance(model_open, (2, 3), [0]) == 2
    assert compute_edge_hop_distance(model_open, (3, 4), [0]) == 3

    # Source at site 2
    assert compute_edge_hop_distance(model_open, (0, 1), [2]) == 1
    assert compute_edge_hop_distance(model_open, (1, 2), [2]) == 0
    assert compute_edge_hop_distance(model_open, (2, 3), [2]) == 0
    assert compute_edge_hop_distance(model_open, (3, 4), [2]) == 1

    # Empty source returns 0
    assert compute_edge_hop_distance(model_open, (0, 1), []) == 0

    # Periodic chain N=5: edge (4, 0) connects 4 and 0
    model_periodic = TFIMChain(num_sites=5, periodic=True)
    assert compute_edge_hop_distance(model_periodic, (4, 0), [0]) == 0
    assert compute_edge_hop_distance(model_periodic, (2, 3), [0]) == 2


def test_is_edge_in_causal_cone_predicates():
    """Edge causal classification under light-cone velocity v_LR."""
    model = TFIMChain(num_sites=5, periodic=False)
    v_lr = 2.0
    sources = [0]

    # At t = 0.0: radius = 0.0
    assert is_edge_in_causal_cone(model, (0, 1), sources, current_time=0.0, v_lr=v_lr) is True
    assert is_edge_in_causal_cone(model, (1, 2), sources, current_time=0.0, v_lr=v_lr) is False
    assert is_edge_in_causal_cone(model, (3, 4), sources, current_time=0.0, v_lr=v_lr) is False

    # At t = 0.5: radius = 1.0
    assert is_edge_in_causal_cone(model, (0, 1), sources, current_time=0.5, v_lr=v_lr) is True
    assert is_edge_in_causal_cone(model, (1, 2), sources, current_time=0.5, v_lr=v_lr) is True
    assert is_edge_in_causal_cone(model, (2, 3), sources, current_time=0.5, v_lr=v_lr) is False

    # At t = 1.5: radius = 3.0
    assert is_edge_in_causal_cone(model, (3, 4), sources, current_time=1.5, v_lr=v_lr) is True

    # Empty source is always in cone
    assert is_edge_in_causal_cone(model, (3, 4), [], current_time=0.0, v_lr=v_lr) is True


def test_causal_adaptive_simulation_prevents_acausal_merging():
    """CAQD with causal envelope bounds prevents cluster merging outside the forward light cone."""
    model = XXZChain(num_sites=4, J=1.0, delta=1.0, h=0.2, periodic=False)
    # Localized excitation at site 0, ground-like state at sites 1, 2, 3
    rho0 = [RHO_PLUS, RHO0, RHO0, RHO0]
    t_span = [0.0, 0.05, 0.1, 0.25]
    v_lr = 2.0

    res = evolve_adaptive(
        model=model,
        rho0=rho0,
        t_span=t_span,
        tol=0.01,
        refine_threshold=0.01,
        v_lr=v_lr,
        source_sites=[0],
    )

    assert res.metadata["causal_filtering_active"] is True
    assert res.metadata["v_lr"] == 2.0
    assert res.metadata["source_sites"] == [0]

    # Evaluate causal envelope metrics
    audit = evaluate_causal_envelope_metrics(res, model, source_sites=[0], v_lr=v_lr)
    assert audit["spacelike_merges_count"] == 0
    assert audit["causal_purity_verified"] is True


def test_unmerged_clusters_outside_causal_cone_retain_marginal_invariance():
    """Distant sites outside the causal cone undergo zero local change, matching Cycle 007 no-signalling."""
    model = TFIMChain(num_sites=4, J=1.0, h=0.0, periodic=False)
    # Perturbation solely at site 0
    rho0 = [RHO_PLUS, RHO0, RHO0, RHO0]
    t_span = [0.0, 0.05, 0.1]
    v_lr = 2.0

    res = evolve_adaptive(
        model=model,
        rho0=rho0,
        t_span=t_span,
        tol=0.05,
        refine_threshold=0.05,
        v_lr=v_lr,
        source_sites=[0],
    )

    # Initial marginals
    init_rho3 = RHO0
    # Site 3 is at distance 3 from site 0. At t = 0.1, v_lr * t = 0.2 < 3.0.
    final_state = res.states[-1]
    final_rho3 = partial_trace(final_state, [3], 4)

    # Local single-site state on site 3 remains undisturbed to high precision
    diff = trace_norm(final_rho3 - init_rho3)
    assert diff == pytest.approx(0.0, abs=1e-8)


def test_causal_input_guards_fail_closed():
    """Causal functions reject non-physical or malformed velocities, times, and sites."""
    model = TFIMChain(num_sites=4, periodic=False)

    # Invalid v_lr
    with pytest.raises(ValueError, match="v_lr must be a positive finite real"):
        is_edge_in_causal_cone(model, (0, 1), [0], 0.1, v_lr=0.0)

    with pytest.raises(ValueError, match="v_lr must be a positive finite real"):
        is_edge_in_causal_cone(model, (0, 1), [0], 0.1, v_lr=-1.5)

    with pytest.raises(ValueError, match="v_lr must be a positive finite real"):
        is_edge_in_causal_cone(model, (0, 1), [0], 0.1, v_lr=True)

    with pytest.raises(ValueError, match="v_lr must be a positive finite real"):
        is_edge_in_causal_cone(model, (0, 1), [0], 0.1, v_lr=float("inf"))

    # Invalid current_time
    with pytest.raises(ValueError, match="current_time must be a nonnegative finite real"):
        is_edge_in_causal_cone(model, (0, 1), [0], current_time=-0.1, v_lr=1.0)

    with pytest.raises(ValueError, match="current_time must be a nonnegative finite real"):
        is_edge_in_causal_cone(model, (0, 1), [0], current_time=True, v_lr=1.0)

    # Invalid causal_margin
    with pytest.raises(ValueError, match="causal_margin must be a nonnegative finite real"):
        is_edge_in_causal_cone(model, (0, 1), [0], 0.1, v_lr=1.0, causal_margin=-0.5)

    # Invalid source_sites in evolve_adaptive
    with pytest.raises(ValueError, match="source_sites must be integers in range"):
        evolve_adaptive(model, [RHO0] * 4, v_lr=1.0, source_sites=[99])

    with pytest.raises(ValueError, match="source_sites must be integers in range"):
        evolve_adaptive(model, [RHO0] * 4, v_lr=1.0, source_sites=[True])

    # Default call without v_lr remains 100% backward compatible
    res_default = evolve_adaptive(model, [RHO0] * 4, t_span=[0.0, 0.1])
    assert res_default.metadata["causal_filtering_active"] is False
    assert res_default.metadata["v_lr"] is None

```

## `atlas/archive/080_projection_obstruction/080_certified_adaptive_quantum_dynamics/code/tests/test_coverage_edge_cases.py.md`

- original: `atlas/archive/080_projection_obstruction/080_certified_adaptive_quantum_dynamics/code/tests/test_coverage_edge_cases.py`
- sha256: `d117f97142bf8875992958a21e5f998fd676a8f07862bdfe2824e5e7cae3477f`
- words: 309

```python
"""Edge case and branch coverage tests for CAQD package.

AuthorityEffect: None.
"""

import pytest
import numpy as np

from caqd.adaptive import QuantumCluster, evolve_adaptive
from caqd.bounds import evaluate_bound, compute_cumulative_bounds, CertificateTracker
from caqd.dynamics import SimulationResult, evolve_mean_field, evolve_exact
from caqd.residuals import (
    compute_local_residuals,
    verify_lemma_5_3_tangent_isolation,
    dual_witness_schatten1,
)
from caqd.spin_chains import TFIMChain, partial_trace


def test_quantum_cluster_dimension_mismatch():
    """Verify QuantumCluster raises ValueError on shape mismatch."""
    with pytest.raises(ValueError):
        QuantumCluster([0, 1], np.eye(2)) # Needs 4x4


def test_adaptive_rho0_validation(tfim_n4):
    """Verify evolve_adaptive validates rho0 input format."""
    with pytest.raises(ValueError):
        evolve_adaptive(tfim_n4, rho0=np.zeros((3, 3)))
    with pytest.raises(ValueError):
        evolve_adaptive(tfim_n4, rho0=[np.eye(2), np.eye(2)]) # 2 sites instead of 4


def test_adaptive_list_observables(tfim_n4):
    """Verify evolve_adaptive accepts list of observables."""
    res = evolve_adaptive(
        tfim_n4,
        rho0=[0.5 * np.eye(2) for _ in range(4)],
        obs_dict=[np.eye(16)],
        t_span=[0.0, 0.05],
    )
    assert "obs_0" in res.observables


def test_bounds_edge_cases():
    """Verify evaluate_bound edge cases with single time point and None times."""
    assert evaluate_bound([0.1, 0.2], obs_norm=1.0, times=None) == pytest.approx(0.3)
    assert evaluate_bound([0.1], obs_norm=1.0, times=[0.0]) == 0.0
    
    # compute_cumulative_bounds on empty simulation result
    empty_res = SimulationResult(
        times=np.array([]),
        states=[],
        observables={},
        residuals={},
        total_rates=np.array([]),
        method="empty",
    )
    assert len(compute_cumulative_bounds(empty_res, obs=1.0)) == 0


def test_certificate_tracker_edge_cases():
    """Verify CertificateTracker with dictionary rates and past horizon."""
    tracker = CertificateTracker(obs_norm=1.0)
    tracker.step(1.0, {(0, 1): 0.1, (1, 2): 0.2})
    # Predict with horizon <= current time
    pred = tracker.predict_horizon_error(0.5)
    assert pred == tracker.cumulative_bound


def test_residuals_format_validation(tfim_n4):
    """Verify compute_local_residuals format validation."""
    with pytest.raises(ValueError):
        compute_local_residuals(tfim_n4, rho_state=np.zeros((5, 5)))
        
    # Test dual witness unit ball assertion error if fed invalid matrix
    with pytest.raises(RuntimeError):
        # Construct an artificial W with norm > 1.0 by patching svd return
        class BadSVD:
            @staticmethod
            def svd(Q, **kwargs):
                return 2.0 * np.eye(Q.shape[0]), np.ones(Q.shape[0]), np.eye(Q.shape[0])
        import scipy.linalg
        orig_svd = scipy.linalg.svd
        try:
            scipy.linalg.svd = BadSVD.svd
            dual_witness_schatten1(np.eye(4))
        finally:
            scipy.linalg.svd = orig_svd


def test_mean_field_rho0_validation(tfim_n4):
    """Verify evolve_mean_field validates rho0 format."""
    with pytest.raises(ValueError):
        evolve_mean_field(tfim_n4, rho0=np.zeros((7, 7)), t_span=[0.0, 0.1])


def test_lemma_5_3_embedded():
    """Verify verify_lemma_5_3_tangent_isolation with arbitrary 2x2 matrix."""
    rho_a = 0.5 * np.eye(2)
    rho_b = 0.5 * np.eye(2)
    h_a = np.array([[1.0, 0.5], [0.5, -1.0]])
    res = verify_lemma_5_3_tangent_isolation(rho_a, rho_b, h_a)
    assert res == pytest.approx(0.0, abs=1e-14)

```

## `atlas/archive/080_projection_obstruction/080_certified_adaptive_quantum_dynamics/code/tests/test_dynamics.py.md`

- original: `atlas/archive/080_projection_obstruction/080_certified_adaptive_quantum_dynamics/code/tests/test_dynamics.py`
- sha256: `ff5c87a6d2cc4fe08a516d1a759732e1bb7e0c018cfcc75fe75ba678e569a5ea`
- words: 211

```python
"""Tests for exact quantum unitary dynamics and variational product-state mean field.

AuthorityEffect: None.
"""

import pytest
import numpy as np

from caqd.dynamics import evolve_exact, evolve_mean_field, SimulationResult
from caqd.spin_chains import (
    TFIMChain,
    neel_state,
    polarized_x_state,
    staggered_magnetization,
    transverse_magnetization,
)


def test_exact_dynamics_invariants(tfim_n4):
    """Verify trace preservation, Hermiticity, and energy conservation in exact evolution."""
    rho0 = neel_state(4)
    H = tfim_n4.H
    obs = {"H": H, "M_stag": staggered_magnetization(4)}
    
    times = [0.0, 0.1, 0.2, 0.5]
    res = evolve_exact(tfim_n4, rho0, times, obs)
    
    assert len(res.states) == len(times)
    
    # Check energy conservation: <H>(t) == <H>(0)
    e0 = res.expectation("H")[0]
    for e_t in res.expectation("H"):
        assert e_t == pytest.approx(e0, abs=1e-12)
        
    for rho in res.states:
        # Unit trace
        assert np.trace(rho) == pytest.approx(1.0, abs=1e-14)
        # Hermiticity
        np.testing.assert_allclose(rho, rho.conj().T, atol=1e-14)


def test_mean_field_dynamics_invariants(tfim_n4):
    """Verify trace preservation and Hermiticity in product-state mean field."""
    rho0 = polarized_x_state(4)
    obs = {"M_x": transverse_magnetization(4)}
    
    times = [0.0, 0.1, 0.2, 0.4]
    res = evolve_mean_field(tfim_n4, rho0, times, obs)
    
    assert len(res.states) == len(times)
    for rho in res.states:
        assert np.trace(rho) == pytest.approx(1.0, abs=1e-12)
        np.testing.assert_allclose(rho, rho.conj().T, atol=1e-12)


def test_t_span_monotonicity_enforcement(tfim_n4):
    """Verify solver raises ValueError on non-monotonic or empty time sequences."""
    rho0 = neel_state(4)
    with pytest.raises(ValueError):
        evolve_exact(tfim_n4, rho0, [])
    with pytest.raises(ValueError):
        evolve_exact(tfim_n4, rho0, [0.5, 0.2])


def test_simulation_result_expectation_lookup(tfim_n4):
    """Verify SimulationResult expectation method and error handling."""
    rho0 = neel_state(4)
    res = evolve_exact(tfim_n4, rho0, [0.0, 0.1], {"M_stag": staggered_magnetization(4)})
    
    assert len(res.expectation("M_stag")) == 2
    with pytest.raises(KeyError):
        res.expectation("Unknown_Obs")

```

## `atlas/archive/080_projection_obstruction/080_certified_adaptive_quantum_dynamics/code/tests/test_e2e_scenarios.py.md`

- original: `atlas/archive/080_projection_obstruction/080_certified_adaptive_quantum_dynamics/code/tests/test_e2e_scenarios.py`
- sha256: `5da85c0bd20881aab9aee35db60e950b53b0bc31f2c6f0a53fb828acc6571d99`
- words: 368

```python
"""Tier 4 Real-World Application Scenarios for Paper 1 (R1).

End-to-end quench dynamics simulations on TFIM and XXZ spin chains
comparing sampled residual estimates and fixture-specific observable errors.

AuthorityEffect: None.
"""

import pytest
import numpy as np

from caqd.spin_chains import (
    TFIMChain,
    XXZChain,
    neel_state,
    polarized_x_state,
    staggered_magnetization,
    center_correlation,
    transverse_magnetization,
)
from caqd.dynamics import evolve_exact, evolve_mean_field
from caqd.adaptive import evolve_adaptive
from caqd.bounds import verify_bound_honesty, compute_cumulative_bounds


def test_e2e_tfim_quench_dynamics_n4():
    """Scenario 1: TFIM quench dynamics verifying certificate honesty across all observables."""
    chain = TFIMChain(num_sites=4, J=1.0, h=1.0)
    rho0 = polarized_x_state(4)
    obs = {
        "M_stag": staggered_magnetization(4),
        "C_mid": center_correlation(4),
        "M_x": transverse_magnetization(4),
    }
    times = np.linspace(0.0, 0.4, 9)
    
    exact = evolve_exact(chain, rho0, times, obs)
    adapt = evolve_adaptive(chain, rho0, obs, times, tol=0.1, max_bond=4)
    
    report = verify_bound_honesty(exact, adapt, obs)
    for name, v in report.items():
        assert v.is_honest, f"Certificate violated for {name} with min margin {v.min_margin}"
        assert v.min_margin >= -1e-12
        # Error must be strictly within [0, 1]
        assert np.all(v.true_errors <= 1.0 + 1e-12)


def test_e2e_xxz_heisenberg_quench_n4():
    """Scenario 2: XXZ Heisenberg chain quench dynamics starting from pure Néel state."""
    chain = XXZChain(num_sites=4, J=1.0, delta=1.0, h=0.2)
    rho0 = neel_state(4)
    obs = {
        "M_stag": staggered_magnetization(4),
        "C_mid": center_correlation(4),
    }
    times = np.linspace(0.0, 0.3, 7)
    
    exact = evolve_exact(chain, rho0, times, obs)
    adapt = evolve_adaptive(chain, rho0, obs, times, tol=0.08, max_bond=4)
    
    report = verify_bound_honesty(exact, adapt, obs)
    for name, v in report.items():
        assert v.is_honest, f"XXZ certificate violated for {name}"
        assert np.all(v.margins >= -1e-12)
        # Tightness ratio must be in [0, 1]
        assert np.all(v.tightness_ratios <= 1.0 + 1e-7)


def test_e2e_adaptive_vs_mean_field_fixture():
    """Compare terminal errors for this fixture; parameter budgets differ."""
    chain = TFIMChain(num_sites=4, J=1.0, h=1.0)
    rho0 = polarized_x_state(4)
    obs = {"C_mid": center_correlation(4)}
    times = np.linspace(0.0, 0.3, 7)
    
    exact = evolve_exact(chain, rho0, times, obs)
    mf = evolve_mean_field(chain, rho0, times, obs)
    adapt = evolve_adaptive(chain, rho0, obs, times, tol=0.01, max_bond=4, refine_threshold=0.01)
    
    # Evaluate terminal error |<C_mid>_exact - <C_mid>_approx| at t_end
    err_mf = abs(exact.expectation("C_mid")[-1] - mf.expectation("C_mid")[-1])
    err_adapt = abs(exact.expectation("C_mid")[-1] - adapt.expectation("C_mid")[-1])
    
    # This chosen fixture improves or matches the mean-field reference error.
    assert err_adapt <= err_mf + 1e-10


def test_e2e_n6_simulation_scalability():
    """Verify simulation executes cleanly on N=6 spin chain."""
    chain = TFIMChain(num_sites=6, J=1.0, h=1.0)
    rho0 = polarized_x_state(6)
    obs = {"M_stag": staggered_magnetization(6)}
    times = [0.0, 0.1, 0.2]
    
    exact = evolve_exact(chain, rho0, times, obs)
    adapt = evolve_adaptive(chain, rho0, obs, times, tol=0.2, max_bond=4)
    
    report = verify_bound_honesty(exact, adapt, obs)
    assert report["M_stag"].is_honest

```

## `atlas/archive/080_projection_obstruction/080_certified_adaptive_quantum_dynamics/code/tests/test_numerical_refusal.py.md`

- original: `atlas/archive/080_projection_obstruction/080_certified_adaptive_quantum_dynamics/code/tests/test_numerical_refusal.py`
- sha256: `17e17e75c15e639dd5a207599456ab53e4ab5a6998670bfa8daef4ffc0c98bc5`
- words: 230

```python
"""Finite input does not imply a representable sampled bound or an honest ratio."""

import numpy as np
import pytest

from caqd.bounds import (
    CertificateTracker, NumericalRefusalError, compute_cumulative_bounds,
    evaluate_bound, verify_bound_honesty,
)
from caqd.dynamics import SimulationResult


def result(rates, values=(0.0, 0.0), **metadata):
    return SimulationResult(
        times=np.array([0.0, 1.0]), states=[], observables={"z": np.array(values)},
        residuals={}, total_rates=np.array(rates), method="test", metadata=metadata,
    )


def test_large_finite_trapezoid_does_not_overflow_its_mean():
    assert evaluate_bound([1e308, 1e308], 1.0, [0.0, 1.0]) == 1e308
    np.testing.assert_array_equal(
        compute_cumulative_bounds(result([1e308, 1e308]), 1.0), [0.0, 1e308]
    )
    tracker = CertificateTracker(1.0)
    tracker.step(0, 1e308)
    assert tracker.step(1, 1e308) == 1e308


@pytest.mark.parametrize("rates,norm,times", [
    ([1e308, 1e308], 1.0, None),
    ({(0, 1): [1e308], (1, 2): [1e308]}, 1.0, [0.0]),
    ([1e308, 1e308], 1.0, [0.0, 2.0]),
    ([1e308, 1e308], 2.0, [0.0, 1.0]),
    ([1.0, 1.0], 1.0, [-1e308, 1e308]),
])
def test_unrepresentable_aggregate_refuses(rates, norm, times):
    with pytest.raises(NumericalRefusalError):
        evaluate_bound(rates, norm, times)


def test_cumulative_and_stored_estimates_refuse_overflow():
    for trajectory in (
        result([1e308, 1e308]),
        result([0.0, 0.0], cumulative_residual_estimates=np.array([0.0, 1e308])),
    ):
        with pytest.raises(NumericalRefusalError):
            compute_cumulative_bounds(trajectory, 2.0)


def test_streaming_refusal_preserves_accepted_state():
    tracker = CertificateTracker(2.0)
    tracker.step(0.0, 1e308)
    before = vars(tracker).copy()
    with pytest.raises(NumericalRefusalError):
        tracker.step(1.0, 1e308)
    assert vars(tracker) == before
    with pytest.raises(NumericalRefusalError):
        tracker.predict_horizon_error(1.0)
    assert vars(tracker) == before
    with pytest.raises(NumericalRefusalError):
        tracker.step(1.0, {(0, 1): 1e308, (1, 2): 1e308})
    assert vars(tracker) == before


def test_subtolerance_dust_at_zero_bound_is_not_an_infinite_ratio():
    report = verify_bound_honesty(
        result([0.0, 0.0], [0.0, 0.0]),
        result([0.0, 0.0], [1e-15, 0.0]),
        {"z": np.diag([1.0, -1.0])},
    )["z"]
    assert report.is_honest
    assert report.tightness_ratios[0] == 0.0
    assert report.tightness_ratios[1] == 0.0
    assert np.isfinite(report.max_tightness)


def test_zero_estimate_does_not_hide_positive_reference_error():
    report = verify_bound_honesty(
        result([0.0, 0.0], [0.0, 0.5]), result([0.0, 0.0]),
        {"z": np.diag([1.0, -1.0])},
    )["z"]
    assert not report.is_honest
    assert report.tightness_ratios[0] == 0.0
    assert report.tightness_ratios[1] == np.inf
    assert report.max_tightness == np.inf

```

## `atlas/archive/080_projection_obstruction/080_certified_adaptive_quantum_dynamics/code/tests/test_release_integrity.py.md`

- original: `atlas/archive/080_projection_obstruction/080_certified_adaptive_quantum_dynamics/code/tests/test_release_integrity.py`
- sha256: `e4abd4a0575af122003c035454bb386f3181a760e271b293bfc9e89d5627909d`
- words: 521

```python
"""Negative controls for release inventory and evidence associations."""

import importlib.util
import json
import shutil
import warnings
import zipfile
from pathlib import Path

import pytest
import yaml

ROOT = Path(__file__).resolve().parents[2]


def load_module(name, path):
    spec = importlib.util.spec_from_file_location(name, path)
    module = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(module)
    return module


release = load_module("caq_release_test", ROOT / "scripts/rebuild_release.py")


@pytest.fixture
def bundle(tmp_path):
    (tmp_path / "paper.md").write_text("A finite research fixture.\n")
    (tmp_path / "code").mkdir()
    (tmp_path / "code/engine.py").write_text("value = 1\n")
    release.generate_manifests(tmp_path)
    archive = tmp_path / release.ARCHIVE_NAME
    release.build_archive(tmp_path, archive)
    return tmp_path, archive


def rewrite_zip(archive, transform):
    with zipfile.ZipFile(archive) as source:
        members = [(info, source.read(info)) for info in source.infolist()]
    with warnings.catch_warnings():
        warnings.simplefilter("ignore", UserWarning)
        with zipfile.ZipFile(archive, "w") as target:
            for info, data in transform(members):
                target.writestr(info, data)


def test_release_roundtrip_is_deterministic_and_extracted_payload_verifies(bundle, tmp_path):
    root, archive = bundle
    assert release.verify_release(root, archive)
    original = archive.read_bytes()
    release.generate_manifests(root)
    release.build_archive(root, archive)
    assert archive.read_bytes() == original
    destination = tmp_path.parent / (tmp_path.name + "-extracted")
    with zipfile.ZipFile(archive) as payload:
        payload.extractall(destination)
    assert release.verify_release(destination / release.ARCHIVE_PREFIX, None)


def test_wrong_digest_rejected_even_when_zip_matches_tree(bundle):
    root, archive = bundle
    manifest = root / "MANIFEST.sha256"
    records = manifest.read_text().splitlines()
    records[0] = "0" * 64 + records[0][64:]
    manifest.write_text("\n".join(records) + "\n")
    sums = root / "SHA256SUMS"
    entries = release.parse_manifest(sums.read_text())
    entries["MANIFEST.sha256"] = release.sha256_of(manifest)
    sums.write_text("".join(f"{digest}  {name}\n" for name, digest in sorted(entries.items())))
    release.build_archive(root, archive)
    assert not release.verify_release(root, archive)


@pytest.mark.parametrize("mutation", ["missing", "duplicate", "unexpected", "content"])
def test_archive_inventory_and_bytes_are_exact(bundle, mutation):
    root, archive = bundle
    def transform(members):
        if mutation == "missing":
            return members[:-1]
        if mutation == "duplicate":
            return [*members, members[0]]
        if mutation == "unexpected":
            info = zipfile.ZipInfo(release.ARCHIVE_PREFIX + "/../escape", release.ZIP_DATE)
            info.external_attr = 0o100644 << 16
            return [*members, (info, b"invalid")]
        info, data = members[0]
        return [(info, data + b"stale"), *members[1:]]
    rewrite_zip(archive, transform)
    assert not release.verify_release(root, archive)


@pytest.mark.parametrize("text", [
    "", "invalid", "a" * 64 + "  ../outside\n",
    "a" * 64 + "  /absolute\n", "a" * 64 + "  code/./engine.py\n",
    "a" * 64 + "  code\\engine.py\n",
    "a" * 64 + "  file\n" + "b" * 64 + "  file\n",
    "a" * 64 + "  FILE\n" + "b" * 64 + "  file\n",
])
def test_manifest_parser_rejects_ambiguous_inventory(text):
    with pytest.raises(ValueError):
        release.parse_manifest(text)


def test_unlisted_payload_and_symlink_are_rejected(bundle):
    root, archive = bundle
    extra = root / "unlisted.md"
    extra.write_text("not in the manifest")
    assert not release.verify_release(root, archive)
    extra.unlink()
    extra.symlink_to(root / "paper.md")
    assert not release.verify_release(root, archive)


def copy_files(destination, relatives):
    for relative in relatives:
        target = destination / relative
        target.parent.mkdir(parents=True, exist_ok=True)
        shutil.copyfile(ROOT / relative, target)


def verifier(monkeypatch):
    monkeypatch.syspath_prepend(str(ROOT))
    return load_module("caq_verifier_test", ROOT / "verify_deposit.py")


@pytest.mark.parametrize("mutation", ["version", "creators", "rights", "scope"])
def test_metadata_mismatches_are_rejected(tmp_path, monkeypatch, mutation):
    copy_files(tmp_path, [".zenodo.json", "zenodo_metadata.json", "LICENSE-CODE",
                          "code/caqd/__init__.py", "code/pyproject.toml"])
    audit = verifier(monkeypatch)
    assert audit.check_zenodo_metadata(tmp_path)
    path = tmp_path / "zenodo_metadata.json"
    data = json.loads(path.read_text())
    if mutation == "version":
        data["version"] = "9.9.9"
    elif mutation == "creators":
        data["creators"] = []
    elif mutation == "rights":
        data["rights"][1]["id"] = "polyform-noncommercial-1.0.0"
    else:
        data["description"] = "Unconditional numerical certificate."
    path.write_text(json.dumps(data))
    assert not audit.check_zenodo_metadata(tmp_path)


@pytest.mark.parametrize("mutation", ["test", "function", "theorem", "id"])
def test_broken_evidence_associations_are_rejected(tmp_path, monkeypatch, mutation):
    data = yaml.safe_load((ROOT / "claim_ledger.yaml").read_text())
    paths = {"claim_ledger.yaml", "certified_adaptive_quantum_dynamics.md",
             "033_certified_adaptive_quantum_dynamics_claim_ledger.md"}
    for claim in data["claims"]:
        if "code_evidence" in claim:
            evidence = claim["code_evidence"]
            paths.add("code/" + evidence["module"].replace(".", "/") + ".py")
            paths.update("code/" + selector.split("::")[0] for selector in evidence["tests"])
        if "lean4_formalization" in claim:
            paths.add("lean4/" + claim["lean4_formalization"]["module"].replace(".", "/") + ".lean")
    copy_files(tmp_path, paths)
    audit = verifier(monkeypatch)
    assert audit.check_claim_ledger(tmp_path)
    claim = data["claims"][0]
    if mutation == "test":
        claim["code_evidence"]["tests"][0] = "tests/test_bounds.py::test_nonexistent"
    elif mutation == "function":
        claim["code_evidence"]["functions"][0] = "nonexistent"
    elif mutation == "theorem":
        claim["lean4_formalization"]["theorems"][0] = "nonexistent"
    else:
        claim["id"] = "PO033-C2"
    (tmp_path / "claim_ledger.yaml").write_text(yaml.safe_dump(data, sort_keys=False))
    assert not audit.check_claim_ledger(tmp_path)

```

## `atlas/archive/080_projection_obstruction/080_certified_adaptive_quantum_dynamics/code/tests/test_residuals.py.md`

- original: `atlas/archive/080_projection_obstruction/080_certified_adaptive_quantum_dynamics/code/tests/test_residuals.py`
- sha256: `23e58b49b4556b74545fcb3c5c5c45403e5437765cd030550d310fd750634bac`
- words: 490

```python
"""Tests for retraction tangent projectors, normal residuals, and Schatten-1 dual witnesses.

AuthorityEffect: None.
"""

import pytest
import numpy as np

from caqd.residuals import (
    retraction_tangent_projector,
    normal_projector,
    compute_edge_residual,
    compute_local_residuals,
    dual_witness_schatten1,
    verify_lemma_5_3_tangent_isolation,
)
from caqd.spin_chains import (
    TFIMChain,
    operator_norm,
    trace_norm,
    partial_trace,
    pauli_matrices,
)


def test_tangent_projector_idempotence():
    """Verify that retraction differential P_e is idempotent: P_e^2 = P_e."""
    # Random single-qubit density matrices
    psi_a = np.array([0.6, 0.8j], dtype=complex)
    rho_a = np.outer(psi_a, psi_a.conj())
    psi_b = np.array([1.0, 1.0], dtype=complex) / np.sqrt(2.0)
    rho_b = np.outer(psi_b, psi_b.conj())
    
    # Random 4x4 matrix Z
    np.random.seed(42)
    Z = np.random.randn(4, 4) + 1.0j * np.random.randn(4, 4)
    Z = Z - np.trace(Z) * np.eye(4) / 4.0 # traceless
    
    P_Z = retraction_tangent_projector(rho_a, rho_b, Z)
    P_P_Z = retraction_tangent_projector(rho_a, rho_b, P_Z)
    
    np.testing.assert_allclose(P_P_Z, P_Z, atol=1e-14)


def test_normal_projector_annihilation():
    """Verify that Q_e = I - P_e and Q_e P_e = 0, P_e Q_e = 0."""
    psi_a = np.array([1.0, 0.0], dtype=complex)
    rho_a = np.outer(psi_a, psi_a.conj())
    psi_b = np.array([0.0, 1.0], dtype=complex)
    rho_b = np.outer(psi_b, psi_b.conj())
    
    np.random.seed(43)
    Z = np.random.randn(4, 4) + 1.0j * np.random.randn(4, 4)
    
    P_Z = retraction_tangent_projector(rho_a, rho_b, Z)
    Q_Z = normal_projector(rho_a, rho_b, Z)
    
    np.testing.assert_allclose(P_Z + Q_Z, Z, atol=1e-14)
    
    # Orthogonality/annihilation
    Q_P_Z = normal_projector(rho_a, rho_b, P_Z)
    P_Q_Z = retraction_tangent_projector(rho_a, rho_b, Q_Z)
    np.testing.assert_allclose(Q_P_Z, np.zeros((4, 4)), atol=1e-14)
    np.testing.assert_allclose(P_Q_Z, np.zeros((4, 4)), atol=1e-14)


def test_marginal_preservation():
    """Verify that P_e preserves single-site reduced marginals exactly."""
    psi_a = np.array([0.8, 0.6], dtype=complex)
    rho_a = np.outer(psi_a, psi_a.conj())
    psi_b = np.array([0.6, -0.8j], dtype=complex)
    rho_b = np.outer(psi_b, psi_b.conj())
    
    np.random.seed(44)
    Z = np.random.randn(4, 4) + 1.0j * np.random.randn(4, 4)
    
    P_Z = retraction_tangent_projector(rho_a, rho_b, Z)
    
    # Check Tr_B(P_e Z) == Tr_B(Z)
    tr_B_Z = partial_trace(Z, [0], 2)
    tr_B_PZ = partial_trace(P_Z, [0], 2)
    np.testing.assert_allclose(tr_B_PZ, tr_B_Z, atol=1e-14)
    
    # Check Tr_A(P_e Z) == Tr_A(Z)
    tr_A_Z = partial_trace(Z, [1], 2)
    tr_A_PZ = partial_trace(P_Z, [1], 2)
    np.testing.assert_allclose(tr_A_PZ, tr_A_Z, atol=1e-14)


def test_po000_lemma_5_3_tangent_isolation():
    """Kill test: 1-local terms generate zero normal residual across the edge."""
    psi_a = np.array([1.0, 1.0], dtype=complex) / np.sqrt(2.0)
    rho_a = np.outer(psi_a, psi_a.conj())
    psi_b = np.array([1.0, 0.0], dtype=complex)
    rho_b = np.outer(psi_b, psi_b.conj())
    
    p = pauli_matrices()
    for name in ["X", "Y", "Z"]:
        h_a = p[name]
        residual_norm = verify_lemma_5_3_tangent_isolation(rho_a, rho_b, h_a)
        assert residual_norm == pytest.approx(0.0, abs=1e-14)


def test_two_body_interaction_generates_nonzero_residual():
    """Verify that genuine 2-body interaction produces non-zero residual rate nu_e > 0."""
    psi_plus = np.array([1.0, 1.0], dtype=complex) / np.sqrt(2.0)
    rho_plus = np.outer(psi_plus, psi_plus.conj())
    
    p = pauli_matrices()
    h_zz = np.kron(p["Z"], p["Z"])
    
    n_e, nu_e = compute_edge_residual(rho_plus, rho_plus, h_zz)
    assert nu_e > 0.1
    # Check that n_e is traceless and Hermitian
    np.testing.assert_allclose(np.trace(n_e), 0.0, atol=1e-14)
    np.testing.assert_allclose(n_e, n_e.conj().T, atol=1e-14)


def test_schatten1_dual_witness_certification():
    """Verify Schatten-1 dual witness satisfies ||W||_inf <= 1 and Tr(W^dagger Q) = ||Q||_1."""
    # Construct arbitrary Hermitian matrix Q
    np.random.seed(45)
    A = np.random.randn(4, 4) + 1.0j * np.random.randn(4, 4)
    Q = A + A.conj().T
    
    W, gap = dual_witness_schatten1(Q)
    assert operator_norm(W) <= 1.0 + 1e-12
    assert gap == pytest.approx(0.0, abs=1e-12)
    
    # Assert alignment: Re(Tr(W^dagger Q)) == ||Q||_1
    val = float(np.real(np.trace(W.conj().T @ Q)))
    assert val == pytest.approx(trace_norm(Q), abs=1e-12)


def test_lattice_local_residuals(tfim_n4):
    """Verify compute_local_residuals computes rates for all edges."""
    from caqd.spin_chains import polarized_x_state
    rho0 = polarized_x_state(4)
    rates = compute_local_residuals(tfim_n4, rho0)
    
    assert len(rates) == len(tfim_n4.edges)
    for edge in tfim_n4.edges:
        assert rates[edge] >= 0.0

```

## `atlas/archive/080_projection_obstruction/080_certified_adaptive_quantum_dynamics/code/tests/test_review_regressions.py.md`

- original: `atlas/archive/080_projection_obstruction/080_certified_adaptive_quantum_dynamics/code/tests/test_review_regressions.py`
- sha256: `d86546d4a718c299cc3592deb9e1a6fef8ddc25dd715472ec70b0c87774ee8fb`
- words: 868

```python
"""Counterexamples and input-domain regressions from the 2026-10-02 review."""

import numpy as np
import pytest

from caqd.adaptive import QuantumCluster, _cluster_residual_rates, _merge_clusters, evolve_adaptive
from caqd.bounds import CertificateTracker, compute_cumulative_bounds, evaluate_bound, verify_bound_honesty
from caqd.dynamics import SimulationResult, _mean_field_derivatives, evolve_exact, evolve_mean_field
from caqd.residuals import compute_edge_residual, compute_local_residuals, dual_witness_schatten1, retraction_tangent_projector
from caqd.spin_chains import (
    I2, SIGMA_X, SIGMA_Z, LocalTerm, SpinChainModel, TFIMChain,
    all_up_state, center_correlation, partial_trace, polarized_x_state, trace_norm,
)


def run_solver(solver, times, rho=None, **kwargs):
    model = TFIMChain(2)
    rho = all_up_state(2) if rho is None else rho
    if solver is evolve_adaptive:
        return solver(model, rho, t_span=times, **kwargs)
    return solver(model, rho, times, **kwargs)


def test_residual_is_sampled_at_recorded_time():
    model = TFIMChain(2)
    obs = {"ZZ": center_correlation(2)}
    result = evolve_adaptive(model, all_up_state(2), obs, [0, 0.2], max_bond=1)
    recomputed = sum(compute_local_residuals(model, result.states[-1]).values())
    assert recomputed > 0.29
    assert result.total_rates[-1] == pytest.approx(recomputed, abs=1e-13)
    assert compute_cumulative_bounds(result, obs["ZZ"])[-1] > 0.029
    reference = evolve_exact(model, all_up_state(2), [0, 0.2], obs)
    assert abs(reference.expectation("ZZ")[-1] - result.expectation("ZZ")[-1]) > 1e-5
    assert result.metadata["certificate_status"] == "HEURISTIC_UNCERTIFIED"


def test_full_cluster_residual_detects_hidden_boundary_correlation():
    bell = np.array([1, 0, 0, 1]) / np.sqrt(2)
    rho_ab = np.outer(bell, bell)
    model = SpinChainModel(3)
    h = np.kron(SIGMA_Z, SIGMA_Z)
    model.terms.append(LocalTerm("2-local", (1, 2), h, np.kron(I2, h)))
    clusters = [QuantumCluster([0, 1], rho_ab), QuantumCluster([2], I2 / 2)]
    _, marginal_rate = compute_edge_residual(I2 / 2, I2 / 2, h)
    assert marginal_rate == 0
    assert _cluster_residual_rates(model, clusters)[(1, 2)] == pytest.approx(2, abs=1e-12)
    assert _cluster_residual_rates(model, clusters)[(0, 1)] == 0


def test_merge_preserves_past_interval_estimate():
    result = run_solver(evolve_adaptive, [0, 0.2], max_bond=2, refine_threshold=0)
    assert result.metadata["final_clusters"] == [[0, 1]]
    assert result.total_rates[-1] == 0
    incoming = result.metadata["pre_refinement_total_rates"][-1]
    assert incoming > 0.29
    assert compute_cumulative_bounds(result, 1)[-1] == pytest.approx(0.1 * incoming)
    assert evaluate_bound(result.total_rates, 1, result.times) == 0


def test_blocked_edge_does_not_prevent_other_merge():
    result = evolve_adaptive(TFIMChain(4), polarized_x_state(4), t_span=[0, 0.01],
                             max_bond=2, tol=0, refine_threshold=0)
    assert sorted(result.metadata["final_clusters"]) == [[0, 1], [2, 3]]


def test_cluster_updates_preserve_reflection_symmetry():
    result = evolve_adaptive(TFIMChain(3), all_up_state(3), t_span=[0, 0.1],
                             max_bond=1, tol=100, refine_threshold=100)
    np.testing.assert_allclose(partial_trace(result.states[-1], [0], 3),
                               partial_trace(result.states[-1], [2], 3), atol=1e-13)


@pytest.mark.parametrize("solver", [evolve_exact, evolve_mean_field, evolve_adaptive])
def test_translated_time_origin(solver):
    base = run_solver(solver, [0, 0.1])
    shifted = run_solver(solver, [2, 2.1])
    np.testing.assert_allclose(shifted.states[0], all_up_state(2), atol=1e-13)
    np.testing.assert_allclose(shifted.states[-1], base.states[-1], atol=1e-12)


@pytest.mark.parametrize("solver", [evolve_exact, evolve_mean_field, evolve_adaptive])
@pytest.mark.parametrize("times", [[], [0, np.nan], [0, np.inf], [1, 0], [[0, 1]]])
def test_invalid_sampling_grid(solver, times):
    with pytest.raises(ValueError):
        run_solver(solver, times)


@pytest.mark.parametrize("solver", [evolve_exact, evolve_mean_field, evolve_adaptive])
@pytest.mark.parametrize("rho", [
    np.zeros((4, 4)), np.diag([1.1, -0.1, 0, 0]),
    np.array([[1, 1, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]]),
    np.full((4, 4), np.nan),
])
def test_invalid_initial_density_matrix(solver, rho):
    with pytest.raises(ValueError):
        run_solver(solver, [0, 0.1], rho)


@pytest.mark.parametrize("max_bond", [0, 1.5, True])
def test_invalid_cluster_ceiling(max_bond):
    with pytest.raises(ValueError):
        run_solver(evolve_adaptive, [0], max_bond=max_bond)


@pytest.mark.parametrize("kwargs", [{"tol": -1}, {"tol": np.nan}, {"refine_threshold": np.inf}])
def test_invalid_refinement_parameters(kwargs):
    with pytest.raises(ValueError):
        run_solver(evolve_adaptive, [0], **kwargs)


def test_cluster_site_order_preserves_physical_state():
    up, down = np.diag([1, 0]), np.diag([0, 1])
    cluster = QuantumCluster([1, 0], np.kron(up, down))
    np.testing.assert_array_equal(cluster.single_site_marginal(0), down)
    np.testing.assert_array_equal(cluster.single_site_marginal(1), up)
    with pytest.raises(ValueError):
        _merge_clusters(cluster, QuantumCluster([0], up))


@pytest.mark.parametrize("sites", [[], [0, 0], [-1], [True], [0.5]])
def test_invalid_cluster_sites(sites):
    with pytest.raises(ValueError):
        QuantumCluster(sites, I2 / 2)


@pytest.mark.parametrize("keep", [[0, 0], [-1], [2], [True]])
def test_invalid_partial_trace_indices(keep):
    with pytest.raises(ValueError):
        partial_trace(all_up_state(2), keep, 2)


def test_partial_trace_dimension_mismatch():
    with pytest.raises(ValueError):
        partial_trace(I2 / 2, [0], 2)


def test_periodic_two_site_derivative_uses_declared_bonds_once():
    model = TFIMChain(2, periodic=True)
    marginals = [(I2 + 0.5 * SIGMA_X) / 2, (I2 + 0.4 * SIGMA_Z) / 2]
    rho = np.kron(*marginals)
    global_derivative = -1j * (model.H @ rho - rho @ model.H)
    for site, derivative in enumerate(_mean_field_derivatives(marginals, model)):
        np.testing.assert_allclose(derivative, partial_trace(global_derivative, [site], 2), atol=1e-13)
    assert len(model.get_terms_for_edge((0, 1))) == 1
    assert len(model.get_terms_for_edge((1, 0))) == 1


def test_rectangular_norm_witness_and_traceful_scaling_direction():
    q = np.array([[1, 2j, 0], [3, 0, 4]], dtype=complex)
    w, gap = dual_witness_schatten1(q)
    assert w.shape == q.shape
    assert gap < 1e-12
    assert np.real(np.trace(w.conj().T @ q)) == pytest.approx(trace_norm(q))
    rho = np.kron(I2 / 2, I2 / 2)
    np.testing.assert_allclose(retraction_tangent_projector(I2 / 2, I2 / 2, rho), rho)
    # Ambient scaling is not a trace-zero normalized density tangent.
    assert np.trace(rho) == pytest.approx(1)


def test_marginal_projector_is_not_a_trace_norm_best_approximation():
    a, b = np.diag([0.8, 0.2]), np.diag([0.7, 0.3])
    z = np.diag([1, 0, 0, -1])
    projected = retraction_tangent_projector(a, b, z)
    residual = z - projected
    tangent = np.kron(np.diag([1, -1]), b)
    witness, gap = dual_witness_schatten1(residual)
    assert gap < 1e-12
    assert abs(np.trace(witness.conj().T @ tangent)) > 0.7
    assert trace_norm(z - (projected - 0.1 * tangent)) < trace_norm(residual)


@pytest.mark.parametrize("rates,norm,times", [
    ([-0.1], 1, [0]), ([np.nan], 1, [0]), ([[0]], 1, [0]),
    ([0], -1, [0]), ([0], np.inf, [0]), ([0, 0], 1, [0]),
    ([0, 0], 1, [1, 0]), ([0, 0], 1, [0, np.inf]),
    ({(0, 1): [0], (1, 2): [0, 0]}, 1, [0]),
])
def test_invalid_estimate_inputs(rates, norm, times):
    with pytest.raises(ValueError):
        evaluate_bound(rates, norm, times)


def result_with(times, rates, values=None, metadata=None):
    return SimulationResult(np.array(times), [], {"Z": np.array(values if values is not None else times)},
                            {}, np.array(rates), "fixture", metadata or {})


def test_comparisons_reject_grid_and_observable_broadcasting():
    a = result_with([0, 1], [0, 0])
    b = result_with([0, 2], [0, 0])
    with pytest.raises(ValueError, match="identical time grids"):
        verify_bound_honesty(a, b, {"Z": SIGMA_Z})
    b.times = a.times.copy()
    b.observables["Z"] = np.array([0])
    with pytest.raises(ValueError, match="observable histories"):
        verify_bound_honesty(a, b, {"Z": SIGMA_Z})
    b.observables["Z"] = np.array([0, np.nan])
    with pytest.raises(ValueError):
        verify_bound_honesty(a, b, {"Z": SIGMA_Z})


@pytest.mark.parametrize("integral", [[0, -1], [0, np.nan], [1, 1], [0], [0, 2, 1]])
def test_invalid_stored_interval_estimates(integral):
    result = result_with([0, 1, 2], [0, 0, 0], metadata={"cumulative_residual_estimates": integral})
    with pytest.raises(ValueError):
        compute_cumulative_bounds(result, 1)


def test_tracker_refuses_invalid_steps_without_mutating_history():
    tracker = CertificateTracker(1)
    tracker.step(1, 2)
    for time, rate in [(0, 2), (np.nan, 2), (2, -1), (2, {(0, 1): -1, (1, 2): 2})]:
        with pytest.raises(ValueError):
            tracker.step(time, rate)
        assert (tracker.prev_time, tracker.prev_rate, tracker.cumulative_bound) == (1, 2, 0)
    with pytest.raises(ValueError):
        tracker.predict_horizon_error(np.inf)
    # Same-time event changes the outgoing rate without adding area.
    assert tracker.step(1, 3) == 0
    assert tracker.step(2, 3) == 3


def test_empty_edge_inventory_is_zero_and_empty_comparison_is_defined():
    assert evaluate_bound({}, 1, [0, 1]) == 0
    model = SpinChainModel(2)
    assert compute_local_residuals(model, all_up_state(2)) == {(0, 1): 0}
    assert _cluster_residual_rates(model, [QuantumCluster([0], I2 / 2), QuantumCluster([1], I2 / 2)]) == {(0, 1): 0}
    result = result_with([], [])
    assert verify_bound_honesty(result, result, {"Z": SIGMA_Z})["Z"].min_margin == 0

```

## `atlas/archive/080_projection_obstruction/080_certified_adaptive_quantum_dynamics/code/tests/test_spin_chains.py.md`

- original: `atlas/archive/080_projection_obstruction/080_certified_adaptive_quantum_dynamics/code/tests/test_spin_chains.py`
- sha256: `ee3d0b18d325c016f84bf553f90733d8398c053c86fb8473528a8c8790908639`
- words: 492

```python
"""Tests for spin chain models, Pauli algebra, and norm metrics.

AuthorityEffect: None.
"""

import pytest
import numpy as np
import scipy.linalg

from caqd.spin_chains import (
    TFIMChain,
    XXZChain,
    pauli_matrices,
    operator_norm,
    trace_norm,
    hilbert_schmidt_norm,
    partial_trace,
    pauli_on_site,
    two_body_op,
    staggered_magnetization,
    center_correlation,
    transverse_magnetization,
    neel_state,
    polarized_x_state,
    all_up_state,
)


def test_pauli_algebra():
    """Verify algebraic properties of single-qubit Pauli matrices."""
    p = pauli_matrices()
    X, Y, Z, I = p["X"], p["Y"], p["Z"], p["I"]
    
    # Involutory: sigma^2 = I
    np.testing.assert_allclose(X @ X, I, atol=1e-14)
    np.testing.assert_allclose(Y @ Y, I, atol=1e-14)
    np.testing.assert_allclose(Z @ Z, I, atol=1e-14)
    
    # Commutation: [X, Y] = 2i Z
    np.testing.assert_allclose(X @ Y - Y @ X, 2.0j * Z, atol=1e-14)
    np.testing.assert_allclose(Y @ Z - Z @ Y, 2.0j * X, atol=1e-14)
    np.testing.assert_allclose(Z @ X - X @ Z, 2.0j * Y, atol=1e-14)


def test_matrix_norms():
    """Verify spectral norm, Schatten-1 trace norm, and Hilbert-Schmidt norm."""
    diag = np.diag([3.0, -2.0, 1.0, 0.0])
    assert operator_norm(diag) == pytest.approx(3.0)
    assert trace_norm(diag) == pytest.approx(6.0)
    assert hilbert_schmidt_norm(diag) == pytest.approx(np.sqrt(9.0 + 4.0 + 1.0))
    
    # Zero matrix norm
    zero_mat = np.zeros((3, 3), dtype=complex)
    assert operator_norm(zero_mat) == 0.0
    assert trace_norm(zero_mat) == 0.0
    assert hilbert_schmidt_norm(zero_mat) == 0.0


def test_partial_trace():
    """Verify partial trace implementation on bipartite and multipartite systems."""
    # Bipartite state: Bell state (|00> + |11>)/sqrt(2)
    psi = np.array([1.0, 0.0, 0.0, 1.0], dtype=complex) / np.sqrt(2.0)
    rho_bell = np.outer(psi, psi.conj())
    
    # Tracing out site 1 leaves maximally mixed state I/2 on site 0
    rho_0 = partial_trace(rho_bell, [0], num_sites=2)
    np.testing.assert_allclose(rho_0, 0.5 * np.eye(2), atol=1e-14)
    
    # Tracing out site 0 leaves I/2 on site 1
    rho_1 = partial_trace(rho_bell, [1], num_sites=2)
    np.testing.assert_allclose(rho_1, 0.5 * np.eye(2), atol=1e-14)
    
    # Keeping all sites returns original state
    np.testing.assert_allclose(partial_trace(rho_bell, [0, 1], num_sites=2), rho_bell, atol=1e-14)
    
    # Keeping 0 sites returns total trace
    np.testing.assert_allclose(partial_trace(rho_bell, [], num_sites=2), np.array([[1.0]]), atol=1e-14)


def test_tfim_hermiticity_and_spectrum(tfim_n4):
    """Verify TFIM Hamiltonian is Hermitian and has real spectrum."""
    H = tfim_n4.H
    assert H.shape == (16, 16)
    np.testing.assert_allclose(H, H.conj().T, atol=1e-14)
    
    evals = scipy.linalg.eigvalsh(H)
    assert np.all(np.isreal(evals))
    
    # Check edges
    assert tfim_n4.edges == [(0, 1), (1, 2), (2, 3)]


def test_xxz_hermiticity_and_spectrum(xxz_n4):
    """Verify XXZ Hamiltonian is Hermitian and has real spectrum."""
    H = xxz_n4.H
    assert H.shape == (16, 16)
    np.testing.assert_allclose(H, H.conj().T, atol=1e-14)
    
    evals = scipy.linalg.eigvalsh(H)
    assert np.all(np.isreal(evals))
    assert xxz_n4.edges == [(0, 1), (1, 2), (2, 3)]


def test_periodic_boundary_conditions():
    """Verify periodic boundary conditions include wrap-around term."""
    tfim_p = TFIMChain(num_sites=4, J=1.0, h=1.0, periodic=True)
    assert tfim_p.edges == [(0, 1), (1, 2), (2, 3), (3, 0)]
    assert len(tfim_p.terms) == 4 + 4 # 4 1-local + 4 2-local


def test_observables_norm_and_hermiticity():
    """Verify standard observables are Hermitian with operator norm <= 1."""
    N = 4
    for obs in [staggered_magnetization(N), center_correlation(N), transverse_magnetization(N)]:
        np.testing.assert_allclose(obs, obs.conj().T, atol=1e-14)
        assert operator_norm(obs) <= 1.0 + 1e-12


def test_initial_states_purity():
    """Verify standard initial states are valid pure density matrices."""
    N = 4
    for state in [neel_state(N), polarized_x_state(N), all_up_state(N)]:
        np.testing.assert_allclose(state, state.conj().T, atol=1e-14)
        assert np.trace(state) == pytest.approx(1.0)
        # Pure state has Tr(rho^2) = 1
        assert np.real(np.trace(state @ state)) == pytest.approx(1.0)
        # Positive semidefinite
        evals = scipy.linalg.eigvalsh(state)
        assert np.all(evals >= -1e-14)


def test_invalid_parameters():
    """Verify model constructor catches invalid arguments."""
    with pytest.raises(ValueError):
        TFIMChain(num_sites=1)
    with pytest.raises(ValueError):
        pauli_on_site(np.eye(2), site=5, num_sites=4)
    with pytest.raises(ValueError):
        two_body_op(np.eye(2), np.eye(2), site1=2, site2=2, num_sites=4)

```

## `atlas/archive/080_projection_obstruction/080_certified_adaptive_quantum_dynamics/code/tests/__init__.py.md`

- original: `atlas/archive/080_projection_obstruction/080_certified_adaptive_quantum_dynamics/code/tests/__init__.py`
- sha256: `5c86ff4cd176914163f618dd4c2ec2d5670a40ece7fd9506188a8fe90f991df5`
- words: 6

```python
# Test suite package for CAQD

```

## `atlas/archive/080_projection_obstruction/080_certified_adaptive_quantum_dynamics/lean4/CAQD.lean.md`

- original: `atlas/archive/080_projection_obstruction/080_certified_adaptive_quantum_dynamics/lean4/CAQD.lean`
- sha256: `231c527aacda2c5a40537247ee5e2190621d133426f6b59467a7d345031dc0f8`
- words: 35

```lean
import CAQD.Core
import CAQD.Duhamel
import CAQD.LocalDecomposition
import CAQD.ErrorBound
import CAQD.ShortTimeRate
import CAQD.AxiomAudit

/-!
  # CAQD — Certified Adaptive Quantum Dynamics Formalization Root
  Formalizes computable error bounds for quantum dynamics under projection residuals.
  AuthorityEffect: None.
-/

```

## `atlas/archive/080_projection_obstruction/080_certified_adaptive_quantum_dynamics/lean4/lakefile.lean.md`

- original: `atlas/archive/080_projection_obstruction/080_certified_adaptive_quantum_dynamics/lean4/lakefile.lean`
- sha256: `9ff2e6250fa2fdedcf9006f8c77f084cd9239a292ad000c298c8e1f2699a500a`
- words: 18

```lean
import Lake
open Lake DSL

package "caqd_lean" where
  version := v!"0.1.0"

@[default_target]
lean_lib «CAQD» where
  srcDir := "."

```

## `atlas/archive/080_projection_obstruction/080_certified_adaptive_quantum_dynamics/lean4/CAQD/AxiomAudit.lean.md`

- original: `atlas/archive/080_projection_obstruction/080_certified_adaptive_quantum_dynamics/lean4/CAQD/AxiomAudit.lean`
- sha256: `ed5746db29d264cca288c2ccb71a98d18fb11e1a4ab56247f9dc5f3d0bd03b62`
- words: 56

```lean
import CAQD.ShortTimeRate

-- Core Duhamel bounds
#print axioms CAQD.abs_stepPairing_le_sumAbs
#print axioms CAQD.single_step_holder_bound
#print axioms CAQD.sumAbsPairing_le_bound
#print axioms CAQD.duhamel_observable_bound

-- Local edge decomposition and margin honesty
#print axioms CAQD.trajectory_residual_le_edge_sum
#print axioms CAQD.certificate_honesty
#print axioms CAQD.margin_nonnegative

-- Tolerance satisfaction and refinement monotonicity
#print axioms CAQD.certified_tolerance_satisfaction
#print axioms CAQD.refinement_monotonicity

-- Short-time rate consistency
#print axioms CAQD.single_step_rate
#print axioms CAQD.leading_linear_rate_matches_defect_sum

```

## `atlas/archive/080_projection_obstruction/080_certified_adaptive_quantum_dynamics/lean4/CAQD/Core.lean.md`

- original: `atlas/archive/080_projection_obstruction/080_certified_adaptive_quantum_dynamics/lean4/CAQD/Core.lean`
- sha256: `16cf0740101afc06dc7a9d0390aa82b2f88eb4b3ca2f1ce6328ecfda60875df3`
- words: 233

```lean
/-!
  # CAQD.Core — Operator Norms and Duality for Quantum Dynamics
  Formalization of finite-dimensional operator norms, Schatten-1 trace norm,
  and Hölder duality for Certified Adaptive Quantum Dynamics.
  AuthorityEffect: None.
-/

namespace CAQD

/-- An abstract operator space representing observables and density matrices. -/
structure OperatorSpace where
  Carrier : Type
  add : Carrier → Carrier → Carrier
  zero : Carrier
  smul : Int → Carrier → Carrier
  op_norm : Carrier → Nat      -- Scaled operator norm ||O||_∞ * C_scale
  trace_norm : Carrier → Nat   -- Scaled trace norm ||X||_1 * C_scale
  trace_pairing : Carrier → Carrier → Int -- Scaled Tr(O * X)

namespace OperatorSpace

variable (V : OperatorSpace)

/-- Hölder trace inequality: |Tr(O * X)| ≤ ||O||_∞ * ||X||_1 -/
def HolderProperty (V : OperatorSpace) : Prop :=
  ∀ (O X : V.Carrier),
    Int.natAbs (V.trace_pairing O X) ≤ V.op_norm O * V.trace_norm X

/-- Contraction under dual CPTP propagator: ||T†(O)||_∞ ≤ ||O||_∞ -/
def PropagatorContractive (V : OperatorSpace) (T_adj : V.Carrier → V.Carrier) : Prop :=
  ∀ (O : V.Carrier), V.op_norm (T_adj O) ≤ V.op_norm O

/-- Triangle inequality for Schatten-1 trace norm. -/
def TraceNormSubadditive (V : OperatorSpace) : Prop :=
  ∀ (X Y : V.Carrier), V.trace_norm (V.add X Y) ≤ V.trace_norm X + V.trace_norm Y

/-- Zero norm property. -/
def NormZero (V : OperatorSpace) : Prop :=
  V.op_norm V.zero = 0 ∧ V.trace_norm V.zero = 0

end OperatorSpace

end CAQD

```

## `atlas/archive/080_projection_obstruction/080_certified_adaptive_quantum_dynamics/lean4/CAQD/Duhamel.lean.md`

- original: `atlas/archive/080_projection_obstruction/080_certified_adaptive_quantum_dynamics/lean4/CAQD/Duhamel.lean`
- sha256: `07fa9b477c358d32fbe29fbe424a62c0cd1c8b029d66630bc318d1211766f844`
- words: 550

```lean
import CAQD.Core

namespace CAQD

/-- A step-wise quantum trajectory with residuals and propagators. -/
structure DiscreteTrajectory (V : OperatorSpace) where
  steps : Nat
  residual : Nat → V.Carrier        -- R_k at each time step k
  propagator_adj : Nat → V.Carrier → V.Carrier -- T†_{K-1-k} adjoint propagator
  contractive : ∀ k, V.PropagatorContractive (propagator_adj k)
  holder : V.HolderProperty

/-- Sum of residual trace norms up to step n: ∑_{k=0}^{n-1} ||R_k||_1. -/
def sumResidualNorms (V : OperatorSpace) (traj : DiscreteTrajectory V) : Nat → Nat
  | 0 => 0
  | k + 1 => sumResidualNorms V traj k + V.trace_norm (traj.residual k)

/-- Cumulative observable error bound B_O(K) along the trajectory:
    B_O(K) = ||O||_∞ * ∑_{k=0}^{K-1} ||R_k||_1. -/
def cumulativeBound (V : OperatorSpace) (traj : DiscreteTrajectory V) (O : V.Carrier) : Nat :=
  V.op_norm O * sumResidualNorms V traj traj.steps

/-- Exact observable error accumulation across steps:
    Tr(O * Δ_n) = ∑_{k=0}^{n-1} Tr( T†_{K-1-k}(O) * R_k ). -/
def stepPairing (V : OperatorSpace) (traj : DiscreteTrajectory V) (O : V.Carrier) : Nat → Int
  | 0 => 0
  | k + 1 => stepPairing V traj O k + V.trace_pairing (traj.propagator_adj k O) (traj.residual k)

/-- Sum of absolute pairing contributions: ∑_{k=0}^{n-1} |Tr(T†(O) * R_k)|. -/
def sumAbsPairing (V : OperatorSpace) (traj : DiscreteTrajectory V) (O : V.Carrier) : Nat → Nat
  | 0 => 0
  | k + 1 => sumAbsPairing V traj O k + Int.natAbs (V.trace_pairing (traj.propagator_adj k O) (traj.residual k))

/-- Absolute value of step pairing is bounded by sum of absolute values. -/
theorem abs_stepPairing_le_sumAbs (V : OperatorSpace) (traj : DiscreteTrajectory V) (O : V.Carrier) (n : Nat) :
    Int.natAbs (stepPairing V traj O n) ≤ sumAbsPairing V traj O n := by
  induction n with
  | zero =>
    dsimp [stepPairing, sumAbsPairing]
    exact Nat.le_refl 0
  | succ n ih =>
    dsimp [stepPairing, sumAbsPairing]
    have h_tri := Int.natAbs_add_le
      (stepPairing V traj O n)
      (V.trace_pairing (traj.propagator_adj n O) (traj.residual n))
    omega

/-- Theorem: Each step contribution is bounded by ||O||_∞ * ||R_k||_1. -/
theorem single_step_holder_bound (V : OperatorSpace) (traj : DiscreteTrajectory V) (O : V.Carrier) (k : Nat) :
    Int.natAbs (V.trace_pairing (traj.propagator_adj k O) (traj.residual k)) ≤
    V.op_norm O * V.trace_norm (traj.residual k) := by
  have h_holder := traj.holder (traj.propagator_adj k O) (traj.residual k)
  have h_contr := traj.contractive k O
  have h_mul_mono : V.op_norm (traj.propagator_adj k O) * V.trace_norm (traj.residual k) ≤
                    V.op_norm O * V.trace_norm (traj.residual k) := by
    apply Nat.mul_le_mul_right
    exact h_contr
  omega

/-- Lemma: Sum of absolute values is bounded by ||O||_∞ * sum of residual trace norms. -/
theorem sumAbsPairing_le_bound (V : OperatorSpace) (traj : DiscreteTrajectory V) (O : V.Carrier) (n : Nat) :
    sumAbsPairing V traj O n ≤ V.op_norm O * sumResidualNorms V traj n := by
  induction n with
  | zero =>
    dsimp [sumAbsPairing, sumResidualNorms]
    exact Nat.le_refl 0
  | succ m ih =>
    dsimp [sumAbsPairing, sumResidualNorms]
    have h_step := single_step_holder_bound V traj O m
    rw [Nat.mul_add]
    omega

/-- Master Duhamel Upper Bound Theorem:
    The absolute observable expectation error |Tr(O * Δ_K)| is bounded by B_O(K). -/
theorem duhamel_observable_bound (V : OperatorSpace) (traj : DiscreteTrajectory V) (O : V.Carrier) :
    Int.natAbs (stepPairing V traj O traj.steps) ≤ cumulativeBound V traj O := by
  dsimp [cumulativeBound]
  have h_abs := abs_stepPairing_le_sumAbs V traj O traj.steps
  have h_sum := sumAbsPairing_le_bound V traj O traj.steps
  omega

end CAQD

```

## `atlas/archive/080_projection_obstruction/080_certified_adaptive_quantum_dynamics/lean4/CAQD/ErrorBound.lean.md`

- original: `atlas/archive/080_projection_obstruction/080_certified_adaptive_quantum_dynamics/lean4/CAQD/ErrorBound.lean`
- sha256: `0aee372254c7e3734202ff11248f31d3f5a949a8d318085c1b588083b4c67c7f`
- words: 303

```lean
import CAQD.LocalDecomposition

namespace CAQD

/-- Tolerance Certification Theorem:
    Whenever the computable certificate bound satisfies B_O(K) ≤ ε,
    the true physical observable error |Tr(O(ρ - ρ̃))| is guaranteed to satisfy ≤ ε. -/
theorem certified_tolerance_satisfaction
    (V : OperatorSpace)
    (traj : DiscreteTrajectory V)
    (lat : LatticeResiduals)
    (O : V.Carrier)
    (tol : Nat)
    (h_res : ∀ k, V.trace_norm (traj.residual k) ≤ lat.total_residual_bound k)
    (h_bound : localCertificateBound V lat O traj.steps ≤ tol) :
    Int.natAbs (stepPairing V traj O traj.steps) ≤ tol := by
  have h_honesty := certificate_honesty V traj lat O h_res
  omega

/-- Helper: sumEdgeRates is monotonic in the edge rates. -/
theorem sumEdgeRates_le (r1 r2 : Nat → Nat → Nat) (k E : Nat)
    (h_le : ∀ e, r1 e k ≤ r2 e k) :
    sumEdgeRates r1 k E ≤ sumEdgeRates r2 k E := by
  induction E with
  | zero =>
    dsimp [sumEdgeRates]
    exact Nat.le_refl 0
  | succ E' ih =>
    dsimp [sumEdgeRates]
    have h_step := h_le E'
    omega

/-- Refinement Monotonicity:
    If a localized adaptation replaces edge rate ν_e with ν'_e ≤ ν_e,
    the resulting certificate bound is monotonically non-increasing. -/
theorem refinement_monotonicity
    (V : OperatorSpace)
    (lat lat' : LatticeResiduals)
    (O : V.Carrier)
    (steps : Nat)
    (h_edges : lat.num_edges = lat'.num_edges)
    (h_le : ∀ e k, lat'.edge_rate e k ≤ lat.edge_rate e k) :
    localCertificateBound V lat' O steps ≤ localCertificateBound V lat O steps := by
  dsimp [localCertificateBound]
  have h_sum_le : cumulativeLocalRateSum lat' steps ≤ cumulativeLocalRateSum lat steps := by
    induction steps with
    | zero =>
      dsimp [cumulativeLocalRateSum]
      exact Nat.le_refl 0
    | succ n ih =>
      dsimp [cumulativeLocalRateSum]
      have h_edge_le : sumEdgeRates lat'.edge_rate n lat'.num_edges ≤
                       sumEdgeRates lat.edge_rate n lat.num_edges := by
        rw [← h_edges]
        exact sumEdgeRates_le lat'.edge_rate lat.edge_rate n lat.num_edges (fun e => h_le e n)
      omega
  have h_mul := Nat.mul_le_mul_left (V.op_norm O) h_sum_le
  exact h_mul

end CAQD

```

## `atlas/archive/080_projection_obstruction/080_certified_adaptive_quantum_dynamics/lean4/CAQD/LocalDecomposition.lean.md`

- original: `atlas/archive/080_projection_obstruction/080_certified_adaptive_quantum_dynamics/lean4/CAQD/LocalDecomposition.lean`
- sha256: `27249facf6af37c727101ceda633d1449edb84f663fcdd9567b1fda741c70d15`
- words: 476

```lean
import CAQD.Duhamel

namespace CAQD

/-- Sum of edge rates at step k across E edges: ∑_{e=0}^{E-1} ν_e(k). -/
def sumEdgeRates (edge_rate : Nat → Nat → Nat) (k : Nat) : Nat → Nat
  | 0 => 0
  | e + 1 => sumEdgeRates edge_rate k e + edge_rate e k

/-- A spatial quantum lattice with local edge residuals. -/
structure LatticeResiduals where
  num_edges : Nat
  edge_rate : Nat → Nat → Nat -- edge_rate e k = ν_e(k)
  total_residual_bound : Nat → Nat -- upper bound on ||R_k||_1
  subadditivity : ∀ k,
    total_residual_bound k ≤ sumEdgeRates edge_rate k num_edges

/-- Cumulative local bound sum across all edges and time steps:
    ∑_{k=0}^{n-1} ∑_{e=0}^{E-1} ν_e(k). -/
def cumulativeLocalRateSum (lat : LatticeResiduals) : Nat → Nat
  | 0 => 0
  | k + 1 => cumulativeLocalRateSum lat k + sumEdgeRates lat.edge_rate k lat.num_edges

/-- Full edge-decomposed observable certificate bound:
    B_O(K) = ||O||_∞ * ∑_{k=0}^{K-1} ∑_{e} ν_e(k). -/
def localCertificateBound (V : OperatorSpace) (lat : LatticeResiduals) (O : V.Carrier) (steps : Nat) : Nat :=
  V.op_norm O * cumulativeLocalRateSum lat steps

/-- Theorem: Trajectory residual sum is bounded by edge rate sum. -/
theorem trajectory_residual_le_edge_sum
    (V : OperatorSpace)
    (traj : DiscreteTrajectory V)
    (lat : LatticeResiduals)
    (h_res : ∀ k, V.trace_norm (traj.residual k) ≤ lat.total_residual_bound k)
    (n : Nat) :
    sumResidualNorms V traj n ≤ cumulativeLocalRateSum lat n := by
  induction n with
  | zero =>
    dsimp [sumResidualNorms, cumulativeLocalRateSum]
    exact Nat.le_refl 0
  | succ m ih =>
    dsimp [sumResidualNorms, cumulativeLocalRateSum]
    have h_sub := lat.subadditivity m
    have h_k := h_res m
    omega

/-- Theorem: Certificate Honesty — The exact observable expectation error is bounded by
    the computable edge-decomposed certificate bound B_O. -/
theorem certificate_honesty
    (V : OperatorSpace)
    (traj : DiscreteTrajectory V)
    (lat : LatticeResiduals)
    (O : V.Carrier)
    (h_res : ∀ k, V.trace_norm (traj.residual k) ≤ lat.total_residual_bound k) :
    Int.natAbs (stepPairing V traj O traj.steps) ≤ localCertificateBound V lat O traj.steps := by
  have h_duhamel := duhamel_observable_bound V traj O
  dsimp [cumulativeBound] at h_duhamel
  dsimp [localCertificateBound]
  have h_traj_le := trajectory_residual_le_edge_sum V traj lat h_res traj.steps
  have h_mul_mono : V.op_norm O * sumResidualNorms V traj traj.steps ≤
                    V.op_norm O * cumulativeLocalRateSum lat traj.steps := by
    apply Nat.mul_le_mul_left
    exact h_traj_le
  omega

/-- Certificate Margin: Margin_O = B_O - |Tr(O * Δ)|. -/
def certificateMargin
    (V : OperatorSpace)
    (traj : DiscreteTrajectory V)
    (lat : LatticeResiduals)
    (O : V.Carrier) : Int :=
  (localCertificateBound V lat O traj.steps : Int) - (Int.natAbs (stepPairing V traj O traj.steps) : Int)

/-- Margin Non-Negativity Theorem: Margin_O ≥ 0.
    Asserts that the certificate bound never underestimates the exact error. -/
theorem margin_nonnegative
    (V : OperatorSpace)
    (traj : DiscreteTrajectory V)
    (lat : LatticeResiduals)
    (O : V.Carrier)
    (h_res : ∀ k, V.trace_norm (traj.residual k) ≤ lat.total_residual_bound k) :
    0 ≤ certificateMargin V traj lat O := by
  dsimp [certificateMargin]
  have h_honesty := certificate_honesty V traj lat O h_res
  omega

end CAQD

```

## `atlas/archive/080_projection_obstruction/080_certified_adaptive_quantum_dynamics/lean4/CAQD/ShortTimeRate.lean.md`

- original: `atlas/archive/080_projection_obstruction/080_certified_adaptive_quantum_dynamics/lean4/CAQD/ShortTimeRate.lean`
- sha256: `55994d4227a8d94fb4858951b6aa344faedb6073b5ab97af70629283bbda913b`
- words: 211

```lean
import CAQD.ErrorBound

namespace CAQD

/-- Single step bound evaluation (t = 1 step). -/
theorem single_step_rate
    (V : OperatorSpace)
    (lat : LatticeResiduals)
    (O : V.Carrier) :
    localCertificateBound V lat O 1 =
    V.op_norm O * sumEdgeRates lat.edge_rate 0 lat.num_edges := by
  dsimp [localCertificateBound, cumulativeLocalRateSum]
  rw [Nat.zero_add]

/-- Helper: sumEdgeRates equivalence under pointwise equal rates. -/
theorem sumEdgeRates_eq (r1 r2 : Nat → Nat → Nat) (k E : Nat)
    (h_eq : ∀ e, r1 e k = r2 e k) :
    sumEdgeRates r1 k E = sumEdgeRates r2 k E := by
  induction E with
  | zero =>
    dsimp [sumEdgeRates]
  | succ E' ih =>
    dsimp [sumEdgeRates]
    rw [ih, h_eq E']

/-- PO-000 Theorem 5.1 Short-time defect comparison:
    At short times, the leading linear coefficient of the certificate bound
    matches the sum of initial normal defect rates ∑_e ν_e(0). -/
theorem leading_linear_rate_matches_defect_sum
    (V : OperatorSpace)
    (lat : LatticeResiduals)
    (O : V.Carrier)
    (initial_rates : Nat → Nat)
    (h_init : ∀ e, lat.edge_rate e 0 = initial_rates e) :
    localCertificateBound V lat O 1 =
    V.op_norm O * sumEdgeRates (fun e _ => initial_rates e) 0 lat.num_edges := by
  rw [single_step_rate]
  have h_sum := sumEdgeRates_eq lat.edge_rate (fun e _ => initial_rates e) 0 lat.num_edges (fun e => h_init e)
  rw [h_sum]

end CAQD

```

## `atlas/archive/080_projection_obstruction/080_certified_adaptive_quantum_dynamics/scripts/build_paper_artifacts.py.md`

- original: `atlas/archive/080_projection_obstruction/080_certified_adaptive_quantum_dynamics/scripts/build_paper_artifacts.py`
- sha256: `dd2362d42b1b059d0e3cd14a3c3ed0aacf89a307f642c251b019bc239c876aa5`
- words: 683

```python
#!/usr/bin/env python3
"""Build PO-033's .tex and .pdf from canonical Markdown.

Rendering the manuscript is not evidence for any claim in it, and a clean
LaTeX run certifies nothing about the mathematics.
"""

from __future__ import annotations

import argparse
import hashlib
import os
import re
import shutil
import subprocess
import tempfile
from pathlib import Path

PACKAGE_ROOT = Path(__file__).resolve().parents[1]
PAPER_MD = PACKAGE_ROOT / "certified_adaptive_quantum_dynamics.md"
PREAMBLE = PACKAGE_ROOT / "scripts" / "obstruction-preamble.tex"
TEX_OUT = PACKAGE_ROOT / "certified_adaptive_quantum_dynamics.tex"
PDF_OUT = PACKAGE_ROOT / "certified_adaptive_quantum_dynamics.pdf"

SOURCE_EPOCH = 1791676800  # 2026-10-11 UTC, fixed for this reviewed artifact.


def need(tool: str) -> str:
    path = shutil.which(tool)
    if not path:
        raise SystemExit(f"BLOCKED: {tool} not found on PATH")
    return path


def build_tex(destination: Path) -> Path:
    pandoc = need("pandoc")
    cmd = [
        pandoc,
        str(PAPER_MD),
        "--from",
        "markdown+tex_math_dollars+tex_math_single_backslash+pipe_tables+raw_tex+backtick_code_blocks+fenced_code_attributes",
        "--to",
        "latex",
        "--standalone",
        "--pdf-engine",
        "xelatex",
        "--include-in-header",
        str(PREAMBLE),
        "--no-highlight",
        "--wrap",
        "preserve",
        "-V",
        "geometry:margin=1in",
        "-V",
        "linkcolor=RoyalBlue",
        "-o",
        str(destination),
    ]
    run = subprocess.run(cmd, cwd=PACKAGE_ROOT, capture_output=True, timeout=1800)
    err = run.stderr.decode("utf-8", errors="replace")
    if run.returncode != 0:
        raise SystemExit("pandoc failed:\n" + run.stdout.decode("utf-8", errors="replace") + err)
    for line in err.strip().splitlines()[:10]:
        if line.strip():
            print(f"    pandoc: {line}")

    tex_text = destination.read_text(encoding="utf-8")

    source = PAPER_MD.read_text(encoding="utf-8")
    title = re.search(r"^# (.+)$", source, re.M).group(1)
    if title != "Certified Adaptive Quantum Dynamics from Projection Residuals":
        raise ValueError("unexpected manuscript title; update the rendering contract explicitly")
    for field in ("Subtitle", "Authors", "Date", "Version"):
        if re.search(r"^\*\*" + field + r":\*\* (.+)$", source, re.M) is None:
            raise ValueError(f"missing canonical manuscript field: {field}")
    digest = hashlib.sha256(PAPER_MD.read_bytes()).hexdigest()

    # Keep authors, date, version, and subtitle from the canonical body; the
    # title replacement must not inject stale metadata or duplicate the header.
    header_block = r"""\begin{center}
{\LARGE\bfseries Certified Adaptive Quantum Dynamics from Projection Residuals \par}
\end{center}"""

    # Replace markdown main section title with centered zero-line header block
    tex_text, title_count = re.subn(
        r"\\hypertarget\{certified-adaptive-quantum-dynamics-from-projection-residuals\}\{%?\s*"
        r"\\section\{Certified Adaptive Quantum Dynamics from Projection Residuals\}"
        r"\\label\{certified-adaptive-quantum-dynamics-from-projection-residuals\}\}",
        lambda m: header_block,
        tex_text,
        count=1,
    )
    if title_count == 0:
        # Pandoc 3.1.11 emits a section/label without the older hypertarget
        # wrapper. Match that complete known form, retaining fail-closed title
        # validation rather than replacing an arbitrary first section.
        tex_text, title_count = re.subn(
            r"\\section\{Certified Adaptive Quantum Dynamics from Projection Residuals\}"
            r"\\label\{certified-adaptive-quantum-dynamics-from-projection-residuals\}",
            lambda m: header_block, tex_text, count=1,
        )
    if title_count != 1:
        raise ValueError("canonical title wrapper not found in generated TeX")

    # Replace any \maketitle
    tex_text = tex_text.replace(r"\maketitle", "")
    tex_text = tex_text.replace(r"% add subtitle to \maketitle", r"% add subtitle to title block")

    # Remove any horizontal rules injected around title
    tex_text = re.sub(r"\\begin\{center\}\\rule\{[^\}]+\}\{[^\}]+\}\\end\{center\}", "", tex_text)

    # Sanitize any accidental authorityeffect tokens
    tex_text = re.sub(r"(?i)authorityeffect\s*:\s*none\.?", "", tex_text)
    tex_text = tex_text.replace(r"\textbf{AuthorityEffect}", r"\textbf{Authority status}")
    tex_text = tex_text.replace("AuthorityEffect", "Authority status")
    marker = "manuscript-sha256:" + digest
    tex_text = tex_text.replace(r"\begin{document}",
                               "% " + marker + "\n"
                               + r"\hypersetup{pdfkeywords={" + marker + "}}\n"
                               + r"\begin{document}")

    destination.write_text(tex_text.replace("\r\n", "\n").replace("\r", "\n"), encoding="utf-8")
    return destination


def build_pdf(tex: Path, destination: Path) -> Path:
    xelatex = need("xelatex")
    env = dict(os.environ)
    env["SOURCE_DATE_EPOCH"] = str(SOURCE_EPOCH)
    env["FORCE_SOURCE_DATE"] = "1"
    with tempfile.TemporaryDirectory() as raw_tmp:
        tmp = Path(raw_tmp)
        work = tmp / tex.name
        shutil.copyfile(tex, work)
        for index in (1, 2, 3):
            run = subprocess.run(
                [
                    xelatex,
                    "-interaction=nonstopmode",
                    "-halt-on-error",
                    "-file-line-error",
                    work.name,
                ],
                cwd=tmp,
                capture_output=True,
                timeout=1800,
                env=env,
            )
            log = tmp / (work.stem + ".log")
            tail = ""
            if log.exists():
                log_text = log.read_text(encoding="utf-8", errors="replace")
                shutil.copyfile(log, destination.with_suffix(".log"))
                if "Missing character:" in log_text:
                    raise SystemExit("xelatex reported missing glyphs; inspect the manuscript fonts")
                if "Overfull \\hbox" in log_text:
                    overfull_lines = [l for l in log_text.splitlines() if "Overfull \\hbox" in l]
                    raise SystemExit(f"xelatex reported overfull lines: {overfull_lines[:3]}")
                tail = "\n".join(log_text.splitlines()[-40:])
            if run.returncode != 0:
                raise SystemExit(f"xelatex pass {index} failed:\n{tail}")
            print(f"    xelatex pass {index} complete.")
        shutil.copyfile(tmp / (tex.stem + ".pdf"), destination)
        for suffix in (".log", ".aux", ".toc"):
            generated = tmp / (tex.stem + suffix)
            if generated.exists():
                shutil.copyfile(generated, destination.with_suffix(suffix))
    return destination


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--tex-only", action="store_true")
    args = parser.parse_args()

    print(f"Building .tex: {TEX_OUT}")
    with tempfile.TemporaryDirectory() as raw_tmp:
        tmp = Path(raw_tmp)
        tex, pdf = tmp / TEX_OUT.name, tmp / PDF_OUT.name
        build_tex(tex)
        if args.tex_only:
            shutil.copyfile(tex, TEX_OUT)
            return
        print(f"Building .pdf: {PDF_OUT}")
        try:
            build_pdf(tex, pdf)
        finally:
            # Preserve compiler diagnostics even when a build fails. Successful
            # manuscript artifacts are replaced only after build_pdf returns.
            for suffix in (".log", ".aux", ".toc"):
                generated = pdf.with_suffix(suffix)
                if generated.exists():
                    shutil.copyfile(generated, PDF_OUT.with_suffix(suffix))
        shutil.copyfile(tex, TEX_OUT)
        shutil.copyfile(pdf, PDF_OUT)
    print("Build complete.")


if __name__ == "__main__":
    main()

```

## `atlas/archive/080_projection_obstruction/080_certified_adaptive_quantum_dynamics/scripts/rebuild_release.py.md`

- original: `atlas/archive/080_projection_obstruction/080_certified_adaptive_quantum_dynamics/scripts/rebuild_release.py`
- sha256: `69bf383930edd9a4da7ef0ce5024a807e9da717ed48fc6de068ec8e8b746a897`
- words: 840

```python
#!/usr/bin/env python3
"""Build deterministic release manifests and ZIP bundle for PO-033.

AuthorityEffect: None. Packaging bytes is not evidence for any claim.
"""

from __future__ import annotations

import argparse
import hashlib
import re
import sys
import zipfile
from pathlib import Path, PurePosixPath

PACKAGE_ROOT = Path(__file__).resolve().parents[1]
ARCHIVE_NAME = "certified_adaptive_quantum_dynamics_2026-10-01.zip"
ARCHIVE_PREFIX = "certified_adaptive_quantum_dynamics"
ZIP_DATE = (2026, 10, 1, 12, 0, 0)

EXCLUDED_DIRS = {
    ".git",
    ".venv",
    "venv",
    "__pycache__",
    ".pytest_cache",
    ".mypy_cache",
    ".ruff_cache",
    ".ipynb_checkpoints",
    ".lake",
    "dist",
    "build",
    "htmlcov",
    "scratch",
}
EXCLUDED_NAMES = {".coverage", "cov.json", "coverage.xml"}
EXCLUDED_SUFFIXES = {".pyc", ".pyo", ".out"}


def sha256_of(path: Path) -> str:
    h = hashlib.sha256()
    with path.open("rb") as f:
        for chunk in iter(lambda: f.read(1 << 20), b""):
            h.update(chunk)
    return h.hexdigest()


def enumerate_payload(root: Path) -> list[str]:
    """Enumerate relative POSIX paths of all payload files in UTF-8 ordinal order."""
    payload: list[str] = []
    for p in root.rglob("*"):
        rel = p.relative_to(root)
        if any(part in EXCLUDED_DIRS or part.endswith((".egg-info", ".dist-info")) for part in rel.parts):
            continue
        if p.is_symlink():
            raise ValueError(f"symlink is not a release payload: {rel}")
        if not p.is_file():
            continue
        if p.name in EXCLUDED_NAMES or p.suffix in EXCLUDED_SUFFIXES:
            continue
        rel_posix = rel.as_posix()
        if rel_posix in ("SHA256SUMS", "MANIFEST.sha256") or rel_posix.endswith(".zip"):
            continue
        payload.append(rel_posix)
    payload.sort(key=lambda s: s.encode("utf-8"))
    return payload


def parse_manifest(data: str) -> dict[str, str]:
    """Reject malformed, empty, duplicate, ambiguous, or escaping inventories."""
    entries = {}
    seen = set()
    for line in data.splitlines():
        match = re.fullmatch(r"([0-9a-f]{64})  (.+)", line)
        if match is None:
            raise ValueError("malformed checksum record")
        digest, name = match.groups()
        path = PurePosixPath(name)
        if (path.is_absolute() or path.as_posix() != name
                or ".." in path.parts or "\\" in name
                or any(ord(c) < 32 for c in name) or name.casefold() in seen):
            raise ValueError(f"unsafe or duplicate manifest path: {name}")
        seen.add(name.casefold())
        entries[name] = digest
    if not entries:
        raise ValueError("empty manifest")
    return entries


def generate_manifests(root: Path) -> tuple[dict[str, str], dict[str, str]]:
    payload = enumerate_payload(root)
    
    # 1. MANIFEST.sha256 covers exactly the payload files
    manifest_entries = {rel: sha256_of(root / rel) for rel in payload}
    manifest_lines = [
        f"{digest}  {rel}"
        for rel, digest in sorted(manifest_entries.items(), key=lambda pair: pair[0].encode("utf-8"))
    ]
    manifest_bytes = ("\n".join(manifest_lines) + "\n").encode("utf-8")
    (root / "MANIFEST.sha256").write_bytes(manifest_bytes)

    # 2. SHA256SUMS covers payload files PLUS MANIFEST.sha256
    manifest_sha = hashlib.sha256(manifest_bytes).hexdigest()
    sums_entries = dict(manifest_entries)
    sums_entries["MANIFEST.sha256"] = manifest_sha
    sums_lines = [
        f"{digest}  {rel}"
        for rel, digest in sorted(sums_entries.items(), key=lambda pair: pair[0].encode("utf-8"))
    ]
    sums_bytes = ("\n".join(sums_lines) + "\n").encode("utf-8")
    (root / "SHA256SUMS").write_bytes(sums_bytes)

    return manifest_entries, sums_entries


def build_archive(root: Path, archive_path: Path) -> None:
    # Read all files that must be packed: all payload files plus MANIFEST.sha256 and SHA256SUMS
    payload = enumerate_payload(root)
    all_members = sorted(
        [*payload, "MANIFEST.sha256", "SHA256SUMS"],
        key=lambda s: s.encode("utf-8")
    )
    
    seen: set[str] = set()
    with zipfile.ZipFile(
        archive_path, "w", compression=zipfile.ZIP_DEFLATED, compresslevel=9
    ) as archive:
        for rel in all_members:
            key = rel.casefold()
            if key in seen:
                raise ValueError(f"duplicate archive member: {rel}")
            seen.add(key)
            member_name = f"{ARCHIVE_PREFIX}/{rel}"
            info = zipfile.ZipInfo(filename=member_name, date_time=ZIP_DATE)
            info.create_system = 3  # Unix
            info.external_attr = 0o100644 << 16
            info.compress_type = zipfile.ZIP_DEFLATED
            data = (root / rel).read_bytes()
            archive.writestr(info, data)


def verify_release(root: Path, archive_path: Path | None) -> bool:
    """Verify every declared hash, exact inventory, and (when supplied) ZIP bytes.

    archive_path=None is an explicitly extracted-bundle check, not a ZIP check.
    """
    try:
        payload = enumerate_payload(root)
        manifest_map = parse_manifest((root / "MANIFEST.sha256").read_text(encoding="utf-8"))
        sums_map = parse_manifest((root / "SHA256SUMS").read_text(encoding="utf-8"))
        if set(manifest_map) != set(payload):
            raise ValueError("MANIFEST.sha256 inventory differs from payload")
        if set(sums_map) != set(payload) | {"MANIFEST.sha256"}:
            raise ValueError("SHA256SUMS inventory differs from payload plus manifest")
        for entries in (manifest_map, sums_map):
            for name, digest in entries.items():
                if sha256_of(root / name) != digest:
                    raise ValueError(f"hash mismatch: {name}")
        if archive_path is not None:
            expected = {f"{ARCHIVE_PREFIX}/{name}" for name in [*payload, "MANIFEST.sha256", "SHA256SUMS"]}
            with zipfile.ZipFile(archive_path) as archive:
                names = archive.namelist()
                if len({name.casefold() for name in names}) != len(names):
                    raise ValueError("duplicate ZIP member")
                if set(names) != expected:
                    raise ValueError("ZIP inventory differs from release inventory")
                for info in archive.infolist():
                    if info.external_attr >> 16 != 0o100644 or info.date_time != ZIP_DATE:
                        raise ValueError(f"noncanonical ZIP metadata: {info.filename}")
                    relative = info.filename[len(ARCHIVE_PREFIX) + 1:]
                    if archive.read(info) != (root / relative).read_bytes():
                        raise ValueError(f"ZIP content mismatch: {relative}")
    except (OSError, ValueError, zipfile.BadZipFile) as exc:
        print(f"FAIL: {exc}")
        return False
    scope = "release ZIP" if archive_path is not None else "extracted payload (ZIP not checked)"
    print(f"OK: Verified {len(payload)} payload files, 2 manifests, and {scope}.")
    return True


def update_verify_deposit(root: Path, all_files: list[str]) -> None:
    vd_path = root / "verify_deposit.py"
    if not vd_path.is_file():
        return
    text = vd_path.read_text(encoding="utf-8")
    # Update REQUIRED_FILES
    req_files = sorted(all_files, key=lambda s: s.encode("utf-8"))
    replacement = f"REQUIRED_FILES = {req_files!r}"
    text = re.sub(r"REQUIRED_FILES\s*=\s*\[[^\]]*\]", replacement, text)
    # Update claim ledger reference if needed
    text = text.replace("'claim_ledger.md'", "'033_certified_adaptive_quantum_dynamics_claim_ledger.md'")
    text = text.replace('"claim_ledger.md"', '"033_certified_adaptive_quantum_dynamics_claim_ledger.md"')
    vd_path.write_text(text, encoding="utf-8")


def main() -> int:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--check", action="store_true", help="Check manifests and release archive without rebuilding")
    parser.add_argument("--extracted", action="store_true", help="Check an extracted bundle without requiring its outer ZIP")
    args = parser.parse_args()
    if args.extracted and not args.check:
        parser.error("--extracted requires --check")

    archive_path = PACKAGE_ROOT / ARCHIVE_NAME

    if args.check:
        ok = verify_release(PACKAGE_ROOT, None if args.extracted else archive_path)
        return 0 if ok else 1

    # First update verify_deposit.py with candidate files
    pre_payload = enumerate_payload(PACKAGE_ROOT)
    all_release_files = sorted([*pre_payload, "MANIFEST.sha256", "SHA256SUMS"], key=lambda s: s.encode("utf-8"))
    update_verify_deposit(PACKAGE_ROOT, all_release_files)

    # Now generate manifests with updated verify_deposit.py
    generate_manifests(PACKAGE_ROOT)

    # Build release zip
    print(f"Building archive: {archive_path.name}")
    build_archive(PACKAGE_ROOT, archive_path)

    # Verify release
    ok = verify_release(PACKAGE_ROOT, archive_path)
    if ok:
        print(f"SUCCESS: {archive_path.name} built and verified.")
        return 0
    return 1


if __name__ == "__main__":
    sys.exit(main())

```

## `atlas/archive/080_projection_obstruction/080_certified_adaptive_quantum_dynamics/scripts/replay_notebook.py.md`

- original: `atlas/archive/080_projection_obstruction/080_certified_adaptive_quantum_dynamics/scripts/replay_notebook.py`
- sha256: `14d1baad2db15ea7fc741d259ff7cd7407da082c79b438356a6cbad66acbf926`
- words: 113

```python
#!/usr/bin/env python3
"""Replay committed notebook code cells in a fresh headless Python process."""

import argparse
import json
import os
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--from-notebook-dir", action="store_true")
    args = parser.parse_args()
    os.environ["MPLBACKEND"] = "Agg"
    os.chdir(ROOT / "jupyter_notebooks" if args.from_notebook_dir else ROOT)
    notebook = json.loads((ROOT / "jupyter_notebooks/001_reviewer_adaptive_quantum.ipynb").read_text(encoding="utf-8"))
    scope = {"__name__": "__notebook_replay__"}
    count = 0
    for index, cell in enumerate(notebook["cells"]):
        if cell["cell_type"] == "code":
            if cell["outputs"] or cell["execution_count"] is not None:
                raise ValueError("committed notebook must have cleared outputs and execution counts")
            exec(compile("".join(cell["source"]), f"notebook-cell-{index}", "exec"), scope)
            count += 1
    import matplotlib.pyplot as plt
    plt.close("all")
    print(f"OK: {count} notebook code cells replayed from {Path.cwd().name}; no live widgets tested")


if __name__ == "__main__":
    main()

```

## `atlas/archive/080_projection_obstruction/080_certified_adaptive_quantum_dynamics/scripts/reproduce_review.py.md`

- original: `atlas/archive/080_projection_obstruction/080_certified_adaptive_quantum_dynamics/scripts/reproduce_review.py`
- sha256: `8a404f7e648590a33575f53828db9f9f2540c410b51000f8beba7b2f70f7f891`
- words: 417

```python
#!/usr/bin/env python3
"""Reproduce small-chain review observations; sampled estimates are uncertified."""

import argparse
import json
import platform
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "code"))
import numpy as np
import scipy
import caqd
from caqd.adaptive import QuantumCluster, _cluster_residual_rates


def observations():
    times = np.linspace(0, 0.4, 9)
    rows = []
    for model_name, n, observable in [("TFIM", 4, "C_mid"), ("XXZ", 4, "M_stag"), ("TFIM", 6, "C_mid")]:
        if model_name == "TFIM":
            model, rho0 = caqd.TFIMChain(n, J=1, h=1), caqd.polarized_x_state(n)
        else:
            model, rho0 = caqd.XXZChain(n, J=1, delta=1, h=0.2), caqd.neel_state(n)
        obs = {observable: caqd.center_correlation(n) if observable == "C_mid" else caqd.staggered_magnetization(n)}
        exact = caqd.evolve_exact(model, rho0, times, obs)
        for method in ["mean_field", "adaptive"]:
            result = (caqd.evolve_mean_field(model, rho0, times, obs) if method == "mean_field"
                      else caqd.evolve_adaptive(model, rho0, obs, times, tol=0.1,
                                                max_bond=4, refine_threshold=0.03))
            comparison = caqd.verify_bound_honesty(exact, result, obs)[observable]
            rows.append({
                "model": model_name, "N": n, "observable": observable, "method": method,
                "max_reference_error": float(comparison.true_errors.max()),
                "final_sampled_estimate": float(comparison.certified_bounds[-1]),
                "min_sampled_margin": comparison.min_margin,
                "sampled_margin_nonnegative": comparison.is_honest,
                "final_clusters": result.metadata.get("final_clusters"),
                "estimated_target_met": result.metadata.get("estimated_target_met"),
            })
    model, rho = caqd.TFIMChain(2), caqd.all_up_state(2)
    obs = {"ZZ": caqd.center_correlation(2)}
    result = caqd.evolve_adaptive(model, rho, obs, [0, 0.2], max_bond=1)
    exact = caqd.evolve_exact(model, rho, [0, 0.2], obs)
    bell = np.array([1, 0, 0, 1]) / np.sqrt(2)
    boundary_model = caqd.SpinChainModel(3)
    h = np.kron(caqd.pauli_matrices()["Z"], caqd.pauli_matrices()["Z"])
    from caqd.spin_chains import LocalTerm
    boundary_model.terms.append(LocalTerm("2-local", (1, 2), h, np.kron(np.eye(2), h)))
    clusters = [QuantumCluster([0, 1], np.outer(bell, bell)), QuantumCluster([2], np.eye(2) / 2)]
    _, marginal_rate = caqd.compute_edge_residual(np.eye(2) / 2, np.eye(2) / 2, h)
    return {
        "certificate_status": "HEURISTIC_UNCERTIFIED",
        "configuration": {"times": times.tolist(), "adaptive_tol": 0.1,
                          "cluster_ceiling_qubits": 4, "refine_threshold": 0.03,
                          "TFIM": {"J": 1, "h": 1, "initial": "polarized_x"},
                          "XXZ": {"J": 1, "delta": 1, "h": 0.2, "initial": "neel"},
                          "periodic": False},
        "rows": rows,
        "counterexamples": {
            "two_qubit_final_rate": float(result.total_rates[-1]),
            "two_qubit_final_sampled_estimate": float(caqd.compute_cumulative_bounds(result, 1)[-1]),
            "two_qubit_reference_ZZ_error": float(abs(exact.expectation("ZZ")[-1] - result.expectation("ZZ")[-1])),
            "bell_boundary_site_marginal_rate": marginal_rate,
            "bell_boundary_full_cluster_rate": _cluster_residual_rates(boundary_model, clusters)[(1, 2)],
        },
    }


def close_records(actual, stored):
    """Numerical replay with stated tolerance; environment labels are historical."""
    if isinstance(actual, dict):
        return actual.keys() == stored.keys() and all(close_records(v, stored[k]) for k, v in actual.items())
    if isinstance(actual, list):
        return len(actual) == len(stored) and all(close_records(a, b) for a, b in zip(actual, stored))
    if isinstance(actual, float):
        return bool(np.isclose(actual, stored, rtol=1e-10, atol=1e-12))
    return actual == stored


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--write", action="store_true", help="Replace the committed review observations")
    parser.add_argument("--check", action="store_true", help="Compare a fresh replay with the committed observations")
    args = parser.parse_args()
    report = observations()
    destination = ROOT / "review_observations.json"
    if args.write:
        report["recorded_environment"] = {"python": platform.python_version(), "numpy": np.__version__,
                                          "scipy": scipy.__version__, "caqd": caqd.__version__}
        destination.write_text(json.dumps(report, indent=2) + "\n", encoding="utf-8")
        print(f"Wrote {destination.name}: {len(report['rows'])} numerical reference comparisons")
    elif args.check:
        stored = json.loads(destination.read_text(encoding="utf-8"))
        stored.pop("recorded_environment")
        if not close_records(report, stored):
            raise SystemExit("FAIL: numerical review observations changed")
        print("OK: review observations reproduced (rtol=1e-10, atol=1e-12); no numerical certificate")
    else:
        print(json.dumps(report, indent=2))


if __name__ == "__main__":
    main()

```

## `atlas/archive/080_projection_obstruction/080_certified_adaptive_quantum_dynamics/tools/rebuild_release.py.md`

- original: `atlas/archive/080_projection_obstruction/080_certified_adaptive_quantum_dynamics/tools/rebuild_release.py`
- sha256: `ba59b92102ffcc1cbe11f3b2c7dd09f3bb5c81736de0b41a18c01e389c124d9c`
- words: 19

```python
#!/usr/bin/env python3
"""Redirect to scripts/rebuild_release.py."""
import sys
from pathlib import Path

scripts_tool = Path(__file__).resolve().parent.parent / "scripts" / "rebuild_release.py"
exec(scripts_tool.read_text(encoding="utf-8"))

```
