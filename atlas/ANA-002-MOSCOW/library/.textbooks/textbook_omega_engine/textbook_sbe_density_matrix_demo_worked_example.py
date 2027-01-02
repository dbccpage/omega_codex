"""
Worked Example: "hello world" → SBE Density Matrix

This script demonstrates the complete mathematical pipeline from text to
density matrix observables. Run this to see actual numbers.

Prerequisites:
  - Build anomalon_core: cd anomalon_kernel/omega_core && maturin develop

Usage:
  python demo_worked_example.py
"""

import numpy as np
from typing import List, Tuple

# =============================================================================
# §2: Character Binning
# =============================================================================

def char_to_bin(c: str) -> int:
    """Map character to bin index (d=28)."""
    if 'a' <= c <= 'z':
        return ord(c) - ord('a')
    elif 'A' <= c <= 'Z':
        return ord(c) - ord('A')
    elif c == ' ':
        return 26
    else:
        return 27

BIN_LABELS = list("abcdefghijklmnopqrstuvwxyz") + ["_", "*"]

def text_to_bins(text: str) -> List[int]:
    """Convert text to sequence of bin indices."""
    return [char_to_bin(c) for c in text]

# =============================================================================
# §3: Bigram Frequency Matrix
# =============================================================================

def compute_bigram_matrix(bins: List[int], d: int = 28) -> np.ndarray:
    """Count bigram transitions: F[i,j] = count of i→j transitions."""
    F = np.zeros((d, d), dtype=np.float64)
    for i in range(len(bins) - 1):
        src, dst = bins[i], bins[i + 1]
        F[src, dst] += 1.0
    return F

# =============================================================================
# §4: Gram Operator and Density Matrix
# =============================================================================

def compute_density_matrix(F: np.ndarray, epsilon: float = 1e-8) -> np.ndarray:
    """Compute ρ = F^T·F / Tr(F^T·F) + regularization."""
    d = F.shape[0]

    # Gram operator: G = F^T · F
    G = F.T @ F

    # Add regularization to diagonal
    G_reg = G + epsilon * np.eye(d)

    # Normalize to trace 1
    trace = np.trace(G_reg)
    rho = G_reg / trace

    return rho

# =============================================================================
# §5: Complex Phase Extension
# =============================================================================

def compute_density_matrix_complex(F: np.ndarray, epsilon: float = 1e-8) -> np.ndarray:
    """Compute density matrix with directional asymmetry as complex phase."""
    d = F.shape[0]

    # Build complex Hermitian M from directional asymmetry
    # M[i,j] = (F[i,j] + F[j,i])/2 + i*(F[i,j] - F[j,i])/2
    M = np.zeros((d, d), dtype=np.complex128)
    for i in range(d):
        for j in range(d):
            sym = (F[i, j] + F[j, i]) / 2.0
            antisym = (F[i, j] - F[j, i]) / 2.0
            M[i, j] = complex(sym, antisym)

    # G = M^† · M (Hermitian, PSD)
    G = M.conj().T @ M

    # Add regularization
    G_reg = G + epsilon * np.eye(d)

    # Normalize
    trace = np.trace(G_reg).real
    rho = G_reg / trace

    return rho

# =============================================================================
# §6: Observables
# =============================================================================

def compute_observables(rho: np.ndarray) -> dict:
    """Compute quantum information observables from density matrix."""
    d = rho.shape[0]

    # Eigendecomposition
    eigenvalues = np.linalg.eigvalsh(rho)  # Hermitian → real eigenvalues
    eigenvalues = np.sort(eigenvalues)[::-1]  # Descending order
    eigenvalues = np.maximum(eigenvalues, 0)  # Clip negatives (numerical)

    # Purity: Tr(ρ²)
    purity = np.trace(rho @ rho).real

    # Von Neumann Entropy: -Tr(ρ log ρ) = -Σ λ_i ln(λ_i)
    # Use eigenvalues to avoid matrix log
    entropy = 0.0
    for lam in eigenvalues:
        if lam > 1e-15:
            entropy -= lam * np.log(lam)

    # L1 Coherence: Σ_{i≠j} |ρ_{ij}|
    coherence = 0.0
    for i in range(d):
        for j in range(d):
            if i != j:
                coherence += np.abs(rho[i, j])

    # Effective rank: exp(S)
    effective_rank = np.exp(entropy)

    return {
        "purity": purity,
        "entropy_nats": entropy,
        "entropy_bits": entropy / np.log(2),
        "l1_coherence": coherence,
        "effective_rank": effective_rank,
        "top_eigenvalues": eigenvalues[:10].tolist(),
        "trace": np.trace(rho).real,
    }

# =============================================================================
# Main: Worked Example
# =============================================================================

def main():
    text = "hello world"
    d = 28

    print("=" * 70)
    print("SBE DENSITY MATRIX: WORKED EXAMPLE")
    print("=" * 70)

    # Step 1: Character sequence
    print(f"\n§1. INPUT TEXT: \"{text}\"")
    print(f"    Length: {len(text)} characters")

    # Step 2: Map to bins
    bins = text_to_bins(text)
    print(f"\n§2. CHARACTER BINNING (d={d}):")
    print(f"    Bin sequence: {bins}")
    print(f"    Human-readable:")
    for i, (c, b) in enumerate(zip(text, bins)):
        label = BIN_LABELS[b]
        print(f"      [{i}] '{c}' → bin {b:2d} ('{label}')")

    # Step 3: Bigram matrix
    F = compute_bigram_matrix(bins, d)
    n_bigrams = len(bins) - 1
    print(f"\n§3. BIGRAM FREQUENCY MATRIX F ∈ ℝ^{{{d}×{d}}}:")
    print(f"    Total bigrams: {n_bigrams}")
    print(f"    Non-zero entries:")
    for i in range(d):
        for j in range(d):
            if F[i, j] > 0:
                src_label = BIN_LABELS[i]
                dst_label = BIN_LABELS[j]
                print(f"      F[{i:2d},{j:2d}] = {F[i,j]:.0f}  ({src_label}→{dst_label})")

    # Step 4: Gram operator and density matrix
    rho = compute_density_matrix(F)
    print(f"\n§4. GRAM OPERATOR G = Fᵀ·F:")
    print(f"    Diagonal entries (column norms squared):")
    for i in range(d):
        diag = (F.T @ F)[i, i]
        if diag > 0:
            print(f"      G[{i:2d},{i:2d}] = {diag:.2f}  (bin '{BIN_LABELS[i]}')")

    print(f"\n    DENSITY MATRIX ρ = G / Tr(G):")
    print(f"    Trace(ρ) = {np.trace(rho):.8f}  (should be 1.0)")

    # Step 5: Complex version
    rho_complex = compute_density_matrix_complex(F)
    print(f"\n§5. COMPLEX DENSITY MATRIX (with directional asymmetry):")
    print(f"    Has imaginary components: {np.any(np.abs(rho_complex.imag) > 1e-10)}")

    # Step 6: Observables
    obs = compute_observables(rho)
    print(f"\n§6. OBSERVABLES:")
    print(f"    Purity       Tr(ρ²)  = {obs['purity']:.6f}  [range: {1/d:.4f} to 1.0]")
    print(f"    Entropy      S(ρ)    = {obs['entropy_nats']:.4f} nats")
    print(f"                         = {obs['entropy_bits']:.4f} bits")
    print(f"    L1 Coherence         = {obs['l1_coherence']:.4f}")
    print(f"    Effective Rank       = {obs['effective_rank']:.2f}")
    print(f"\n    Top 10 eigenvalues:")
    for i, lam in enumerate(obs['top_eigenvalues']):
        bar = "█" * int(lam * 50)
        print(f"      λ_{i:2d} = {lam:.6f}  {bar}")

    # Compare with Rust implementation
    print("\n" + "=" * 70)
    print("COMPARISON WITH RUST IMPLEMENTATION")
    print("=" * 70)

    try:
        from anomalon_core import sbe_density_matrix, sbe_process
        import json

        result_json = sbe_density_matrix(text)
        result = json.loads(result_json)

        print(f"\n    Rust sbe_density_matrix(\"{text}\"):")
        print(f"      purity          = {result['purity']:.6f}")
        print(f"      entropy (nats)  = {result['von_neumann_entropy_nats']:.4f}")
        print(f"      entropy (bits)  = {result['entropy_bits']:.4f}")
        print(f"      l1_coherence    = {result['l1_coherence']:.4f}")

        print(f"\n    Difference from Python:")
        print(f"      Δpurity   = {abs(obs['purity'] - result['purity']):.2e}")
        print(f"      Δentropy  = {abs(obs['entropy_nats'] - result['von_neumann_entropy_nats']):.2e}")
        print(f"      Δcoherence= {abs(obs['l1_coherence'] - result['l1_coherence']):.2e}")

    except ImportError:
        print("\n    (anomalon_core not available - build with: maturin develop)")

    print("\n" + "=" * 70)
    print("END OF WORKED EXAMPLE")
    print("=" * 70)

if __name__ == "__main__":
    main()
