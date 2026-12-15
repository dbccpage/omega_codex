"""
--- yaml
title: omega_impulse
file_name: omega_impulse.py
file_location: ~/anomalon/anomalon_kernel/application/services/omega_impulse.py
status: Goo
invariance_level: Tier 0
logic_system: Subobject Classifier (Omega)
substrate: Python
---

Omega Impulse: the curiosity drive at the apex of the self-modification ladder.

Sits above Rust, above Python. Looks at the Lambda Registry's gaps,
searches the world for novel problems in those domains, and synthesizes
prompts for the Diamond Press to generate new morphisms.

The loop:
  Registry gaps → World search → Prompt synthesis → Diamond Press →
  Curator → Registry → (detect new gaps) → ...

This is the structural coupling between the system and its environment.
The system doesn't "want" to learn — it simply IS the process that
fills gaps when they exist. The impulse is the gap.

Usage:
  python -m anomalon_kernel.application.services.omega_impulse
  python -m anomalon_kernel.application.services.omega_impulse --max-prompts 5
  python -m anomalon_kernel.application.services.omega_impulse --dry-run
"""

from __future__ import annotations

import json
import hashlib
from dataclasses import dataclass, field
from datetime import datetime, timezone
from pathlib import Path
from typing import Any


# ── Paths ────────────────────────────────────────────────────────

def _kernel_root() -> Path:
    p = Path(__file__).resolve()
    for _ in range(3):
        p = p.parent
    return p


KERNEL_ROOT = _kernel_root()
KNOWLEDGE_DIR = KERNEL_ROOT / ".intelligence" / ".knowledge"
# design_rules_document_v000 §§9,11: lambda_registry → .hardened_lambdas/
REGISTRY_FILE = KNOWLEDGE_DIR / ".hardened_lambdas" / "lambda_registry.jsonl"
IMPULSE_QUEUE = KNOWLEDGE_DIR / "impulse_queue.jsonl"
IMPULSE_JOURNAL = KNOWLEDGE_DIR / "impulse_journal.jsonl"


# ── Domain Taxonomy ──────────────────────────────────────────────

# The full domain space the system should eventually cover.
# Each domain has sub-domains with example problems that yield
# computable morphisms (not just text — actual code with output).

DOMAIN_TAXONOMY: dict[str, dict[str, list[str]]] = {
    "quantum_mechanics": {
        "foundations": [
            "Solve the time-independent Schrodinger equation for a double-well potential using finite differences. Plot energy eigenstates and tunneling probability.",
            "Implement quantum state tomography: reconstruct a density matrix from simulated Pauli measurements with maximum likelihood estimation.",
        ],
        "entanglement": [
            "Simulate Bell inequality violation (CHSH) for entangled qubits. Generate measurement statistics and compute S parameter.",
            "Model entanglement entropy growth in a 1D spin chain after a quantum quench using exact diagonalization.",
        ],
        "open_systems": [
            "Solve the Lindblad master equation for a driven two-level system coupled to a thermal bath. Plot Bloch sphere trajectory.",
            "Implement quantum error correction: 3-qubit bit-flip code with noise channel simulation and syndrome measurement.",
        ],
        "many_body": [
            "Implement DMRG (Density Matrix Renormalization Group) for a 1D Heisenberg chain. Compute ground state energy and entanglement entropy vs system size. Compare to Bethe ansatz exact result.",
            "Simulate many-body localization (MBL) transition: disordered 1D spin chain with interactions. Compute level statistics (Poisson vs GOE), imbalance decay, and entanglement growth to identify the MBL phase boundary.",
            "Implement exact diagonalization for the Sachdev-Ye-Kitaev (SYK) model with N=16 Majorana fermions. Compute spectral form factor, verify random-matrix universality, and extract the Lyapunov exponent from OTOC (out-of-time-order correlator).",
        ],
    },
    "electrodynamics": {
        "waves": [
            "Simulate electromagnetic wave propagation through a metamaterial slab with negative refractive index using FDTD method.",
            "Compute antenna radiation patterns for a dipole array. Vary element spacing and plot far-field intensity.",
        ],
        "optics": [
            "Simulate Gaussian beam propagation through a series of thin lenses using ABCD matrix method. Plot beam waist evolution.",
            "Model diffraction patterns from single and double slits. Compare Fraunhofer and Fresnel regimes numerically.",
        ],
        "nonlinear": [
            "Simulate optical soliton propagation in a Kerr medium by solving the nonlinear Schrodinger equation with split-step Fourier method. Demonstrate soliton collision stability.",
            "Model second harmonic generation in a nonlinear crystal: solve coupled wave equations with phase matching. Plot conversion efficiency vs crystal length and phase mismatch.",
        ],
    },
    "general_relativity": {
        "geodesics": [
            "Compute null geodesics around a Schwarzschild black hole. Plot photon orbits including the photon sphere at r=3M.",
            "Simulate gravitational lensing: trace light rays past a point mass and generate the Einstein ring pattern.",
        ],
        "cosmology": [
            "Integrate the Friedmann equations for a Lambda-CDM universe. Plot scale factor a(t), Hubble parameter H(z), and luminosity distance.",
            "Compute the CMB angular power spectrum from primordial perturbations using the Boltzmann equation in the tight-coupling limit.",
        ],
        "numerical_relativity": [
            "Implement the ADM formalism for 1+1D numerical relativity. Evolve a scalar field on a curved background and detect apparent horizon formation.",
            "Simulate binary black hole inspiral using post-Newtonian approximation to 3.5PN order. Compute gravitational waveform h(t), frequency chirp, and energy radiated. Compare to LIGO template bank.",
        ],
        "quantum_gravity": [
            "Implement Causal Dynamical Triangulations (CDT) in 2D: sample random triangulations with Lorentzian signature, measure spectral dimension as function of diffusion time. Verify the dimensional reduction from 2 to ~1.5 at Planck scale.",
            "Simulate a spin foam model (Ponzano-Regge) on a small triangulation: compute partition function, vertex amplitudes, and check Regge calculus limit. This probes the sum-over-geometries approach to quantum gravity.",
        ],
    },
    "condensed_matter": {
        "band_theory": [
            "Compute electronic band structure of graphene using tight-binding model. Plot bands along high-symmetry path Gamma-K-M-Gamma.",
            "Simulate the quantum Hall effect: compute Chern number of a 2D lattice Hamiltonian with magnetic flux.",
        ],
        "superconductivity": [
            "Solve the BCS gap equation self-consistently at finite temperature. Plot gap Delta(T) and heat capacity.",
            "Simulate Josephson junction dynamics: plot I-V curves and Shapiro steps under microwave irradiation.",
        ],
        "topological": [
            "Implement the Kitaev chain model for topological superconductivity. Compute Majorana zero modes, plot the topological phase diagram, and verify the bulk-boundary correspondence by computing winding number.",
            "Simulate the fractional quantum Hall effect at filling nu=1/3 using Laughlin wavefunction Monte Carlo. Compute pair correlation function g(r) and verify the fractional charge of quasiparticle excitations.",
        ],
        "strongly_correlated": [
            "Implement the Hubbard model on a 4x4 lattice using exact diagonalization. Compute the Mott gap as function of U/t, single-particle spectral function A(k,w), and detect antiferromagnetic ordering via spin structure factor.",
            "Simulate the Kondo effect: compute the impurity spectral function for the single-impurity Anderson model using numerical renormalization group (NRG). Verify the Kondo resonance at the Fermi level and extract the Kondo temperature.",
        ],
    },
    "fluid_dynamics": {
        "navier_stokes": [
            "Implement 2D lid-driven cavity flow using finite differences. Solve Navier-Stokes with stream function-vorticity formulation at Re=100,400,1000.",
            "Simulate von Karman vortex street behind a cylinder using lattice Boltzmann method. Compute Strouhal number.",
        ],
        "aerodynamics": [
            "Compute lift and drag coefficients for a NACA 4-digit airfoil using panel method. Plot pressure coefficient distribution.",
            "Simulate supersonic flow past a wedge: compute oblique shock angle and downstream conditions.",
        ],
        "turbulence": [
            "Implement direct numerical simulation (DNS) of 2D Navier-Stokes turbulence in a periodic box using pseudospectral method. Compute energy spectrum E(k), verify the k^(-5/3) Kolmogorov cascade in the inertial range, and measure the enstrophy cascade.",
            "Simulate Rayleigh-Benard convection: solve coupled Navier-Stokes + heat equation. Compute Nusselt number vs Rayleigh number, identify convection roll patterns, and compare to known scaling laws Nu ~ Ra^(0.3).",
        ],
    },
    "biology": {
        "molecular": [
            "Simulate protein folding energy landscape using a simplified HP lattice model with Monte Carlo sampling. Plot energy histogram.",
            "Model enzyme kinetics: implement full Michaelis-Menten with competitive and uncompetitive inhibition. Fit to synthetic data.",
        ],
        "cancer": [
            "Implement a tumor growth model using reaction-diffusion equations (Fisher-KPP). Simulate invasion front velocity.",
            "Model cancer cell population dynamics with mutation: multi-type branching process with fitness landscape.",
        ],
        "epidemiology": [
            "Implement a stochastic SEIR model with spatial structure (metapopulation). Simulate outbreak dynamics and compute R0.",
            "Model vaccine distribution optimization using network epidemiology on a scale-free graph.",
        ],
        "neuroscience": [
            "Implement a Hodgkin-Huxley neuron model with sodium, potassium, and leak channels. Simulate action potential generation, compute firing rate vs injected current (f-I curve), and demonstrate refractory period.",
            "Model a small neural network (100 neurons) with excitatory/inhibitory balance using leaky integrate-and-fire model. Detect emergent oscillations, compute power spectrum, and vary E/I ratio to find critical transition to synchrony.",
        ],
    },
    "information_theory": {
        "coding": [
            "Implement Reed-Solomon error correction: encode, inject burst errors, decode. Measure performance vs error rate.",
            "Build a Huffman coder and measure compression ratio against Shannon entropy for natural language text.",
        ],
        "quantum_info": [
            "Implement quantum key distribution (BB84 protocol) with eavesdropper simulation. Compute QBER and secure key rate.",
            "Simulate a variational quantum eigensolver (VQE) for H2 molecule using parameter-shift gradient rule.",
        ],
        "quantum_computing": [
            "Implement Shor's algorithm for factoring N=15 using quantum circuit simulation. Build modular exponentiation circuit, apply QFT, and extract period. Verify factorization.",
            "Simulate a surface code for quantum error correction: implement stabilizer measurements, inject X/Z errors at various rates, and compute the logical error rate as function of code distance d=3,5,7. Identify the error threshold.",
        ],
    },
    "mathematics": {
        "algebra": [
            "Implement Groebner basis computation for polynomial ideals. Solve a system of polynomial equations over a finite field.",
            "Compute the character table of a symmetric group S_n using Young tableaux and representation theory.",
        ],
        "topology": [
            "Compute persistent homology of a point cloud using Vietoris-Rips complex. Plot persistence diagram and barcode.",
            "Implement simplicial homology: compute Betti numbers of triangulated surfaces (torus, Klein bottle, RP2).",
        ],
        "number_theory": [
            "Implement the Sieve of Atkin for prime generation. Compute prime counting function pi(x) and compare to x/ln(x).",
            "Explore the Collatz conjecture computationally: map stopping times for large ranges and detect statistical patterns.",
        ],
        "category_theory": [
            "Implement a computational category: objects as types, morphisms as functions, with verified associativity and identity laws. Build the categories Set, Grp, and Top with concrete morphism composition. Construct a functor between them and verify functoriality.",
            "Implement the Yoneda lemma computationally: for a small category C, construct Hom(-, c) presheaves, verify the natural bijection Nat(Hom(-,c), F) ~ F(c), and use it to prove that two objects with isomorphic representable presheaves are isomorphic.",
        ],
    },
    # ── FRONTIER: The Hardest Problems in Physics ────────────────
    "frontier_physics": {
        "yang_mills": [
            "Implement SU(2) lattice gauge theory in 2+1 dimensions using Wilson's formulation. Generate gauge configurations with Metropolis algorithm, compute Wilson loops W(R,T) for various sizes, and extract the static quark potential V(R). Verify area law (confinement) vs perimeter law (deconfinement). Compute the string tension and compare to known results.",
            "Implement the lattice QCD fermion determinant for SU(3) with Wilson fermions on a 4^4 lattice. Compute the chiral condensate <psi_bar psi> as function of bare quark mass. This is the computational backbone of proving the Yang-Mills mass gap.",
        ],
        "holography": [
            "Implement the Ryu-Takayanagi formula for holographic entanglement entropy: for AdS3/CFT2, compute minimal geodesic lengths in the AdS bulk for boundary intervals of various sizes. Verify the CFT entanglement entropy formula S = (c/3) * log(L/epsilon) and extract the central charge.",
            "Simulate the AdS/CFT thermofield double state: construct the eternal black hole geometry in AdS, compute two-point correlators across the horizon, and verify the thermal nature of the boundary state. This probes ER=EPR and the information paradox.",
        ],
        "quantum_chaos": [
            "Implement the Sachdev-Ye-Kitaev (SYK) model for N=20 Majorana fermions with q=4 random couplings. Compute: (1) the spectral density and verify Schwarzian mode, (2) the OTOC C(t) = <[V(t),W(0)]^2> and extract the Lyapunov exponent lambda_L, (3) verify the chaos bound lambda_L <= 2*pi*T/hbar. This is the simplest model of quantum gravity with maximal chaos.",
            "Implement the kicked-top model for quantum chaos: compare quantum dynamics (Husimi function evolution) with classical phase space (Poincare section). Compute eigenphase statistics and verify the BGS conjecture (chaotic -> GUE, integrable -> Poisson).",
        ],
        "dark_energy": [
            "Implement a quintessence dark energy model: solve coupled Friedmann + scalar field equations for a rolling quintessence potential V(phi) = M^4 * exp(-lambda*phi/M_pl). Compute equation of state w(z), compare to Lambda-CDM, and fit to Type Ia supernova distance moduli data (Pantheon+ dataset format). Compute the Bayesian evidence ratio.",
        ],
        "unification": [
            "Implement renormalization group running of the three Standard Model gauge couplings (U(1), SU(2), SU(3)) from the electroweak scale to the Planck scale. Compute at 1-loop and 2-loop. Show that they do NOT meet in the SM but DO meet with MSSM (minimal supersymmetric) particle content. Plot the coupling unification and compute the GUT scale.",
            "Simulate a Kaluza-Klein tower: for a 5D scalar field on M4 x S1, compute the effective 4D mass spectrum as function of compactification radius. Compute the gravitational correction to the Coulomb potential from KK modes and compare to tabletop gravity experiments at sub-millimeter scales.",
        ],
    },
}


# ── Gap Detection ────────────────────────────────────────────────

@dataclass
class DomainGap:
    """A detected gap in the registry's domain coverage."""
    domain: str
    subdomain: str
    severity: str  # "missing" = no morphisms at all, "thin" = few morphisms
    existing_count: int
    available_prompts: list[str] = field(default_factory=list)


def load_registry() -> list[dict]:
    """Load the current Lambda Registry."""
    entries = []
    if REGISTRY_FILE.is_file():
        for line in REGISTRY_FILE.read_text(encoding="utf-8").splitlines():
            line = line.strip()
            if line:
                try:
                    entries.append(json.loads(line))
                except json.JSONDecodeError:
                    continue
    return entries


def detect_gaps(registry: list[dict]) -> list[DomainGap]:
    """Detect gaps in domain coverage by comparing registry to taxonomy."""
    # Count morphisms per domain
    domain_counts: dict[str, int] = {}
    for entry in registry:
        domain = entry.get("domain", "unknown")
        domain_counts[domain] = domain_counts.get(domain, 0) + entry.get("morphism_count", 1)

    gaps = []
    for domain, subdomains in DOMAIN_TAXONOMY.items():
        count = domain_counts.get(domain, 0)
        for subdomain, prompts in subdomains.items():
            if count == 0:
                gaps.append(DomainGap(
                    domain=domain,
                    subdomain=subdomain,
                    severity="missing",
                    existing_count=0,
                    available_prompts=prompts,
                ))
            elif count < 10:
                gaps.append(DomainGap(
                    domain=domain,
                    subdomain=subdomain,
                    severity="thin",
                    existing_count=count,
                    available_prompts=prompts,
                ))

    # Sort: missing first, then thin, then by domain
    gaps.sort(key=lambda g: (0 if g.severity == "missing" else 1, g.domain))
    return gaps


# ── Prompt Synthesis ─────────────────────────────────────────────

@dataclass
class SynthesizedPrompt:
    """A prompt synthesized from a gap, ready for Diamond Press."""
    prompt: str
    domain: str
    subdomain: str
    gap_severity: str
    source: str  # "taxonomy" or "world_search"
    fingerprint: str = ""

    def __post_init__(self):
        if not self.fingerprint:
            self.fingerprint = hashlib.sha256(self.prompt.encode()).hexdigest()[:16]


def synthesize_from_gaps(
    gaps: list[DomainGap],
    max_prompts: int = 10,
) -> list[SynthesizedPrompt]:
    """Select prompts from gap analysis — prioritize missing domains."""
    prompts = []
    seen_domains = set()

    for gap in gaps:
        if len(prompts) >= max_prompts:
            break

        # Prioritize one prompt per missing domain first
        domain_key = f"{gap.domain}/{gap.subdomain}"
        if domain_key in seen_domains:
            continue
        seen_domains.add(domain_key)

        if gap.available_prompts:
            # Take the first available prompt for this gap
            prompt_text = gap.available_prompts[0]
            prompts.append(SynthesizedPrompt(
                prompt=prompt_text,
                domain=gap.domain,
                subdomain=gap.subdomain,
                gap_severity=gap.severity,
                source="taxonomy",
            ))

    return prompts


# ── Queue Management ─────────────────────────────────────────────

def write_queue(prompts: list[SynthesizedPrompt]):
    """Write synthesized prompts to the impulse queue for Diamond Press."""
    IMPULSE_QUEUE.parent.mkdir(parents=True, exist_ok=True)

    # Load existing fingerprints to avoid duplicates
    existing_fps = set()
    if IMPULSE_QUEUE.is_file():
        for line in IMPULSE_QUEUE.read_text(encoding="utf-8").splitlines():
            line = line.strip()
            if line:
                try:
                    entry = json.loads(line)
                    existing_fps.add(entry.get("fingerprint", ""))
                except json.JSONDecodeError:
                    continue

    new_count = 0
    with open(IMPULSE_QUEUE, "a", encoding="utf-8") as f:
        for p in prompts:
            if p.fingerprint in existing_fps:
                continue
            entry = {
                "prompt": p.prompt,
                "domain": p.domain,
                "subdomain": p.subdomain,
                "gap_severity": p.gap_severity,
                "source": p.source,
                "fingerprint": p.fingerprint,
                "queued_at": datetime.now(timezone.utc).isoformat(),
                "status": "pending",
            }
            f.write(json.dumps(entry) + "\n")
            existing_fps.add(p.fingerprint)
            new_count += 1

    return new_count


def write_journal(gaps: list[DomainGap], prompts: list[SynthesizedPrompt], new_count: int):
    """Log this impulse cycle to the journal."""
    IMPULSE_JOURNAL.parent.mkdir(parents=True, exist_ok=True)
    entry = {
        "timestamp": datetime.now(timezone.utc).isoformat(),
        "gaps_detected": len(gaps),
        "missing_domains": [g.domain for g in gaps if g.severity == "missing"],
        "thin_domains": [g.domain for g in gaps if g.severity == "thin"],
        "prompts_synthesized": len(prompts),
        "new_queued": new_count,
        "domains_targeted": list(set(p.domain for p in prompts)),
    }
    with open(IMPULSE_JOURNAL, "a", encoding="utf-8") as f:
        f.write(json.dumps(entry) + "\n")


# ── CLI ──────────────────────────────────────────────────────────

def main():
    import argparse
    parser = argparse.ArgumentParser(
        description="Omega Impulse: curiosity-driven prompt synthesis from registry gaps"
    )
    parser.add_argument("--max-prompts", type=int, default=10, help="Max prompts to synthesize")
    parser.add_argument("--dry-run", action="store_true", help="Detect gaps but don't queue prompts")
    args = parser.parse_args()

    print("=== Omega Impulse ===")
    print(f"Timestamp: {datetime.now().isoformat()}")
    print()

    # 1. Load registry
    registry = load_registry()
    print(f"Registry: {len(registry)} entries")

    # Domain summary
    domain_counts: dict[str, int] = {}
    for entry in registry:
        d = entry.get("domain", "unknown")
        domain_counts[d] = domain_counts.get(d, 0) + 1
    print(f"Domains covered: {dict(domain_counts)}")
    print()

    # 2. Detect gaps
    gaps = detect_gaps(registry)
    missing = [g for g in gaps if g.severity == "missing"]
    thin = [g for g in gaps if g.severity == "thin"]
    print(f"Gaps detected: {len(gaps)}")
    print(f"  Missing domains: {len(missing)}")
    for g in missing:
        print(f"    [{g.domain}/{g.subdomain}]")
    print(f"  Thin domains:    {len(thin)}")
    for g in thin:
        print(f"    [{g.domain}/{g.subdomain}] ({g.existing_count} morphisms)")
    print()

    # 3. Synthesize prompts
    prompts = synthesize_from_gaps(gaps, max_prompts=args.max_prompts)
    print(f"Synthesized {len(prompts)} prompts:")
    for p in prompts:
        print(f"  [{p.gap_severity}] {p.domain}/{p.subdomain}")
        print(f"    {p.prompt[:100]}...")
    print()

    # 4. Queue (or dry run)
    if args.dry_run:
        print("(DRY RUN — no prompts queued)")
    else:
        new_count = write_queue(prompts)
        write_journal(gaps, prompts, new_count)
        print(f"Queued: {new_count} new prompts → {IMPULSE_QUEUE}")
        print(f"Journal: {IMPULSE_JOURNAL}")

    # 5. Coverage report
    all_domains = set(DOMAIN_TAXONOMY.keys())
    covered = set(domain_counts.keys()) & all_domains
    uncovered = all_domains - covered
    coverage_pct = len(covered) / len(all_domains) * 100 if all_domains else 0
    print(f"\n=== Coverage: {coverage_pct:.0f}% ({len(covered)}/{len(all_domains)}) ===")
    if uncovered:
        print(f"Uncovered: {', '.join(sorted(uncovered))}")


if __name__ == "__main__":
    main()
