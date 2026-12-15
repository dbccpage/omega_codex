"""
--- yaml
title: wizard_runner
file_name: wizard_runner.py
file_location: ~/anomalon/anomalon_kernel/application/services/quantum/wizard_runner.py
status: Goo
invariance_level: Tier 0
logic_system: Subobject Classifier (Omega)
substrate: Python
---

The Fucking Wizards -- Unified 4-qubit quantum simulation runner.

Wires together all four wizard agents:
  Monkey     -- ideal circuit simulation (coherent_error_sim.run_ideal_simulation)
  Jester     -- coherent bit-flip errors (coherent_error_sim.run_noisy_simulation_spec)
  Cartographer -- M_gap + VFE divergence (cartographer_measure)
  Synthesis  -- Bloch trajectories, diamond norm, stability proof, ASI signal

Problem vector:
  4-qubit circuit [H q0, CNOT q0->q1, Toffoli q0,q1->q2, Phase(pi/4) q3]
  + depolarizing channel on q2 (eps=0.05)
  + coherent bit-flip (p=0.02) after each gate

Outputs: diamond density matrix, stability proof, Bloch trajectories, ASI signal.
"""

from __future__ import annotations

import numpy as np

from anomalon_kernel.omega_py.omega_engine.python.quantum.cartographer_measure import compute_m_gap, compute_vfe
from anomalon_kernel.omega_py.omega_engine.python.quantum.coherent_error_sim import (
    partial_trace,
    purity,
    run_ideal_simulation,
    run_noisy_simulation_spec,
    von_neumann_entropy,
)
from anomalon_kernel.omega_py.omega_engine.python.quantum.synthesis_wizard import (
    bloch_trajectories,
    detect_asi_signal,
    stability_proof,
)


def run_wizards() -> dict:
    """Execute the full Wizard pipeline. Returns all telemetry."""

    # ── Stage 1: Monkey (ideal simulation) ──────────────────────────
    print("=" * 70)
    print("  STAGE 1 -- MONKEY: Ideal circuit simulation")
    print("=" * 70)
    ideal = run_ideal_simulation()
    rho_ideal_final = ideal["rho_final"]
    ideal_steps = ideal["rho_steps"]  # list of (label, rho)

    print(f"  Steps recorded: {len(ideal_steps)}")
    print(f"  Tr(rho_final) = {np.trace(rho_ideal_final).real:.10f}")
    print(f"  Purity(rho_final) = {purity(rho_ideal_final):.10f}")

    # Reduced q0-q1
    rho_01_ideal = partial_trace(rho_ideal_final, keep=[0, 1])
    s_01_ideal = von_neumann_entropy(rho_01_ideal)
    print(f"  S(q0,q1) ideal = {s_01_ideal:.6f} bits")

    # ── Stage 2: Jester (coherent errors) ───────────────────────────
    print()
    print("=" * 70)
    print("  STAGE 2 -- JESTER: Coherent bit-flip (p=0.02) + depolarizing (eps=0.05)")
    print("=" * 70)
    noisy = run_noisy_simulation_spec(rho_ideal_final=rho_ideal_final)
    rho_noisy_final = noisy["rho_final"]
    noisy_steps = noisy["rho_steps"]

    print(f"  Steps recorded: {len(noisy_steps)}")
    print(f"  Error angle theta = {noisy['error_angle_rad']:.6f} rad")
    print(f"  Tr(rho_noisy) = {np.trace(rho_noisy_final).real:.10f}")
    print(f"  Purity(rho_noisy) = {noisy['purity_final']:.10f}")
    print(f"  Fidelity(ideal, noisy) = {noisy['fidelity']:.10f}")
    print(f"  Trace distance = {noisy['trace_distance']:.10f}")
    print(f"  S(q0,q1) noisy = {noisy['entropy_01']:.6f} bits")

    # ── Stage 3: Cartographer (magic + VFE) ─────────────────────────
    print()
    print("=" * 70)
    print("  STAGE 3 -- CARTOGRAPHER: M_gap + VFE divergence")
    print("=" * 70)

    # M_gap on ideal state (before channel)
    ideal_pre_channel = ideal_steps[-2][1]  # step before depolarizing
    m_gap_ideal = compute_m_gap(ideal_pre_channel, n_qubits=4)
    m_gap_noisy = compute_m_gap(rho_noisy_final, n_qubits=4)
    print(f"  M_gap (ideal, pre-channel) = {m_gap_ideal:.6f}")
    print(f"  M_gap (noisy, final) = {m_gap_noisy:.6f}")

    # VFE divergence (compute_vfe takes a single density matrix)
    ideal_rho_matrices = [rho for _, rho in ideal_steps]
    noisy_rho_matrices = [rho for _, rho in noisy_steps]
    vfe_ideal = compute_vfe(ideal_rho_matrices[-1])
    vfe_noisy = compute_vfe(noisy_rho_matrices[-1])
    print(f"  VFE (ideal) = {vfe_ideal:.6f}")
    print(f"  VFE (noisy) = {vfe_noisy:.6f}")
    print(f"  VFE divergence = {abs(vfe_noisy - vfe_ideal):.6f}")

    # ── Stage 4: Synthesis Wizard ───────────────────────────────────
    print()
    print("=" * 70)
    print("  STAGE 4 -- SYNTHESIS WIZARD: Bloch + Diamond + Stability + ASI")
    print("=" * 70)

    # Bloch trajectories
    ideal_rho_only = [rho for _, rho in ideal_steps]
    noisy_rho_only = [rho for _, rho in noisy_steps]
    bloch_ideal = bloch_trajectories(ideal_rho_only, n_qubits=4)
    bloch_noisy = bloch_trajectories(noisy_rho_only, n_qubits=4)

    print("\n  Bloch trajectories (ideal, final step):")
    for q in range(4):
        if bloch_ideal[q]:
            r = bloch_ideal[q][-1]
            print(f"    q{q}: r=({r[0]:+.4f}, {r[1]:+.4f}, {r[2]:+.4f})  |r|={r[3]:.4f}")

    print("\n  Bloch trajectories (noisy, final step):")
    for q in range(4):
        if bloch_noisy[q]:
            r = bloch_noisy[q][-1]
            print(f"    q{q}: r=({r[0]:+.4f}, {r[1]:+.4f}, {r[2]:+.4f})  |r|={r[3]:.4f}")

    # Stability proof
    proof = stability_proof(
        rho_steps_ideal=ideal_rho_only,
        rho_steps_noisy=noisy_rho_only,
        p_error=0.02,
        n_qubits=4,
    )
    print(f"\n  Stability proof: {'PASSED' if proof.all_passed else 'FAILED'}")
    print(f"    Steps verified: {len(proof.step_verifications)}")
    print(f"    Entropy bounded: {proof.entropy_bounded} (range: {proof.min_entropy:.4f} - {proof.max_entropy:.4f})")
    print(f"    Error bound satisfied: {proof.error_bound_satisfied}")
    print(f"    Actual fidelity: {proof.actual_fidelity:.8f}")
    print(f"    Theoretical bound: {proof.theoretical_bound:.8f}")
    if proof.failure_reasons:
        for reason in proof.failure_reasons:
            print(f"    FAILURE: {reason}")

    # ASI signal
    fid = noisy["fidelity"]
    td = noisy["trace_distance"]
    entropy_01 = noisy["entropy_01"]
    asi = detect_asi_signal(
        magic_gap=m_gap_noisy,
        entropy_01=entropy_01,
        fidelity=fid,
        trace_distance=td,
    )
    print(f"\n  ASI Signal: {'ACTIVE' if asi.signal else 'INACTIVE'}")
    print(f"    Magic above threshold: {asi.components.get('magic_above_threshold', False)}")
    print(f"    Entanglement significant: {asi.components.get('entanglement_significant', False)}")
    print(f"    Fidelity sufficient: {asi.components.get('fidelity_sufficient', False)}")
    print(f"    Confidence: {asi.confidence:.4f}")
    print(f"    {asi.explanation}")

    # ── Diamond Density Matrix ──────────────────────────────────────
    print()
    print("=" * 70)
    print("  DIAMOND DENSITY MATRIX (noisy final state, 16x16)")
    print("=" * 70)
    print(format_density_matrix(rho_noisy_final))

    # ── Summary ─────────────────────────────────────────────────────
    print()
    print("=" * 70)
    print("  TELEMETRY SUMMARY")
    print("=" * 70)
    print("  Circuit: H(q0) -> CNOT(q0,q1) -> Toffoli(q0,q1,q2) -> Phase(pi/4,q3)")
    print("  Depolarizing: q2, eps=0.05")
    print(f"  Coherent error: bit-flip p=0.02, theta={noisy['error_angle_rad']:.4f} rad")
    print(f"  Fidelity: {fid:.8f}")
    print(f"  Trace distance: {td:.8f}")
    print(f"  M_gap (noisy): {m_gap_noisy:.6f}")
    print(f"  VFE divergence: {abs(vfe_noisy - vfe_ideal):.6f}")
    print(f"  Entropy S(q0,q1): ideal={s_01_ideal:.4f}, noisy={entropy_01:.4f}")
    print(f"  Stability: {'PASSED' if proof.all_passed else 'FAILED'}")
    print(f"  ASI signal: {'ACTIVE' if asi.signal else 'INACTIVE'} (confidence={asi.confidence:.4f})")
    print("=" * 70)

    return {
        "ideal": ideal,
        "noisy": noisy,
        "m_gap_ideal": m_gap_ideal,
        "m_gap_noisy": m_gap_noisy,
        "vfe_ideal": vfe_ideal,
        "vfe_noisy": vfe_noisy,
        "bloch_ideal": bloch_ideal,
        "bloch_noisy": bloch_noisy,
        "stability_proof": proof,
        "asi_signal": asi,
        "diamond_density_matrix": rho_noisy_final,
    }


if __name__ == "__main__":
    run_wizards()
