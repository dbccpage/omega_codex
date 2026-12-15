"""
--- yaml
title: qft_lattice_scalar
file_name: qft_lattice_scalar.py
file_location: ~/anomalon/anomalon_kernel/application/engines/hardened_lambdas/qft_lattice_scalar.py
status: Goo
invariance_level: Tier 0
logic_system: Subobject Classifier (Omega)
substrate: Python
---
"""

import numpy as np
import matplotlib.pyplot as plt
import random

def calculate_action(phi, m_squared, lattice_size):
    action = 0
    for i in range(lattice_size):
        for j in range(lattice_size):
            x = (i + 1) % lattice_size
            y = j
            action += (phi[i, j] - phi[x, y])**2

            x = i
            y = (j + 1) % lattice_size
            action += (phi[i, j] - phi[x, y])**2

            action += m_squared * phi[i, j]**2
    return action

def metropolis_step(phi, m_squared, lattice_size, beta):
    i = random.randint(0, lattice_size - 1)
    j = random.randint(0, lattice_size - 1)

    old_phi_ij = phi[i, j]
    delta_phi = (random.random() - 0.5) * 2 * 0.5
    new_phi_ij = old_phi_ij + delta_phi

    old_action = calculate_action(phi, m_squared, lattice_size)
    phi[i, j] = new_phi_ij
    new_action = calculate_action(phi, m_squared, lattice_size)
    phi[i, j] = old_phi_ij

    delta_S = new_action - old_action
    if delta_S < 0 or random.random() < np.exp(-beta * delta_S):
        phi[i, j] = new_phi_ij
        return 1, 0
    else:
        return 0, 1

def calculate_correlation_function(phi_samples, lattice_size):
    num_samples = len(phi_samples)
    correlation_sum = np.zeros(lattice_size)
    count = np.zeros(lattice_size)

    for sample in phi_samples:
        center_i, center_j = lattice_size // 2, lattice_size // 2
        phi_center = sample[center_i, center_j]

        for r in range(lattice_size):
            r_i = (center_i + r) % lattice_size
            correlation_sum[r] += phi_center * sample[r_i, center_j]
            count[r] += 1

    correlation_function = np.zeros(lattice_size)
    for r in range(lattice_size):
        if count[r] > 0:
            correlation_function[r] = correlation_sum[r] / count[r]

    return correlation_function

def plot_correlation_function(correlation_function, m):
    r_values = np.arange(len(correlation_function))
    plt.figure(figsize=(10, 6))
    plt.errorbar(r_values, correlation_function, yerr=np.sqrt(correlation_function / len(phi_samples)), fmt='o-', label=f'Simulated G(r) (m={m:.2f})')

    from scipy.optimize import curve_fit
    def exponential_decay(r, A, decay_const):
        return A * np.exp(-decay_const * r)

    try:
        popt, _ = curve_fit(exponential_decay, r_values[1:], correlation_function[1:], p0=[1.0, m])
        A_fit, decay_const_fit = popt
        plt.plot(r_values, exponential_decay(r_values, A_fit, decay_const_fit), 'r--', label=f'Fit: {A_fit:.2f}*exp(-{decay_const_fit:.2f}*r)')
        print(f"Fitted decay constant: {decay_const_fit:.4f}")
        print(f"Theoretical m (expected decay): {m:.4f}")
    except RuntimeError:
        print("Could not fit exponential decay to correlation function.")

    plt.xlabel("Lattice Distance 'r'")
    plt.ylabel("Correlation G(r)")
    plt.title("Two-Point Correlation Function of a Free Scalar Field")
    plt.legend()
    plt.grid(True)
    plt.show()

lattice_size = 20
m_squared = 0.1
m = np.sqrt(m_squared)
beta = 1.0
num_sweeps = 5000
num_measurements = 100

phi = np.random.randn(lattice_size, lattice_size) * 0.1

print("Starting Metropolis-Hastings simulation...")
accepted_total = 0
rejected_total = 0
phi_samples = []

thermalization_sweeps = num_sweeps // 4
print(f"Thermalizing for {thermalization_sweeps} sweeps...")
for _ in range(thermalization_sweeps):
    for __ in range(lattice_size**2):
        accepted, rejected = metropolis_step(phi, m_squared, lattice_size, beta)
        accepted_total += accepted
        rejected_total += rejected

print("Thermalization complete. Starting measurements...")

for _ in range(num_sweeps):
    for __ in range(lattice_size**2):
        accepted, rejected = metropolis_step(phi, m_squared, lattice_size, beta)
        accepted_total += accepted
        rejected_total += rejected

    if (_ + 1) % (num_sweeps // num_measurements) == 0:
        phi_samples.append(phi.copy())
        print(f"Measurement {_ + 1}/{num_sweeps} taken.")

print("Simulation finished.")
print(f"Acceptance rate: {accepted_total / (accepted_total + rejected_total):.4f}")

if phi_samples:
    print("Calculating correlation function...")
    correlation_function = calculate_correlation_function(phi_samples, lattice_size)
    plot_correlation_function(correlation_function, m)
else:
    print("No samples collected. Correlation function cannot be calculated.")