"""
--- yaml
title: qm_hydrogen_radial
file_name: qm_hydrogen_radial.py
file_location: ~/anomalon/anomalon_kernel/application/engines/hardened_lambdas/qm_hydrogen_radial.py
status: Goo
invariance_level: Tier 0
logic_system: Subobject Classifier (Omega)
substrate: Python
---
"""

import numpy as np
import matplotlib.pyplot as plt
from scipy.special import assoc_laguerre, factorial
from scipy.integrate import quad

# Define Constants (Atomic Units)
Z = 1  # For Hydrogen
a0 = 1 # Bohr radius

# --- Radial Wave Function R_nl(r) ---
def R_nl(n: int, l: int, r_val: float | np.ndarray, Z: int = Z, a0: float = a0) -> float | np.ndarray:
    """
    Calculates the radial wave function R_nl(r) for the hydrogen atom.

    Parameters:
    n (int): Principal quantum number (n >= 1).
    l (int): Azimuthal quantum number (0 <= l < n).
    r_val (float | np.ndarray): Radial distance(s).
    Z (int): Atomic number.
    a0 (float): Bohr radius.

    Returns:
    float | np.ndarray: R_nl(r) value(s).
    """
    if not (n >= 1 and 0 <= l < n):
        raise ValueError(f"Invalid quantum numbers: n={n}, l={l}. Must have n >= 1 and 0 <= l < n.")

    r_array = np.asarray(r_val, dtype=float)
    
    rho = 2 * Z * r_array / (n * a0)

    # Normalization constant
    normalization_factor = np.sqrt( (2 * Z / (n * a0))**3 * factorial(n - l - 1) / (2 * n * factorial(n + l)) )

    # Exponential term
    exp_term = np.exp(-rho / 2)

    # Power of rho term
    rho_power_term = rho**l

    # Associated Laguerre polynomial term: L_{n-l-1}^{2l+1}(rho)
    laguerre_degree = n - l - 1
    laguerre_order = 2 * l + 1
    
    laguerre_term = assoc_laguerre(rho, laguerre_degree, laguerre_order)

    return normalization_factor * exp_term * rho_power_term * laguerre_term

# --- Plotting Radial Probability Density |R_nl(r)|^2 * r^2 ---
print(f"--- Hydrogen Atom Radial Wave Functions (Z={Z}, a0={a0} in Atomic Units) ---")
print("\n--- Plotting Radial Probability Densities ---")

n_values_to_plot = [1, 2, 3]
num_r_points = 500
plot_extent_factor = 15 # Heuristic factor for plotting range (e.g., 15 * n^2 * a0 / Z)

plt.figure(figsize=(12, 8))
plt.title(f'Radial Probability Density for Hydrogen Atom ($Z={Z}$)')
plt.xlabel(r'Radial Distance $r/a_0$')
plt.ylabel(r'$|R_{nl}(r)|^2 r^2$ (Probability Density)')
plt.grid(True, linestyle='--', alpha=0.7)

for n in n_values_to_plot:
    for l in range(n): # l ranges from 0 to n-1
        # Scale max_r with n^2 for better visualization
        current_max_r = plot_extent_factor * n**2 * a0 / Z
        r_plot = np.linspace(0, current_max_r, num_r_points)

        radial_wave_func = R_nl(n, l, r_plot)
        
        # Radial Probability Density P_nl(r) = |R_nl(r)|^2 * r^2
        radial_probability_density = (radial_wave_func**2) * (r_plot**2)

        plt.plot(r_plot / a0, radial_probability_density, 
                 label=f'n={n}, l={l}', 
                 linewidth=1.5)

plt.legend(title='Quantum States', bbox_to_anchor=(1.05, 1), loc='upper left')
plt.tight_layout(rect=[0, 0, 0.88, 1]) # Adjust layout to prevent legend overlap
plt.show()

# --- Verifying Orthonormality: ∫ R_nl(r) R_n'l(r) r^2 dr = δ_{nn'} ---
print("\n--- Verifying Orthonormality ---")
print("∫₀^∞ R_nl(r) * R_n\'l(r) * r^2 dr = δ_{nn\'}")

# Integrand for scipy.integrate.quad
def integrand_ortho(r: float, n1: int, n2: int, l: int, Z: int, a0: float) -> float:
    # R_nl can handle scalar r directly
    return R_nl(n1, l, r, Z, a0) * R_nl(n2, l, r, Z, a0) * r**2

test_l_values = [0, 1] # Test s-orbitals and p-orbitals for orthonormality

for test_l in test_l_values:
    # Determine valid n values for the current l
    if test_l == 0:
        test_n_values = [1, 2, 3]
    elif test_l == 1:
        test_n_values = [2, 3] # For l=1, n must be >= 2
    else:
        continue # Skip if l is not tested

    print(f"\nFor fixed l = {test_l}:")
    for n1 in test_n_values:
        for n2 in test_n_values:
            if n1 < n2: # Only compute unique pairs and self-integrals
                continue
            
            # Integrate from 0 to infinity
            integral_val, abserr = quad(integrand_ortho, 0, np.inf, args=(n1, n2, test_l, Z, a0))
            
            # Orthonormality check
            expected = 1.0 if n1 == n2 else 0.0
            # Use a slightly larger tolerance for integrals involving different n, as they should be zero
            # and numerical integration can have trouble resolving very small numbers.
            tolerance = 1e-6 if n1 == n2 else 1e-5 
            is_close = np.isclose(integral_val, expected, atol=tolerance) 
            
            print(f"  ∫ R_{n1}{test_l}(r) * R_{n2}{test_l}(r) * r^2 dr = {integral_val:.6f} (Expected: {expected:.1f}) -> {'PASS' if is_close else 'FAIL'} (Error: {abserr:.2e})")

print("\n--- Verification Complete ---")