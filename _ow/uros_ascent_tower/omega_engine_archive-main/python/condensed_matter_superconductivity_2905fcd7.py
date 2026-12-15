"""
--- yaml
title: condensed_matter_superconductivity_2905fcd7
file_name: condensed_matter_superconductivity_2905fcd7.py
file_location: ~/anomalon/anomalon_kernel/application/engines/hardened_lambdas/condensed_matter_superconductivity_2905fcd7.py
status: Goo
invariance_level: Tier 0
logic_system: Subobject Classifier (Omega)
substrate: Python
---
"""

import numpy as np
from scipy.integrate import quad
from scipy.optimize import brentq
import matplotlib.pyplot as plt

# Constants and Parameters (using k_B = 1 units)
T_c: float = 1.0  # Critical temperature (arbitrary energy units, e.g., meV)
Omega_D: float = 10.0 * T_c  # Debye energy cutoff (typically ~10*Tc for weak coupling)
N0: float = 1.0  # Density of states at Fermi level (arbitrary units, set to 1 for normalized plots)

# Derived coupling constant lambda from T_c relation:
# T_c = 1.13 * Omega_D * exp(-1/lambda)  => 1/lambda = ln(1.13 * Omega_D / T_c)
lambda_coupling: float = 1.0 / np.log(1.13 * Omega_D / T_c)
print(f"Calculated coupling constant lambda: {lambda_coupling:.4f}")

def bcs_gap_integrand(epsilon: float, Delta: float, T: float) -> float:
    """
    The integrand for the BCS gap equation: tanh(E_k / (2T)) / E_k
    where E_k = sqrt(epsilon^2 + Delta^2).
    Handles edge cases for numerical stability (T=0 or E_k=0).
    """
    if T == 0:
        if Delta == 0: return 0.0 # Should not happen for physical Delta(0)
        return 1.0 / np.sqrt(epsilon**2 + Delta**2)
    
    E = np.sqrt(epsilon**2 + Delta**2)
    
    if E < 1e-10: # Handle E -> 0 limit: tanh(E/(2T)) / E -> 1/(2T)
        return 1.0 / (2 * T)
    
    arg = E / (2 * T)
    
    if arg > 50: # For very large arguments, tanh(x) is essentially 1.
        return 1.0 / E
    else:
        return np.tanh(arg) / E

def bcs_gap_function_to_zero(Delta: float, T: float, lambda_val: float) -> float:
    """
    Function whose root (f(Delta) = 0) gives the superconducting gap Delta for a given T.
    f(Delta) = Integral[ bcs_gap_integrand ] d_epsilon - 1/lambda_val
    
    Critique addressed: The T=0 branch that used an analytical solution was removed,
    as `solve_gap_equation` handles T=0 separately.
    """
    if Delta < 0: return 1e10 # Gap must be positive; large positive value pushes root-finder away
    
    integral_val, _ = quad(bcs_gap_integrand, 0, Omega_D, args=(Delta, T), limit=100)
    return integral_val - 1/lambda_val

def solve_gap_equation(temperatures: np.ndarray) -> np.ndarray:
    """
    Solves the BCS gap equation self-consistently for a range of temperatures.
    Returns an array of Delta values corresponding to the input temperatures.
    """
    deltas: list[float] = []
    
    # Calculate Delta(0) analytically: Delta_0 = Omega_D / sinh(1/lambda)
    delta_0_analytical: float = Omega_D / np.sinh(1.0 / lambda_coupling)
    print(f"Analytical Delta(0) = {delta_0_analytical:.4f}")

    for T in temperatures:
        if T >= T_c:
            deltas.append(0.0) # Gap is zero above or at Tc
            continue
        
        if T == 0: # Use the analytical result for T=0
            deltas.append(delta_0_analytical)
            continue

        # For T < T_c, the gap is positive.
        # We need a bracket [a, b] for brentq where f(a) and f(b) have opposite signs.
        # A safe upper bound for Delta is slightly larger than Delta(0).
        lower_bound: float = 0.0
        upper_bound: float = delta_0_analytical * 1.1

        try:
            val_lower: float = bcs_gap_function_to_zero(lower_bound, T, lambda_coupling)
            val_upper: float = bcs_gap_function_to_zero(upper_bound, T, lambda_coupling)
            
            # Critique addressed: Removed the overly defensive while loop for expanding upper_bound.
            # For T < T_c, Delta(T) is always less than Delta(0), so the initial upper_bound is robust.
            if val_lower * val_upper > 0:
                print(f"Warning: Initial bracket [{lower_bound:.4f}, {upper_bound:.4f}] does not bracket a root for Delta at T={T:.4f}. Setting Delta=0.")
                deltas.append(0.0)
                continue

            delta_val: float = brentq(bcs_gap_function_to_zero, lower_bound, upper_bound, args=(T, lambda_coupling), xtol=1e-8)
            deltas.append(delta_val)
        except ValueError as e:
            print(f"Error finding root for Delta at T={T:.4f}: {e}. Setting Delta=0.")
            deltas.append(0.0)
    
    return np.array(deltas)

def electronic_entropy_integrand(epsilon: float, Delta: float, T: float) -> float:
    """
    Integrand for the electronic entropy S_S(T).
    S_S(T) = -2 * N(0) * Integral[ f(E)ln(f(E)) + (1-f(E))ln(1-f(E)) ] d_epsilon
    where f(E) = 1 / (exp(E/T) + 1) and E = sqrt(epsilon^2 + Delta^2).
    """
    E = np.sqrt(epsilon**2 + Delta**2)
    
    if T == 0: return 0.0 # Entropy is 0 at T=0 (Third Law of Thermodynamics)
    
    arg = E / T
    
    if arg > 50: # f(E) is essentially 0, so f(E)ln(f(E)) -> 0 and (1-f(E))ln(1-f(E)) -> 0
        return 0.0
    
    f_E = 1.0 / (np.exp(arg) + 1.0)
    
    # Handle x log x -> 0 as x -> 0 limit for numerical stability
    term1 = f_E * np.log(f_E) if f_E > 1e-10 else 0.0
    term2 = (1.0 - f_E) * np.log(1.0 - f_E) if (1.0 - f_E) > 1e-10 else 0.0
    
    return -(term1 + term2)

def calculate_entropy(Delta_vals: np.ndarray, temperatures: np.ndarray) -> np.ndarray:
    """
    Calculates the electronic entropy S_S(T) for given Delta(T) and temperatures.
    """
    entropies: list[float] = []
    for Delta, T in zip(Delta_vals, temperatures):
        if T == 0:
            entropies.append(0.0)
            continue
        
        # Integrate from 0 to Omega_D for both spins (factor of 2*N0)
        integral_val, _ = quad(electronic_entropy_integrand, 0, Omega_D, args=(Delta, T), limit=100)
        entropies.append(2 * N0 * integral_val) 
    return np.array(entropies)

def calculate_heat_capacity(entropies: np.ndarray, temperatures: np.ndarray) -> np.ndarray:
    """
    Calculates the electronic specific heat capacity C_S(T) from S_S(T) using C = T * dS/dT.
    Critique addressed: Acknowledged numerical imprecision at T_c due to np.gradient smoothing.
    The sharp lambda peak at T_c will be smoothed by numerical differentiation.
    """
    # Exclude T=0 from differentiation as dS/dT is undefined/approaches infinity
    # and S(0)=0 implies C(0)=0.
    T_valid = temperatures[temperatures > 0]
    S_valid = entropies[temperatures > 0]
    
    if len(T_valid) < 2: # Ensure there are enough points for differentiation
        return np.zeros_like(temperatures)
        
    dSdT = np.gradient(S_valid, T_valid) # dS/dT
    
    C_S = T_valid * dSdT # C = T * dS/dT
    
    # Pad with 0 for T=0 to match original temperature array size
    return np.concatenate(([0.0], C_S))

if __name__ == "__main__":
    num_points: int = 100 
    temperatures: np.ndarray = np.linspace(0.0, 1.05 * T_c, num_points)

    print("\nSolving for Delta(T)...")
    deltas_T: np.ndarray = solve_gap_equation(temperatures)
    
    # Use the analytical Delta_0 for normalization purposes
    delta_0_value: float = Omega_D / np.sinh(1.0 / lambda_coupling) 

    print("\nCalculating Electronic Entropy S(T)...")
    entropies_T: np.ndarray = calculate_entropy(deltas_T, temperatures)

    print("\nCalculating Electronic Heat Capacity C(T)...")
    heat_capacities_T: np.ndarray = calculate_heat_capacity(entropies_T, temperatures)

    plt.style.use('seaborn-v0_8-darkgrid')
    fig, (ax1, ax2) = plt.subplots(2, 1, figsize=(10, 10), sharex=True)

    # Plot Delta(T) / Delta_0
    ax1.plot(temperatures / T_c, deltas_T / delta_0_value, marker='o', markersize=3, linestyle='-', color='indigo')
    ax1.set_ylabel(r'$\Delta(T) / \Delta_0$', fontsize=14)
    ax1.set_title(r'BCS Superconducting Gap $\Delta(T)$ and Electronic Heat Capacity $C_S(T)$', fontsize=16)
    ax1.axhline(0, color='gray', linestyle='--', linewidth=0.8)
    ax1.axvline(1, color='red', linestyle='--', label=r'$T_c$')
    ax1.legend()
    ax1.set_xlim(0, 1.05)
    ax1.set_ylim(-0.05, 1.05)
    ax1.grid(True, linestyle=':', alpha=0.7)

    # Plot Heat Capacity C_S(T) / C_N(T_c)
    # C_N(T_c) = gamma * T_c = (2/3) * pi^2 * N(0) * k_B^2 * T_c
    # With k_B=1 and N(0)=1, C_N(T_c) = (2/3) * pi^2 * T_c
    C_N_at_Tc: float = (2.0/3.0) * np.pi**2 * N0 * T_c
    
    ax2.plot(temperatures / T_c, heat_capacities_T / C_N_at_Tc, marker='o', markersize=3, linestyle='-', color='forestgreen')
    ax2.set_xlabel(r'$T / T_c$', fontsize=14)
    ax2.set_ylabel(r'$C_S(T) / C_N(T_c)$', fontsize=14)
    ax2.axvline(1, color='red', linestyle='--', label=r'$T_c$')
    ax2.axhline(1, color='gray', linestyle=':', label=r'$C_N(T_c)$') # Normal state value at Tc for comparison
    ax2.legend()
    ax2.set_xlim(0, 1.05)
    ax2.set_ylim(-0.1, 2.0) # BCS theory predicts a jump of ~1.43 at Tc
    ax2.grid(True, linestyle=':', alpha=0.7)

    plt.tight_layout()
    plt.show()