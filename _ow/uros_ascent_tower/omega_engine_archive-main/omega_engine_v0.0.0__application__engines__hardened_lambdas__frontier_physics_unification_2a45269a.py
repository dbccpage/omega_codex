"""
--- yaml
title: frontier_physics_unification_2a45269a
file_name: frontier_physics_unification_2a45269a.py
file_location: ~/anomalon/anomalon_kernel/application/engines/hardened_lambdas/frontier_physics_unification_2a45269a.py
status: Goo
invariance_level: Tier 0
logic_system: Subobject Classifier (Omega)
substrate: Python
---
"""

import numpy as np
import matplotlib.pyplot as plt
from scipy.integrate import solve_ivp
from typing import Tuple, Sequence, Dict

# --- 1. Constants and Initial Conditions ---

# Fundamental constants
PI = np.pi

# Electroweak scale
M_Z = 91.1876  # GeV

# Reduced Planck mass (for the upper limit of running)
M_PLANCK = 2.435e18  # GeV

# Initial conditions for couplings at M_Z
# From experimental data:
alpha_EM_MZ = 1 / 127.9      # Electromagnetic coupling
sin2thetaW_MZ = 0.2312     # Weak mixing angle squared
alpha_S_MZ = 0.1184        # Strong coupling (alpha_3)

# Calculate initial alpha_1 and alpha_2 from experimental values,
# using the GUT-normalized alpha_1 convention: alpha_1 = (5/3) * alpha_Y
# alpha_EM = alpha_2 * sin^2(theta_W)
# alpha_EM = alpha_Y * cos^2(theta_W)
# alpha_Y = alpha_EM / cos^2(theta_W)
# alpha_1 = (5/3) * alpha_Y = (5/3) * alpha_EM / (1 - sin^2(theta_W))
alpha_2_MZ = alpha_EM_MZ / sin2thetaW_MZ
alpha_1_MZ = (5/3) * alpha_EM_MZ / (1 - sin2thetaW_MZ)
alpha_3_MZ = alpha_S_MZ

initial_alphas = np.array([alpha_1_MZ, alpha_2_MZ, alpha_3_MZ])
print(f"Initial couplings at M_Z ({M_Z:.2f} GeV):")
print(f"  alpha_1(M_Z) = {initial_alphas[0]:.4f}")
print(f"  alpha_2(M_Z) = {initial_alphas[1]:.4f}")
print(f"  alpha_3(M_Z) = {initial_alphas[2]:.4f}")

# --- 2. Beta Function Coefficients ---

# Standard Model (SM) coefficients (3 generations, 1 Higgs doublet)
# 1-loop (b_i)
b_sm_1l = np.array([41/10, -19/6, -7])

# 2-loop (c_ij matrix) - From Langacker, Rev. Mod. Phys. 81, 1199 (2009), Table III
c_sm_2l = np.array([
    [199/50, 27/10, 44/5],
    [9/10, 35/6, 18],
    [11/10, 9/2, 4/3]
])

# Minimal Supersymmetric Standard Model (MSSM) coefficients (3 generations, 2 Higgs doublets)
# 1-loop (b_i)
b_mssm_1l = np.array([33/5, 1, -3])

# 2-loop (c_ij matrix) - From Langacker, Rev. Mod. Phys. 81, 1199 (2009), Table III
c_mssm_2l = np.array([
    [199/25, 27/5, 88/5],
    [9/5, 49/3, 18],
    [11/5, 9, 4]
])

# --- 3. Beta Functions (ODE system) ---

def beta_function(t: float, alphas: np.ndarray, b_coeffs: np.ndarray,
                  c_matrix: np.ndarray | None = None, loop_order: int = 1) -> np.ndarray:
    """
    Computes the beta function for gauge couplings.
    d(alpha_i) / d(ln mu) = (alpha_i^2 / (2*pi)) * [ b_i + (1/(4*pi)) * sum_j (c_ij * alpha_j) ]

    Args:
        t (float): Independent variable (ln mu), unused but required by solve_ivp.
        alphas (np.ndarray): Array of current gauge couplings [alpha_1, alpha_2, alpha_3].
        b_coeffs (np.ndarray): 1-loop beta function coefficients [b_1, b_2, b_3].
        c_matrix (np.ndarray | None): 2-loop beta function coefficients c_ij matrix. Defaults to None.
        loop_order (int): The loop order (1 or 2) for calculation.

    Returns:
        np.ndarray: Array of d(alpha_i)/d(ln mu) values.
    """
    # 1-loop contribution (vectorized)
    da_dt = (alphas**2 / (2 * PI)) * b_coeffs

    # 2-loop contribution (if requested and coefficients are provided)
    if loop_order == 2 and c_matrix is not None:
        # Calculate sum_j (c_ij * alpha_j) using matrix-vector product
        c_dot_alpha = np.dot(c_matrix, alphas)
        da_dt += (alphas**2 / (2 * PI)) * (1 / (4 * PI)) * c_dot_alpha

    return da_dt

# Wrapper functions for solve_ivp to easily switch between models and loop orders
def beta_sm_1loop(t: float, alphas: np.ndarray) -> np.ndarray:
    return beta_function(t, alphas, b_sm_1l, loop_order=1)

def beta_sm_2loop(t: float, alphas: np.ndarray) -> np.ndarray:
    return beta_function(t, alphas, b_sm_1l, c_sm_2l, loop_order=2)

def beta_mssm_1loop(t: float, alphas: np.ndarray) -> np.ndarray:
    return beta_function(t, alphas, b_mssm_1l, loop_order=1)

def beta_mssm_2loop(t: float, alphas: np.ndarray) -> np.ndarray:
    return beta_function(t, alphas, b_mssm_1l, c_mssm_2l, loop_order=2)

# --- 4. Running the RG equations ---

# Set up the integration range for ln(mu)
t_initial = np.log(M_Z)
t_final = np.log(M_PLANCK * 2) # Go slightly beyond Planck scale for full running

num_points = 500
t_eval = np.linspace(t_initial, t_final, num_points)

print("\nRunning Standard Model (SM) 1-loop...")
sol_sm_1l = solve_ivp(beta_sm_1loop, (t_initial, t_final), initial_alphas, t_eval=t_eval)
alphas_sm_1l = sol_sm_1l.y.T

print("Running Standard Model (SM) 2-loop...")
sol_sm_2l = solve_ivp(beta_sm_2loop, (t_initial, t_final), initial_alphas, t_eval=t_eval)
alphas_sm_2l = sol_sm_2l.y.T

print("Running MSSM 1-loop...")
sol_mssm_1l = solve_ivp(beta_mssm_1loop, (t_initial, t_final), initial_alphas, t_eval=t_eval)
alphas_mssm_1l = sol_mssm_1l.y.T

print("Running MSSM 2-loop...")
sol_mssm_2l = solve_ivp(beta_mssm_2loop, (t_initial, t_final), initial_alphas, t_eval=t_eval)
alphas_mssm_2l = sol_mssm_2l.y.T

# Convert t_eval back to energy scale mu
mu_values = np.exp(t_eval)

# --- 5. Plotting ---

plt.style.use('seaborn-v0_8-darkgrid')
plt.rcParams.update({'font.size': 12, 'axes.labelsize': 14, 'legend.fontsize': 12,
                      'xtick.labelsize': 12, 'ytick.labelsize': 12})

fig, axes = plt.subplots(2, 2, figsize=(14, 10), sharey=True)
fig.suptitle('Renormalization Group Running of Gauge Couplings', fontsize=16)

def plot_running(ax: plt.Axes, mu: np.ndarray, alphas: np.ndarray, title: str) -> None:
    ax.plot(mu, alphas[:, 0], label=r'$\alpha_1$ (U(1))', color='red', linewidth=1.5)
    ax.plot(mu, alphas[:, 1], label=r'$\alpha_2$ (SU(2))', color='blue', linewidth=1.5)
    ax.plot(mu, alphas[:, 2], label=r'$\alpha_3$ (SU(3))', color='green', linewidth=1.5)
    ax.set_xscale('log')
    ax.set_xlabel('Energy Scale $\\mu$ [GeV]')
    ax.set_ylabel(r'$\alpha_i$')
    ax.set_title(title)
    ax.legend(loc='upper left')
    ax.set_ylim(0, 0.25) # Consistent y-limit for better comparison
    ax.set_xlim(M_Z, M_PLANCK*2)
    ax.axvline(M_PLANCK, color='gray', linestyle='--', label='Reduced Planck Scale')

plot_running(axes[0, 0], mu_values, alphas_sm_1l, 'Standard Model (1-Loop)')
plot_running(axes[0, 1], mu_values, alphas_sm_2l, 'Standard Model (2-Loop)')
plot_running(axes[1, 0], mu_values, alphas_mssm_1l, 'MSSM (1-Loop)')
plot_running(axes[1, 1], mu_values, alphas_mssm_2l, 'MSSM (2-Loop)')

plt.tight_layout(rect=[0, 0.03, 1, 0.95])
plt.show()

# --- 6. Unification Check and GUT Scale ---

def find_gut_scale(mu_values: np.ndarray, alphas_data: np.ndarray,
                   tolerance: float = 1e-3) -> Tuple[float, np.ndarray, float, bool]:
    """
    Finds the energy scale where couplings are closest to unification.
    Unification is defined by minimizing the sum of squared differences between alpha_1, alpha_2, and alpha_3.

    Args:
        mu_values (np.ndarray): Array of energy scales.
        alphas_data (np.ndarray): Array of coupling values [alpha_1, alpha_2, alpha_3] at each mu.
        tolerance (float): Threshold for RMS difference to consider couplings 'unified'.

    Returns:
        tuple: (GUT_scale, GUT_couplings, RMS_difference, is_unified)
    """
    # Calculate the sum of squared differences for each point
    # diff = (alpha_1 - alpha_2)^2 + (alpha_2 - alpha_3)^2 + (alpha_3 - alpha_1)^2
    diffs = np.sum(np.diff(alphas_data, axis=1)**2, axis=1) + (alphas_data[:, 0] - alphas_data[:, 2])**2
    
    # Find the index of the minimum difference
    min_diff_idx = np.argmin(diffs)
    
    gut_scale = mu_values[min_diff_idx]
    gut_alphas = alphas_data[min_diff_idx]
    
    # Calculate the RMS difference at this point
    rms_diff = np.sqrt(diffs[min_diff_idx] / 3) # Divide by 3 for average squared difference
    
    is_unified = rms_diff < tolerance
    
    return gut_scale, gut_alphas, rms_diff, is_unified

print("\n--- Unification Scales and Analysis ---")

# SM 1-loop analysis
gut_sm_1l_scale, gut_sm_1l_alphas, gut_sm_1l_rms, sm_1l_unified = find_gut_scale(mu_values, alphas_sm_1l, tolerance=0.01)
print(f"\nStandard Model (1-Loop):")
print(f"  Closest approach scale: {gut_sm_1l_scale:.3e} GeV")
print(f"  Couplings at this scale: {gut_sm_1l_alphas}")
print(f"  RMS difference: {gut_sm_1l_rms:.3e}")
print(f"  --> Unification: {'YES (within tolerance)' if sm_1l_unified else 'NO'}")
if not sm_1l_unified:
    print("      Couplings clearly do NOT unify in SM 1-loop.")

# SM 2-loop analysis
gut_sm_2l_scale, gut_sm_2l_alphas, gut_sm_2l_rms, sm_2l_unified = find_gut_scale(mu_values, alphas_sm_2l, tolerance=0.01)
print(f"\nStandard Model (2-Loop):")
print(f"  Closest approach scale: {gut_sm_2l_scale:.3e} GeV")
print(f"  Couplings at this scale: {gut_sm_2l_alphas}")
print(f"  RMS difference: {gut_sm_2l_rms:.3e}")
print(f"  --> Unification: {'YES (within tolerance)' if sm_2l_unified else 'NO'}")
if not sm_2l_unified:
    print("      Couplings clearly do NOT unify in SM 2-loop.")


# MSSM 1-loop analysis
gut_mssm_1l_scale, gut_mssm_1l_alphas, gut_mssm_1l_rms, mssm_1l_unified = find_gut_scale(mu_values, alphas_mssm_1l, tolerance=0.001)
print(f"\nMSSM (1-Loop):")
print(f"  GUT Scale: {gut_mssm_1l_scale:.3e} GeV")
print(f"  Couplings at GUT scale: {gut_mssm_1l_alphas}")
print(f"  RMS difference: {gut_mssm_1l_rms:.3e}")
print(f"  --> Unification: {'YES (within tolerance)' if mssm_1l_unified else 'NO (but very close)'}")
if mssm_1l_unified:
    print("      Couplings unify beautifully in MSSM 1-loop!")

# MSSM 2-loop analysis
gut_mssm_2l_scale, gut_mssm_2l_alphas, gut_mssm_2l_rms, mssm_2l_unified = find_gut_scale(mu_values, alphas_mssm_2l, tolerance=0.001)
print(f"\nMSSM (2-Loop):")
print(f"  GUT Scale: {gut_mssm_2l_scale:.3e} GeV")
print(f"  Couplings at GUT scale: {gut_mssm_2l_alphas}")
print(f"  RMS difference: {gut_mssm_2l_rms:.3e}")
print(f"  --> Unification: {'YES (within tolerance)' if mssm_2l_unified else 'NO (but very close)'}")
if mssm_2l_unified:
    print("      Couplings unify remarkably well in MSSM 2-loop!")