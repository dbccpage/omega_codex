"""
--- yaml
title: frontier_physics_dark_energy_37cfd7e0
file_name: frontier_physics_dark_energy_37cfd7e0.py
file_location: ~/anomalon/anomalon_kernel/application/engines/hardened_lambdas/frontier_physics_dark_energy_37cfd7e0.py
status: Goo
invariance_level: Tier 0
logic_system: Subobject Classifier (Omega)
substrate: Python
---
"""

import numpy as np
from scipy.integrate import solve_ivp
from scipy.interpolate import interp1d

# --- 0. Physical Constants and Conversion Factors ---
# Using natural units where c=hbar=1. Values in GeV where appropriate.
M_pl_GeV = 2.435e18  # Reduced Planck mass in GeV
c_kms = 299792.458  # Speed of light in km/s

# --- 1. Quintessence Model Implementation ---

def get_Omega_r0(h: float) -> float:
    """
    Calculate Omega_r0 (radiation density parameter) including photons and neutrinos.
    Assumes T_CMB = 2.7255 K and N_eff = 3.046 for neutrinos.
    Omega_gamma_0 = 2.47e-5 * (T_CMB/2.7255)^4 / h^2
    Omega_nu_0 = N_eff * (7/8) * (4/11)^(4/3) * Omega_gamma_0
    """
    T_CMB = 2.7255  # Kelvin
    N_eff = 3.046   # Effective number of relativistic neutrino species
    # Omega_gamma_0 for T_CMB = 2.7255 K and h=1.0, is approx 2.47e-5
    Omega_gamma_0 = 2.472e-5 / (h**2)
    Omega_nu_0 = N_eff * (7/8) * (4/11)**(4/3) * Omega_gamma_0
    return Omega_gamma_0 + Omega_nu_0

def quintessence_odes(N: float, y: np.ndarray, Omega_m_0: float, h: float, lambda_p: float, log_M_hat_quad: float) -> list[float]:
    """
    Coupled Friedmann and scalar field equations for a rolling quintessence model.
    Independent variable: N = ln(a)
    State vector y = [phi_hat, dphi_hat_dN]
        phi_hat = phi / M_pl (dimensionless scalar field)
        dphi_hat_dN = d(phi_hat) / dN (derivative w.r.t. ln(a))

    Parameters:
        N (float): Natural logarithm of the scale factor, ln(a).
        y (np.ndarray): State vector [phi_hat, dphi_hat_dN].
        Omega_m_0 (float): Current matter density parameter.
        h (float): Hubble constant parameter (H_0 = 100h km/s/Mpc).
        lambda_p (float): Parameter lambda in V(phi).
        log_M_hat_quad (float): log10(M_hat^4) where M_hat^4 = M^4 / (3 H_0^2 M_pl^2).
    """
    phi_hat, dphi_hat_dN = y

    a = np.exp(N)
    
    # Calculate Omega_r_0 based on current h
    Omega_r_0 = get_Omega_r0(h)
    
    # M_hat_quad is the dimensionless potential amplitude M^4 / (3 H_0^2 M_pl^2)
    M_hat_quad = 10**log_M_hat_quad

    # Dimensionless potential and its derivative
    V_hat = M_hat_quad * np.exp(-lambda_p * phi_hat)
    dV_hat_dphi_hat = -lambda_p * M_hat_quad * np.exp(-lambda_p * phi_hat)

    # Calculate H_bar^2 (dimensionless Hubble parameter squared, H^2/H_0^2)
    # H_bar^2 = (Omega_m_0 * a^{-3} + Omega_r_0 * a^{-4} + V_hat) / (1 - (1/6) * (dphi_hat_dN)^2)
    kinetic_term_denom = (1 - (1/6) * dphi_hat_dN**2)
    if kinetic_term_denom <= 0:
        # This implies superluminal propagation or other unphysical behavior.
        # Return NaN for derivatives to signal solver failure.
        return [np.nan, np.nan] 
    
    H_bar_sq = (Omega_m_0 * a**-3 + Omega_r_0 * a**-4 + V_hat) / kinetic_term_denom
    
    if H_bar_sq < 0: # Ensure H_bar_sq is positive
        return [np.nan, np.nan]

    # Calculate rho_phi_hat and P_phi_hat (dimensionless scalar field density and pressure)
    rho_phi_hat = (1/6) * dphi_hat_dN**2 * H_bar_sq + V_hat
    P_phi_hat = (1/6) * dphi_hat_dN**2 * H_bar_sq - V_hat
    
    # Calculate total effective equation of state w_total
    # P_total_hat = P_matter_hat + P_radiation_hat + P_phi_hat
    # P_matter_hat = 0
    # P_radiation_hat = (1/3) * Omega_r_0 * a**-4 (since P_r = rho_r/3)
    # rho_total_hat is H_bar_sq (normalized total energy density)
    w_total = ( (1/3) * Omega_r_0 * a**-4 + P_phi_hat ) / H_bar_sq

    # Calculate dlnH_bar/dN
    dlnH_bar_dN = - (3/2) * (1 + w_total)

    # Scalar field equation of motion: d^2phi_hat/dN^2
    # CRITIQUE FIX: Corrected factor from 1 to 3 in the potential derivative term.
    d2phi_hat_dN2 = - (3 + dlnH_bar_dN) * dphi_hat_dN - (3 / H_bar_sq) * dV_hat_dphi_hat

    return [dphi_hat_dN, d2phi_hat_dN2]

def solve_quintessence_model(Omega_m_0: float, h: float, lambda_p: float, log_M_hat_quad: float, phi_initial_val: float) -> tuple[interp1d | None, interp1d | None, interp1d | None, interp1d | None]:
    """
    Solve the ODEs for the quintessence model and return interpolated functions for H_bar(N) and w_phi(N).
    
    Parameters:
        Omega_m_0 (float): Current matter density parameter.
        h (float): Hubble constant parameter (H_0 = 100h km/s/Mpc).
        lambda_p (float): Parameter lambda in V(phi).
        log_M_hat_quad (float): log10(M_hat^4) where M_hat^4 = M^4 / (3 H_0^2 M_pl^2).
        phi_initial_val (float): Initial value for phi_hat at N_initial.

    Returns:
        tuple[interp1d, interp1d, interp1d, interp1d] or (None, None, None, None):
        Tuple containing interpolated functions for H_bar(N), w_phi(N), phi_hat(N), dphi_hat_dN(N).
        Returns Nones if the ODE solution fails or hits unphysical regions.
    """
    N_initial = np.log(1e-6)  # Start integration at a very early universe (a = 1e-6)
    N_final = 0.0             # End integration at today (a = 1)
    
    # Initial conditions: [phi_hat_initial, dphi_hat_dN_initial]
    # CRITIQUE NOTE: dphi_hat_dN_initial = 0.0 assumes the field starts at rest (slow-roll)
    # in the early universe, which is a common simplification.
    y_initial = [phi_initial_val, 0.0]

    # Use solve_ivp to integrate the ODEs
    sol = solve_ivp(
        quintessence_odes,
        [N_initial, N_final],
        y_initial,
        args=(Omega_m_0, h, lambda_p, log_M_hat_quad),
        dense_output=True,
        rtol=1e-7, atol=1e-9 # Tighter tolerances for better accuracy
    )
    
    if not sol.success:
        return None, None, None, None

    # CRITIQUE FIX: Completing the incomplete code block to generate interpolated functions.
    # Evaluate the solution on a denser grid for robust interpolation.
    N_eval = np.linspace(N_initial, N_final, 500) # Use 500 points for dense evaluation
    
    # Get phi_hat and dphi_hat_dN values from the solution at the evaluation points
    phi_hat_vals, dphi_hat_dN_vals = sol.sol(N_eval)

    # Initialize lists to store derived quantities
    H_bar_vals = []
    w_phi_vals = []
    
    # Pre-calculate constants that don't change within the loop
    Omega_r_0 = get_Omega_r0(h)
    M_hat_quad = 10**log_M_hat_quad

    # Calculate H_bar and w_phi at each point on the N_eval grid
    for i in range(len(N_eval)):
        N = N_eval[i]
        a = np.exp(N)
        phi_hat = phi_hat_vals[i]
        dphi_hat_dN = dphi_hat_dN_vals[i]

        V_hat = M_hat_quad * np.exp(-lambda_p * phi_hat)

        # Re-evaluate H_bar_sq and other terms, including error checks
        kinetic_term_denom = (1 - (1/6) * dphi_hat_dN**2)
        if kinetic_term_denom <= 0:
            # If solution becomes unphysical during post-processing, return failure
            return None, None, None, None

        H_bar_sq = (Omega_m_0 * a**-3 + Omega_r_0 * a**-4 + V_hat) / kinetic_term_denom
        
        if H_bar_sq < 0:
            return None, None, None, None
        
        rho_phi_hat = (1/6) * dphi_hat_dN**2 * H_bar_sq + V_hat
        P_phi_hat = (1/6) * dphi_hat_dN**2 * H_bar_sq - V_hat

        # Ensure rho_phi_hat is not zero for w_phi calculation to avoid division by zero
        if np.isclose(rho_phi_hat, 0.0) and np.isclose(P_phi_hat, 0.0):
             w_phi = 0.0 # Field has no energy, effectively
        elif np.isclose(rho_phi_hat, 0.0):
            return None, None, None, None # Unphysical state if P_phi is non-zero but rho_phi is zero
        else:
            w_phi = P_phi_hat / rho_phi_hat

        H_bar_vals.append(np.sqrt(H_bar_sq))
        w_phi_vals.append(w_phi)
    
    # Convert lists to NumPy arrays for interpolation
    H_bar_vals = np.array(H_bar_vals)
    w_phi_vals = np.array(w_phi_vals)

    # Create interpolated functions for H_bar(N) and w_phi(N), and the field itself
    H_bar_interp = interp1d(N_eval, H_bar_vals, kind='cubic', fill_value="extrapolate")
    w_phi_interp = interp1d(N_eval, w_phi_vals, kind='cubic', fill_value="extrapolate")
    phi_hat_interp = interp1d(N_eval, phi_hat_vals, kind='cubic', fill_value="extrapolate")
    dphi_hat_dN_interp = interp1d(N_eval, dphi_hat_dN_vals, kind='cubic', fill_value="extrapolate")

    return H_bar_interp, w_phi_interp, phi_hat_interp, dphi_hat_dN_interp