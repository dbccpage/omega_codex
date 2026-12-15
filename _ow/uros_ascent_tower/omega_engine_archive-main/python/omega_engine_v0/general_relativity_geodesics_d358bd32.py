"""
--- yaml
title: general_relativity_geodesics_d358bd32
file_name: general_relativity_geodesics_d358bd32.py
file_location: ~/anomalon/anomalon_kernel/application/engines/hardened_lambdas/general_relativity_geodesics_d358bd32.py
status: Goo
invariance_level: Tier 0
logic_system: Subobject Classifier (Omega)
substrate: Python
---
"""

import numpy as np
import matplotlib.pyplot as plt
from scipy.integrate import solve_ivp
from typing import List, Tuple, Union, Callable

# --- Configuration and Constants ---
# Geometrized units: G = c = 1. Distances are measured in units of M (black hole mass).
M = 1.0  # Black hole mass in geometrized units

# Key radii in units of M
EVENT_HORIZON_RADIUS = 2 * M
PHOTON_SPHERE_RADIUS = 3 * M

# Critical impact parameter for the photon sphere (b_critical = 3 * sqrt(3) * M)
B_PHOTON_SPHERE = 3 * np.sqrt(3) * M 

# --- Geodesic Equations (u = 1/r, v = du/d_phi) ---
# These are the first-order ODEs derived from d^2u/d_phi^2 + u = 3Mu^2
def geodesic_equations(phi: float, Y: List[float], M: float) -> List[float]:
    """
    Differential equations for null geodesics (photon orbits) in Schwarzschild spacetime.
    Y = [u, v] where u = 1/r and v = du/d_phi.

    Args:
        phi: The angular coordinate (our 'time' parameter for integration).
        Y: The state vector [u, v].
        M: Black hole mass.

    Returns:
        The derivatives [du/d_phi, dv/d_phi].
    """
    u, v = Y
    
    # The `if u <= 0: return [0, 0]` check has been removed.
    # solve_ivp's event system is designed to handle physical boundaries and terminate
    # integration. If u approaches 0 (r approaches infinity), the integration will
    # continue until the `phi_span` is exhausted or an escape event is triggered.
    # Any unphysical states (like u < 0 meaning r < 0) are handled by the solver
    # or should have been caught by an event.

    d_u_d_phi = v
    d_v_d_phi = -u + 3 * M * u**2
    return [d_u_d_phi, d_v_d_phi]

# --- Event Handling for solve_ivp ---
# We define events to stop the integration when certain conditions are met.

def event_fall_into_bh(phi: float, Y: List[float], M: float) -> float:
    """
    Event function for solve_ivp: triggers when the photon crosses the event horizon.
    This occurs when u = 1/(2M).
    """
    u = Y[0]
    return u - 1/(2*M)

event_fall_into_bh.terminal = True  # Stop integration when this event occurs
event_fall_into_bh.direction = 1   # Trigger when u increases past 1/(2M)

def create_event_escape(u_initial: float) -> Callable:
    """
    Factory function to create an event for escaping to the initial distance.
    This is necessary because solve_ivp's event system doesn't directly
    support passing extra arguments like `u_initial` to the event function.
    """
    def event_escape_to_infinity(phi: float, Y: List[float], M_val: float) -> float:
        u = Y[0]
        # Trigger when u decreases back to its initial value (meaning it's escaping)
        return u - u_initial
    event_escape_to_infinity.terminal = True
    event_escape_to_infinity.direction = -1 # Trigger when u decreases past u_initial
    return event_escape_to_infinity

# --- Orbit Simulation Function ---

def simulate_photon_orbit(
    b: float, 
    M: float, 
    r_initial: float = 20.0 * M, 
    phi_span: Tuple[float, float] = (0, 40 * np.pi)
) -> Union[Tuple[np.ndarray, np.ndarray], Tuple[None, None]]:
    """
    Simulates a single photon orbit around a Schwarzschild black hole.

    Args:
        b: The impact parameter of the photon.
        M: Black hole mass.
        r_initial: Initial radial distance from where the photon starts.
            This should be far enough from the black hole (e.g., >> 3M).
        phi_span: (phi_start, phi_end) range for integration. A large range
            is needed to capture spiraling orbits.

    Returns:
        (r_coordinates, phi_coordinates) of the orbit as numpy arrays.
        Returns (None, None) if the initial conditions are physically impossible
        or if the integration fails.
    """
    u_initial = 1 / r_initial

    # Calculate initial v = du/d_phi.
    # The equation for (du/d_phi)^2 is (1/b^2) * (1 - b^2 u^2 + 2Mb^2 u^3).
    # We choose the positive root for v to represent an incoming photon (r decreasing, u increasing).
    term_under_sqrt = (1 / b**2) * (1 - b**2 * u_initial**2 + 2 * M * b**2 * u_initial**3)
    
    if term_under_sqrt < 0:
        print(f"Warning: b={b/M:.2f}M, r_initial={r_initial/M:.2f}M. "
              f"Impossible initial velocity (term under sqrt is negative: {term_under_sqrt:.2e}).")
        return None, None

    v_initial = np.sqrt(term_under_sqrt)
    Y0 = [u_initial, v_initial]  # Initial state [u, v]
    
    event_escape = create_event_escape(u_initial)

    try:
        sol = solve_ivp(
            fun=geodesic_equations,
            t_span=phi_span,
            y0=Y0,
            args=(M,),
            method='DOP853',  # A robust high-order explicit Runge-Kutta method
            events=[event_fall_into_bh, event_escape],
            dense_output=True # Enables `sol.sol` for interpolated solution, though we'll use direct points.
        )
        
        # Extract the solution points directly from the solver's output.
        # sol.t provides the angular coordinates (phi) at which the solver steps were taken.
        # sol.y[0] provides the corresponding u = 1/r values.
        phi_out = sol.t
        u_out = sol.y[0]
        
        # Convert u back to r
        r_out = 1 / u_out
        
        return r_out, phi_out

    except Exception as e:
        print(f"Error simulating orbit for b={b/M:.2f}M: {e}")
        return None, None

# --- Main Plotting Routine ---

if __name__ == "__main__":
    print(f"Black hole mass (M) = {M:.1f}")
    print(f"Event Horizon at r = {EVENT_HORIZON_RADIUS:.1f}M")
    print(f"Photon Sphere at r = {PHOTON_SPHERE_RADIUS:.1f}M")
    print(f"Critical impact parameter (b_photon_sphere) = {B_PHOTON_SPHERE:.4f}M")

    # Define impact parameters for different types of orbits
    impact_parameters = [
        0.999 * B_PHOTON_SPHERE, # Slightly less than critical, spirals in
        1.000 * B_PHOTON_SPHERE, # Exactly critical, attempts to orbit
        1.001 * B_PHOTON_SPHERE, # Slightly more than critical, spirals out
        0.5 * B_PHOTON_SPHERE,   # Significantly less, falls directly into BH
        2.0 * B_PHOTON_SPHERE,   # Significantly more, wide scattering
    ]
    
    labels = [
        f'b={impact_parameters[0]/M:.2f}M (Near-capture spiral in)',
        f'b={impact_parameters[1]/M:.2f}M (Photon sphere attempt)',
        f'b={impact_parameters[2]/M:.2f}M (Near-capture spiral out)',
        f'b={impact_parameters[3]/M:.2f}M (Direct fall-in)',
        f'b={impact_parameters[4]/M:.2f}M (Wide deflection/escape)',
    ]
    
    colors = ['firebrick', 'gold', 'forestgreen', 'darkviolet', 'steelblue']
    
    # Setup the plot
    plt.figure(figsize=(11, 11))
    
    # Plot the black hole event horizon
    bh_circle = plt.Circle((0, 0), EVENT_HORIZON_RADIUS, color='black', alpha=0.9, label='Event Horizon (r=2M)', zorder=2)
    plt.gca().add_patch(bh_circle)
    
    # Plot the photon sphere
    ps_circle = plt.Circle((0, 0), PHOTON_SPHERE_RADIUS, color='gray', linestyle='--', fill=False, label='Photon Sphere (r=3M)', zorder=1)
    plt.gca().add_patch(ps_circle)

    # Simulate and plot each photon orbit
    initial_r_for_plots = 20.0 * M 
    for i, b_val in enumerate(impact_parameters):
        print(f"\nSimulating orbit for b = {b_val/M:.2f}M (Type: {labels[i].split('(')[1][:-1]})")
        r_orbit, phi_orbit = simulate_photon_orbit(b_val, M, r_initial=initial_r_for_plots)
        
        if r_orbit is not None and phi_orbit is not None:
            # Convert polar coordinates (r, phi) to Cartesian (x, y)
            x_orbit = r_orbit * np.cos(phi_orbit)
            y_orbit = r_orbit * np.sin(phi_orbit)
            plt.plot(x_orbit, y_orbit, label=labels[i], color=colors[i], linewidth=1.5, zorder=i+3)
        else:
            print(f"Skipping plot for b = {b_val/M:.2f}M due to simulation issue.")
            
    # Add an indicator for the initial position of incoming photons
    plt.plot(initial_r_for_plots, 0, 'o', color='white', markeredgecolor='black', markersize=6, 
             label=f'Initial Position (r={initial_r_for_plots/M:.1f}M)', zorder=10)
    plt.arrow(initial_r_for_plots, 0, -2*M, 0, head_width=0.7*M, head_length=1.0*M, 
              fc='white', ec='black', linewidth=0.8, zorder=10)


    # --- Plot Settings ---
    plt.xlabel('x (in units of M)', fontsize=12)
    plt.ylabel('y (in units of M)', fontsize=12)
    plt.title('Photon Orbits Around a Schwarzschild Black Hole', fontsize=14)
    plt.grid(True, linestyle=':', alpha=0.6)
    plt.gca().set_aspect('equal', adjustable='box') # Ensure equal scaling for x and y axes
    
    # Set plot limits dynamically based on the furthest initial point
    max_plot_radius = initial_r_for_plots * 1.2
    plt.xlim(-max_plot_radius, max_plot_radius)
    plt.ylim(-max_plot_radius, max_plot_radius)
    
    plt.legend(loc='upper right', fontsize='small')
    plt.show()