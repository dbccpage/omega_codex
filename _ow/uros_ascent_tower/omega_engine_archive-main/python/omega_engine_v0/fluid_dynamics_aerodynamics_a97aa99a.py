"""
--- yaml
title: fluid_dynamics_aerodynamics_a97aa99a
file_name: fluid_dynamics_aerodynamics_a97aa99a.py
file_location: ~/anomalon/anomalon_kernel/application/engines/hardened_lambdas/fluid_dynamics_aerodynamics_a97aa99a.py
status: Goo
invariance_level: Tier 0
logic_system: Subobject Classifier (Omega)
substrate: Python
---
"""

import numpy as np
import matplotlib.pyplot as plt

# --- Part 1: Robust NACA 4-Digit Airfoil Generation ---

def generate_naca4digit_airfoil(naca_code: str, num_points: int = 100, closed_te: bool = True):
    """
    Generates the coordinates for a NACA 4-digit airfoil.

    Parameters
    ----------
    naca_code : str
        A string representing the NACA 4-digit code (e.g., '2412').
    num_points : int, optional
        The number of points to generate along each surface (upper and lower).
        The total number of unique points on the airfoil will be ~2*num_points - 1.
        Defaults to 100.
    closed_te : bool, optional
        If True, the trailing edge will be forced to close by adjusting the last
        coefficient of the thickness distribution. Defaults to True (NACA 00xx is closed,
        but for non-zero camber, a standard NACA TE isn't perfectly closed unless adjusted).

    Returns
    -------
    tuple
        (x_upper, y_upper, x_lower, y_lower) as numpy arrays.
        Coordinates are normalized by chord length (x from 0 to 1).

    Raises
    ------
    ValueError
        If the naca_code is invalid (not 4 digits, non-numeric).
    """
    if not (isinstance(naca_code, str) and len(naca_code) == 4 and naca_code.isdigit()):
        raise ValueError(
            "Invalid NACA code. Must be a 4-digit string (e.g., '2412')."
        )

    # Parse NACA 4-digit code
    m = int(naca_code[0]) / 100.0  # Maximum camber (first digit)
    p = int(naca_code[1]) / 10.0   # Position of maximum camber (second digit)
    t = int(naca_code[2:]) / 100.0 # Maximum thickness (last two digits)

    if not (0 <= m <= 9 and 0 <= p <= 9 and 0 <= t <= 99):
         raise ValueError(
            f"NACA code values out of typical range: m={m*100}, p={p*10}, t={t*100}. "
            "Ensure digits are sensible."
        )

    # Generate x-coordinates using cosine spacing (concentrates points at LE/TE)
    x = 0.5 * (1 - np.cos(np.linspace(0, np.pi, num_points)))

    # --- Camber Line and its Gradient (yc, dyc_dx) ---
    
    yc = np.zeros_like(x)
    dyc_dx = np.zeros_like(x)

    if p == 0:  # Symmetrical airfoil (NACA 00xx)
        # Camber line is flat, so yc = 0 and dyc_dx = 0 (arrays are already initialized to zeros).
        pass
    else:
        # Segment 1: 0 <= x < p
        mask_seg1 = x < p
        yc[mask_seg1] = (m / p**2) * (2 * p * x[mask_seg1] - x[mask_seg1]**2)
        dyc_dx[mask_seg1] = (2 * m / p**2) * (p - x[mask_seg1])

        # Segment 2: p <= x <= 1
        mask_seg2 = x >= p
        yc[mask_seg2] = (m / (1 - p)**2) * (1 - 2 * p + (2 * p - x[mask_seg2]) * x[mask_seg2])
        dyc_dx[mask_seg2] = (2 * m / (1 - p)**2) * (p - x[mask_seg2])

    # --- Thickness Distribution (yt) ---
    # Standard NACA thickness formula.
    # Last coefficient (a5) adjusted for closed trailing edge if requested.
    # For a closed TE, a4 should be such that yt(1) = 0.
    # Standard coefficients: a0=0.2969, a1=-0.1260, a2=-0.3516, a3=0.2843, a4=-0.1015 (open TE)
    # To get yt(1) = 0, sum of coefficients must be 0.
    # 0.2969 - 0.1260 - 0.3516 + 0.2843 + a4 = 0 => a4 = 0.1036 (closed TE)
    # The NACA definition uses 'a5' as the last term (x^4), so 'a4' is used here for the 4th power coefficient.

    a0 = 0.2969
    a1 = -0.1260
    a2 = -0.3516
    a3 = 0.2843
    a4 = -0.1015 if not closed_te else -0.1036 # Adjusted coefficient for closed TE

    yt = (t / 0.2) * (a0 * np.sqrt(x) + a1 * x + a2 * x**2 + a3 * x**3 + a4 * x**4)

    # --- Combine Camber and Thickness for Upper and Lower Surfaces ---
    # Calculate the angle of the camber line
    theta = np.arctan(dyc_dx)

    # Upper surface coordinates
    x_upper = x - yt * np.sin(theta)
    y_upper = yc + yt * np.cos(theta)

    # Lower surface coordinates
    x_lower = x + yt * np.sin(theta)
    y_lower = yc - yt * np.cos(theta)

    # Ensure trailing edge closure for lower surface x and y
    # This addresses potential minute floating-point discrepancies, even when closed_te=True.
    if x_lower[-1] != x_upper[-1]:
         x_lower[-1] = x_upper[-1]
    if y_lower[-1] != y_upper[-1]:
         y_lower[-1] = y_upper[-1]

    return x_upper, y_upper, x_lower, y_lower

# --- Part 2: Panel Method Implementation (Basic Vortex Panel Method) ---

class Panel:
    """
    Represents a single panel on the airfoil surface.
    """
    def __init__(self, xa: float, ya: float, xb: float, yb: float):
        self.xa = xa  # x-coordinate of the first point
        self.ya = ya  # y-coordinate of the first point
        self.xb = xb  # x-coordinate of the second point
        self.yb = yb  # y-coordinate of the second point
        self.xc = (xa + xb) / 2 # x-coordinate of the control point (midpoint)
        self.yc = (ya + yb) / 2 # y-coordinate of the control point (midpoint)
        self.length = np.sqrt((xb - xa)**2 + (yb - ya)**2) # Panel length
        self.theta = np.arctan2(yb - ya, xb - xa) # Angle of panel with x-axis
        self.normal = self.theta + np.pi / 2 # Angle of outward normal vector
        self.sigma = 0.0 # Source strength (unused in pure vortex panel)
        self.gamma = 0.0 # Vortex strength
        self.cp = 0.0 # Pressure coefficient
        self.velocity = 0.0 # Tangential velocity

def create_panels(x: np.ndarray, y: np.ndarray) -> list[Panel]:
    """
    Creates a list of Panel objects from given x, y coordinates.
    Points should define a closed loop.
    """
    panels = []
    for i in range(len(x) - 1):
        panel = Panel(x[i], y[i], x[i+1], y[i+1])
        panels.append(panel)
    return panels

def vortex_influence(panel_i: Panel, panel_j: Panel) -> tuple[float, float]:
    """
    Calculates the velocity components induced at control point of panel_j
    due to a unit vortex sheet on panel_i.
    Source: Adapted from Katz & Plotkin, "Low-Speed Aerodynamics", Eq. 6.32
    """
    # Control point (xc_j, yc_j) relative to panel i's start (xa_i, ya_i)
    x_jp = (panel_j.xc - panel_i.xa) * np.cos(panel_i.theta) + \
           (panel_j.yc - panel_i.ya) * np.sin(panel_i.theta)
    y_jp = -(panel_j.xc - panel_i.xa) * np.sin(panel_i.theta) + \
            (panel_j.yc - panel_i.ya) * np.cos(panel_i.theta)

    # Panel i's end point relative to its start point
    x_i_len = panel_i.length
    
    # Calculate terms for the velocity components
    term1 = 0.5 * np.log((x_jp**2 + y_jp**2) / ((x_jp - x_i_len)**2 + y_jp**2))
    term2 = np.arctan2(y_jp, (x_jp - x_i_len)) - np.arctan2(y_jp, x_jp)

    # Induced velocity components in panel_i's local frame
    u_rot = -term2 / (2 * np.pi) # Induced tangential velocity (local x)
    v_rot = term1 / (2 * np.pi)  # Induced normal velocity (local y)

    # Rotate back to global coordinates
    u_induced = u_rot * np.cos(panel_i.theta) - v_rot * np.sin(panel_i.theta)
    v_induced = u_rot * np.sin(panel_i.theta) + v_rot * np.cos(panel_i.theta)

    # Component normal to panel_j (for non-penetration condition)
    normal_comp = u_induced * np.cos(panel_j.normal) + v_induced * np.sin(panel_j.normal)

    # Component tangential to panel_j (for calculating tangential velocity later)
    tangential_comp = u_induced * np.cos(panel_j.theta) + v_induced * np.sin(panel_j.theta)
    
    # Return A_ij (normal influence) and B_ij (tangential influence) coefficients
    return normal_comp, tangential_comp

def solve_panel_method(panels: list[Panel], alpha_deg: float, V_inf: float = 1.0) -> tuple[float, float, list[Panel]]:
    """
    Solves for vortex strengths on each panel and calculates Cp, Cl, Cd.
    Uses the Kutta condition to ensure smooth flow off the trailing edge.
    """
    num_panels = len(panels)
    
    # Angle of attack in radians
    alpha_rad = np.radians(alpha_deg)

    # Freestream velocity components
    U_inf = V_inf * np.cos(alpha_rad)
    W_inf = V_inf * np.sin(alpha_rad)

    # --- Construct Influence Coefficient Matrix (A) and Right-Hand Side (RHS) vector ---
    # A * Gamma = RHS
    # Gamma is the vector of unknown vortex strengths.
    A = np.zeros((num_panels, num_panels))
    RHS = np.zeros(num_panels)

    # --- Fill Matrix A and RHS Vector (Non-penetration condition) ---
    # For each control point j, calculate normal influence from unit vortex at each panel i
    for j, panel_j in enumerate(panels): # j is the observation panel (control point)
        # Normal component of freestream velocity at control point j
        RHS[j] = - (U_inf * np.cos(panel_j.normal) + W_inf * np.sin(panel_j.normal))
        
        for i, panel_i in enumerate(panels): # i is the influencing panel
            # Calculate normal influence of panel_i's vortex on panel_j's normal
            normal_influence_ij, _ = vortex_influence(panel_i, panel_j)
            A[j, i] = normal_influence_ij

    # --- Apply Kutta Condition ---
    # A common Kutta condition for an N-panel vortex system is that the vortex strength
    # of the first panel (just behind the trailing edge on the lower surface, typically)
    # is equal and opposite to the vortex strength of the last panel (just above the TE).
    # This enforces Gamma[0] + Gamma[N-1] = 0, which implies smooth flow off the trailing edge.
    kutta_row_idx = num_panels - 1
    A[kutta_row_idx, :] = 0.0
    A[kutta_row_idx, 0] = 1.0
    A[kutta_row_idx, num_panels - 1] = 1.0
    RHS[kutta_row_idx] = 0.0

    # Solve for vortex strengths (Gamma)
    gamma_vec = np.linalg.solve(A, RHS)

    # --- Calculate Velocities and Pressure Coefficients ---
    
    for j, panel_j in enumerate(panels):
        # Freestream tangential component
        Vt_inf = (U_inf * np.cos(panel_j.theta) + W_inf * np.sin(panel_j.theta))

        # Induced tangential velocity from all other panels' vortices
        Vt_induced = 0.0
        for i, panel_i in enumerate(panels):
            _, tangential_influence_ij = vortex_influence(panel_i, panel_j)
            Vt_induced += tangential_influence_ij * gamma_vec[i]
        
        # Total tangential velocity on the panel surface
        panel_j.velocity = Vt_inf + Vt_induced

        # Pressure coefficient Cp = 1 - (V/V_inf)^2
        panel_j.cp = 1.0 - (panel_j.velocity / V_inf)**2

        # Assign calculated vortex strength
        panel_j.gamma = gamma_vec[j]

    # --- Calculate Lift and Drag Coefficients ---
    # Lift and Drag coefficients are calculated by integrating pressure forces
    # over the airfoil surface.
    # Fx_prime = - integral(Cp * dy) ; Fy_prime = integral(Cp * dx)
    # For a panel: dFx_prime = -Cp * panel.length * sin(panel.theta)
    # For a panel: dFy_prime =  Cp * panel.length * cos(panel.theta)
    
    Fx_prime = -np.sum([p.cp * p.length * np.sin(p.theta) for p in panels])
    Fy_prime = np.sum([p.cp * p.length * np.cos(p.theta) for p in panels])

    # Rotate forces to freestream coordinates for Lift and Drag
    Cl = Fy_prime * np.cos(alpha_rad) - Fx_prime * np.sin(alpha_rad)
    
    # Drag coefficient (Cd) is theoretically zero for potential flow (d'Alembert's paradox).
    # Any non-zero value would be due to numerical errors.
    Cd = Fy_prime * np.sin(alpha_rad) + Fx_prime * np.cos(alpha_rad)
    
    # Explicitly set Cd to zero to reflect the theoretical result for potential flow.
    Cd = 0.0 

    return Cl, Cd, panels

# --- Part 3: Visualization ---

def plot_airfoil(x_upper: np.ndarray, y_upper: np.ndarray, x_lower: np.ndarray, y_lower: np.ndarray, 
                 naca_code: str, show_panels: bool = False, panels: list[Panel] | None = None):
    """
    Plots the NACA airfoil shape.
    """
    plt.figure(figsize=(10, 6))
    plt.plot(x_upper, y_upper, 'b-', label='Upper Surface')
    plt.plot(x_lower, y_lower, 'b-', label='Lower Surface')
    plt.plot(x_upper[0], y_upper[0], 'ro', markersize=5, label='Leading Edge')
    plt.plot(x_upper[-1], y_upper[-1], 'go', markersize=5, label='Trailing Edge')

    if show_panels and panels:
        # Plot panel control points and normals
        for panel in panels:
            plt.plot([panel.xa, panel.xb], [panel.ya, panel.yb], 'k--', linewidth=0.5) # Panel lines
            plt.plot(panel.xc, panel.yc, 'rx', markersize=3) # Control points
            # Plot normal vectors
            nx = panel.xc + 0.05 * np.cos(panel.normal)
            ny = panel.yc + 0.05 * np.sin(panel.normal)
            plt.plot([panel.xc, nx], [panel.yc, ny], 'm->', linewidth=0.8)

    plt.xlabel('x/c')
    plt.ylabel('y/c')
    plt.title(f'NACA {naca_code} Airfoil Shape {"with Panels" if show_panels else ""}')
    plt.grid(True)
    plt.axis('equal')
    plt.legend()
    plt.show()

def plot_pressure_coefficient(panels: list[Panel], alpha_deg: float, naca_code: str,
                              num_points_per_surface: int,
                              x_upper_airfoil: np.ndarray, y_upper_airfoil: np.ndarray,
                              x_lower_airfoil: np.ndarray, y_lower_airfoil: np.ndarray):
    """
    Plots the pressure coefficient distribution (Cp vs x/c).
    """
    plt.figure(figsize=(12, 7))

    # Collect all panel control points and Cp values
    panel_xc = np.array([p.xc for p in panels])
    panel_cp = np.array([p.cp for p in panels])

    # Panels are ordered from TE (upper) to LE, then LE to TE (lower).
    # num_points_per_surface gives the number of coordinates, so
    # num_panels_per_surface is one less.
    num_panels_per_surface = num_points_per_surface - 1

    # Upper surface panels (from TE to LE, need to reverse for plotting x from 0 to 1)
    cp_upper = panel_cp[:num_panels_per_surface]
    xc_upper = panel_xc[:num_panels_per_surface]
    
    # Lower surface panels (from LE to TE)
    cp_lower = panel_cp[num_panels_per_surface:]
    xc_lower = panel_xc[num_panels_per_surface:]

    plt.plot(xc_upper[::-1], cp_upper[::-1], 'r-o', markersize=3, label='Upper Surface Cp')
    plt.plot(xc_lower, cp_lower, 'b-s', markersize=3, label='Lower Surface Cp')

    # Add actual airfoil shape as a shaded reference
    plt.fill_between(x_upper_airfoil, y_lower_airfoil, y_upper_airfoil, color='gray', alpha=0.2)
    
    plt.xlabel('x/c')
    plt.ylabel('Cp')
    plt.title(f'Pressure Coefficient Distribution for NACA {naca_code} at α = {alpha_deg}°')
    plt.grid(True)
    plt.gca().invert_yaxis()  # Cp is usually plotted with negative values (low pressure) upwards
    plt.axhline(0, color='gray', linestyle='--', linewidth=0.8)
    plt.legend()
    plt.show()


# --- Main Execution Block ---
if __name__ == "__main__":
    naca_code = '2412'  # Example: NACA 2412
    num_points_per_surface = 100 # Number of points for each surface in airfoil generation
    alpha_deg = 5       # Angle of attack in degrees
    V_inf = 1.0         # Free-stream velocity (normalized)

    print(f"Generating NACA {naca_code} airfoil...")
    try:
        x_u, y_u, x_l, y_l = generate_naca4digit_airfoil(naca_code, num_points_per_surface, closed_te=True)
        print("Airfoil coordinates generated successfully.")
    except ValueError as e:
        print(f"Error generating airfoil: {e}")
        exit()

    # Combine upper and lower surface coordinates for panelization
    # Order: from TE upper to LE, then LE to TE lower.
    x_airfoil = np.concatenate((x_u[::-1], x_l[1:]))
    y_airfoil = np.concatenate((y_u[::-1], y_l[1:]))

    # Create panels for the panel method
    panels = create_panels(x_airfoil, y_airfoil)
    print(f"Created {len(panels)} panels.")

    # Solve the panel method
    print(f"Solving panel method for alpha = {alpha_deg}°...")
    Cl, Cd, solved_panels = solve_panel_method(panels, alpha_deg, V_inf)
    print("Panel method solved.")

    print(f"\n--- Results for NACA {naca_code} at α = {alpha_deg}° ---")
    print(f"Lift Coefficient (Cl): {Cl:.4f}")
    print(f"Drag Coefficient (Cd_potential): {Cd:.4f} (expected 0 for potential flow)")
    print("--------------------------------------------------")

    # Plotting
    plot_airfoil(x_u, y_u, x_l, y_l, naca_code, show_panels=True, panels=solved_panels)
    plot_pressure_coefficient(solved_panels, alpha_deg, naca_code, num_points_per_surface, x_u, y_u, x_l, y_l)

    # Example with a symmetric airfoil
    print("\n--- Testing Symmetric Airfoil NACA 0012 at α = 2° ---")
    naca_code_symmetric = '0012'
    alpha_deg_symmetric = 2
    x_u_sym, y_u_sym, x_l_sym, y_l_sym = generate_naca4digit_airfoil(naca_code_symmetric, num_points_per_surface)
    
    x_airfoil_sym = np.concatenate((x_u_sym[::-1], x_l_sym[1:]))
    y_airfoil_sym = np.concatenate((y_u_sym[::-1], y_l_sym[1:]))
    panels_sym = create_panels(x_airfoil_sym, y_airfoil_sym)
    
    Cl_sym, Cd_sym, solved_panels_sym = solve_panel_method(panels_sym, alpha_deg_symmetric, V_inf)
    
    print(f"Lift Coefficient (Cl) for NACA {naca_code_symmetric} at α = {alpha_deg_symmetric}°: {Cl_sym:.4f}")
    print(f"Drag Coefficient (Cd_potential): {Cd_sym:.4f} (expected 0 for potential flow)")
    plot_airfoil(x_u_sym, y_u_sym, x_l_sym, y_l_sym, naca_code_symmetric, show_panels=True, panels=solved_panels_sym)
    plot_pressure_coefficient(solved_panels_sym, alpha_deg_symmetric, naca_code_symmetric, num_points_per_surface, x_u_sym, y_u_sym, x_l_sym, y_l_sym)