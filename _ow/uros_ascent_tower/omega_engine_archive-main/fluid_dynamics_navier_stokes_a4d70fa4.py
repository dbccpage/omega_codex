"""
--- yaml
title: fluid_dynamics_navier_stokes_a4d70fa4
file_name: fluid_dynamics_navier_stokes_a4d70fa4.py
file_location: ~/anomalon/anomalon_kernel/application/engines/hardened_lambdas/fluid_dynamics_navier_stokes_a4d70fa4.py
status: Goo
invariance_level: Tier 0
logic_system: Subobject Classifier (Omega)
substrate: Python
---
"""

import numpy as np
import matplotlib.pyplot as plt
from matplotlib import cm
import time
from typing import Tuple

def solve_lid_driven_cavity(N_grid: int, Re: float, U_lid: float = 1.0, L: float = 1.0,
                            max_overall_iterations: int = 50000, tolerance: float = 1e-5,
                            psi_sor_iterations: int = 50, omega_sor_iterations: int = 50,
                            psi_relax_factor: float = 1.7, omega_relax_factor: float = 1.3) -> Tuple[np.ndarray, np.ndarray, np.ndarray, np.ndarray]:
    """
    Solves 2D lid-driven cavity flow using stream function-vorticity formulation
    with Finite Differences and SOR iteration for steady-state.

    Args:
        N_grid (int): Number of grid intervals in x and y directions.
                      Total grid points will be (N_grid+1) x (N_grid+1).
        Re (float): Reynolds number.
        U_lid (float): Velocity of the top lid. Defaults to 1.0.
        L (float): Length of the cavity side. Defaults to 1.0.
        max_overall_iterations (int): Maximum number of outer iterations for convergence.
        tolerance (float): Relative change tolerance for convergence.
        psi_sor_iterations (int): Number of inner SOR iterations for stream function.
        omega_sor_iterations (int): Number of inner SOR iterations for vorticity.
        psi_relax_factor (float): Relaxation factor for stream function SOR (1.0 to 2.0).
        omega_relax_factor (float): Relaxation factor for vorticity SOR (1.0 to 2.0).

    Returns:
        tuple: (psi, omega, u, v) numpy arrays representing the converged fields.
    """

    h = L / N_grid

    psi = np.zeros((N_grid + 1, N_grid + 1))
    omega = np.zeros((N_grid + 1, N_grid + 1))

    # Initialize previous iteration's values for convergence check
    psi_old = np.copy(psi)
    omega_old = np.copy(omega)

    print(f"\n--- Starting simulation for Re = {Re}, N_grid = {N_grid} ---")
    start_time = time.time()

    # Main iteration loop
    for overall_iter in range(max_overall_iterations):
        # 1. Solve Stream Function Equation (Poisson: nabla^2 psi = -omega) using SOR
        for _ in range(psi_sor_iterations):
            for i in range(1, N_grid):
                for j in range(1, N_grid):
                    # Discretized Poisson equation: psi_new = 0.25 * (psi_neighbors + h^2 * omega)
                    # Apply SOR relaxation
                    psi[i, j] = (1 - psi_relax_factor) * psi[i, j] + \
                                psi_relax_factor * 0.25 * (
                                    psi[i+1, j] + psi[i-1, j] +
                                    psi[i, j+1] + psi[i, j-1] +
                                    h**2 * omega[i, j]
                                )
            # Stream Function Boundary Conditions: psi = 0 on all walls
            # (Implicitly handled as psi is initialized to zero and only interior updated.
            # Boundary values remain 0.)

        # 2. Update Vorticity Boundary Conditions (Using 3-point approximation)
        # Top wall (moving lid, U_lid=1)
        omega[1:N_grid, N_grid] = -2 * psi[1:N_grid, N_grid-1] / (h**2) - 2 * U_lid / h
        # Bottom wall (stationary, u=0)
        omega[1:N_grid, 0] = -2 * psi[1:N_grid, 1] / (h**2)
        # Left wall (stationary, u=0)
        omega[0, 1:N_grid] = -2 * psi[1, 1:N_grid] / (h**2)
        # Right wall (stationary, u=0)
        omega[N_grid, 1:N_grid] = -2 * psi[N_grid-1, 1:N_grid] / (h**2)

        # Handle vorticity corners explicitly for consistency with wall BCs
        omega[0, 0] = -2 * (psi[1, 0] + psi[0, 1]) / (h**2)                     # Bottom-Left (stationary)
        omega[N_grid, 0] = -2 * (psi[N_grid-1, 0] + psi[N_grid, 1]) / (h**2)   # Bottom-Right (stationary)
        omega[0, N_grid] = -2 * (psi[1, N_grid] + psi[0, N_grid-1]) / (h**2) - 2 * U_lid / h # Top-Left (moving lid)
        omega[N_grid, N_grid] = -2 * (psi[N_grid-1, N_grid] + psi[N_grid, N_grid-1]) / (h**2) - 2 * U_lid / h # Top-Right (moving lid)

        # 3. Solve Vorticity Transport Equation (Convection-Diffusion)
        #    Calculate u, v from updated psi first, then iterate omega
        u = np.zeros((N_grid + 1, N_grid + 1))
        v = np.zeros((N_grid + 1, N_grid + 1))

        # Calculate interior velocities u and v from current psi
        for i in range(1, N_grid):
            for j in range(1, N_grid):
                u[i, j] = (psi[i, j+1] - psi[i, j-1]) / (2 * h) # u = d(psi)/dy
                v[i, j] = -(psi[i+1, j] - psi[i-1, j]) / (2 * h) # v = -d(psi)/dx

        # Apply physical velocity boundary conditions for plotting/consistency
        # No-slip (u=0, v=0) on bottom, left, right walls are implicitly handled by initialization to zeros
        # Top wall (moving lid): u=U_lid, v=0
        u[:, N_grid] = U_lid # Entire top row for u-velocity
        v[:, N_grid] = 0.0   # Entire top row for v-velocity (already zero, but explicit for clarity)
        # Note: Corner velocities are also covered by these slice assignments.
        # e.g., u[0,N_grid] = U_lid, u[N_grid,N_grid] = U_lid.

        # Inner SOR iterations for vorticity
        for _ in range(omega_sor_iterations):
            for i in range(1, N_grid):
                for j in range(1, N_grid):
                    # Define coefficients for the discretized vorticity equation (UDS for convection, CDS for diffusion)
                    # From: (1/Re) * nabla^2(omega) = u * d(omega)/dx + v * d(omega)/dy

                    u_ij = u[i, j]
                    v_ij = v[i, j]

                    # Upwind coefficients for convection terms
                    u_plus = max(0, u_ij)
                    u_minus = min(0, u_ij)
                    v_plus = max(0, v_ij)
                    v_minus = min(0, v_ij)

                    # Diffusion term coefficient
                    D_h2 = 1.0 / (Re * h**2)

                    # Coefficients for neighbors in the discretized equation A_P * omega_ij = sum(A_N * omega_N)
                    A_E = D_h2 - u_minus / (2 * h)
                    A_W = D_h2 + u_plus / (2 * h)
                    A_N = D_h2 - v_minus / (2 * h)
                    A_S = D_h2 + v_plus / (2 * h)

                    # Central coefficient A_P
                    A_P = A_E + A_W + A_N + A_S + (u_plus - u_minus) / h + (v_plus - v_minus) / h

                    # SOR iteration for omega_ij
                    omega[i, j] = (1 - omega_relax_factor) * omega[i, j] + \
                                  omega_relax_factor * (
                                      A_E * omega[i+1, j] + A_W * omega[i-1, j] +
                                      A_N * omega[i, j+1] + A_S * omega[i, j-1]
                                  ) / A_P

        # Check for convergence against the previous iteration
        psi_norm_old = np.max(np.abs(psi_old))
        omega_norm_old = np.max(np.abs(omega_old))

        diff_psi = np.max(np.abs(psi - psi_old))
        diff_omega = np.max(np.abs(omega - omega_old))

        # Robust convergence criteria combining relative and absolute tolerance
        converged_psi = diff_psi < (tolerance * psi_norm_old + 1e-10)
        converged_omega = diff_omega < (tolerance * omega_norm_old + 1e-10)

        if overall_iter % 1000 == 0:
            print(f"  Iteration {overall_iter}: Max |psi_change| = {diff_psi:.2e}, Max |omega_change| = {diff_omega:.2e}")

        if converged_psi and converged_omega:
            end_time = time.time()
            print(f"Converged at iteration {overall_iter} in {end_time - start_time:.2f} seconds.")
            break
        
        # Update old values for next iteration's convergence check
        psi_old = np.copy(psi)
        omega_old = np.copy(omega)
    else:
        end_time = time.time()
        print(f"Maximum iterations ({max_overall_iterations}) reached. Did not converge fully.")
        print(f"Final Max |psi_change| = {diff_psi:.2e}, Max |omega_change| = {diff_omega:.2e}")
        print(f"Simulation finished in {end_time - start_time:.2f} seconds.")

    return psi, omega, u, v


def plot_results(N_grid: int, L: float, Re: float, psi: np.ndarray, omega: np.ndarray, u: np.ndarray, v: np.ndarray):
    """
    Plots stream function, vorticity, and velocity field.
    """
    x = np.linspace(0, L, N_grid + 1)
    y = np.linspace(0, L, N_grid + 1)
    X, Y = np.meshgrid(x, y)

    fig, axes = plt.subplots(1, 3, figsize=(20, 6))
    fig.suptitle(f'Lid-Driven Cavity Flow (Re = {Re}, N = {N_grid})', fontsize=16)

    # Plot Stream Function
    ax0 = axes[0]
    contour_levels_psi = 20
    im0 = ax0.contourf(X, Y, psi, levels=contour_levels_psi, cmap=cm.viridis)
    fig.colorbar(im0, ax=ax0, format='%.2e')
    ax0.set_title('Stream Function ($\psi$)')
    ax0.set_xlabel('X')
    ax0.set_ylabel('Y')
    ax0.set_aspect('equal', adjustable='box')

    # Plot Vorticity
    ax1 = axes[1]
    contour_levels_omega = 20
    im1 = ax1.contourf(X, Y, omega, levels=contour_levels_omega, cmap=cm.inferno)
    fig.colorbar(im1, ax=ax1)
    ax1.set_title('Vorticity ($\omega$)')
    ax1.set_xlabel('X')
    ax1.set_ylabel('Y')
    ax1.set_aspect('equal', adjustable='box')

    # Plot Velocity Field (Streamlines)
    ax2 = axes[2]
    ax2.streamplot(X, Y, u, v, color='k', density=1.5, linewidth=0.8)
    ax2.set_title('Velocity Field')
    ax2.set_xlabel('X')
    ax2.set_ylabel('Y')
    ax2.set_aspect('equal', adjustable='box')

    plt.tight_layout(rect=[0, 0.03, 1, 0.95])
    plt.show()

if __name__ == "__main__":
    # Parameters
    N_grid_val = 40  # Number of grid intervals (e.g., 40 for 41x41 grid points)
    Reynolds_numbers = [100, 400, 1000]

    for Re_val in Reynolds_numbers:
        # Solve the flow
        psi_final, omega_final, u_final, v_final = solve_lid_driven_cavity(
            N_grid=N_grid_val,
            Re=Re_val,
            max_overall_iterations=100000, # Increased max iterations for potentially slower convergence at higher Re
            tolerance=5e-6, # Stricter tolerance for better accuracy
            psi_sor_iterations=100,
            omega_sor_iterations=100,
            psi_relax_factor=1.7,
            omega_relax_factor=1.3
        )

        # Plot the results
        plot_results(N_grid_val, 1.0, Re_val, psi_final, omega_final, u_final, v_final)