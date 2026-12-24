import numpy as np
import matplotlib.pyplot as plt
from matplotlib import colors as mcolors
from matplotlib import patches

# Physical Constants
c0 = 299792458.0  # Speed of light in vacuum (m/s)
mu0 = 4 * np.pi * 1e-7  # Permeability of vacuum (H/m)
eps0 = 1 / (mu0 * c0**2)  # Permittivity of vacuum (F/m)

# Simulation Parameters
Nx, Ny = 350, 250
dx = dy = 5e-3  # Spatial step (m) - 5 mm

# Time step calculation for CFL stability
# For 2D TMz, dt <= 1 / (c * sqrt(1/dx^2 + 1/dy^2))
# To ensure stability, Courant number C = c * dt * sqrt(1/dx^2 + 1/dy^2) <= 1
courant_factor = 0.95 / np.sqrt(2) # Factor for 2D, slightly less than 1/sqrt(2)
dt = courant_factor * dx / c0      # Temporal step (s)

Nt = 1500  # Number of time steps for the simulation

# Metamaterial Slab Definition
eps_r_vac = 1.0
mu_r_vac = 1.0

# Negative refractive index material parameters
# For negative n, both eps_r and mu_r must be negative.
# n = -sqrt(eps_r * mu_r)
eps_r_meta = -1.5
mu_r_meta = -1.5

# Slab geometry
slab_x_start_idx = Nx // 2       # Starting x-index of the slab
slab_width_cells = 30            # Slab thickness in cells
slab_x_end_idx = slab_x_start_idx + slab_width_cells

# Initialize material arrays
eps_r = np.full((Nx, Ny), eps_r_vac, dtype=np.float64)
mu_r = np.full((Nx, Ny), mu_r_vac, dtype=np.float64)

# Apply metamaterial properties to the slab region
eps_r[slab_x_start_idx:slab_x_end_idx, :] = eps_r_meta
mu_r[slab_x_start_idx:slab_x_end_idx, :] = mu_r_meta

# PML (Perfectly Matched Layer) Parameters
PML_cells = 15  # Number of PML cells on each boundary

# Define sigma_max_target_val for a quadratic PML profile.
# This value determines the maximum conductivity at the outer edge of the PML.
# The original code's scaling factor is retained for consistency,
# ensuring the profile correctly reaches this maximum at the boundary.
sigma_max_target_val = 5.0 * (courant_factor / dt) 

# Create 1D PML conductivity profiles (quadratic profile for smoother absorption)
# The profile scales from 0 at the start of PML to sigma_max_target_val at the outer edge.
# (x_PML_cells + 0.5) / PML_cells ensures the profile ramps up to max at the boundary.
x_PML_cells = np.arange(PML_cells)
sigma_profile_base = sigma_max_target_val * ((x_PML_cells + 0.5) / PML_cells)**2

# Sigma_e (for Ez update, defined at Ez grid points (i, j))
# These profiles span the full grid in x and y
sigma_x_e = np.zeros(Nx)
sigma_y_e = np.zeros(Ny)

# Apply PML profiles to the boundaries
sigma_x_e[:PML_cells] = sigma_profile_base[::-1] # Left PML
sigma_x_e[Nx - PML_cells:] = sigma_profile_base  # Right PML
sigma_y_e[:PML_cells] = sigma_profile_base[::-1] # Bottom PML
sigma_y_e[Ny - PML_cells:] = sigma_profile_base  # Top PML

# Sigma_h (for Hx, Hy updates) - Staggered grid consideration for sigma
# For Hx (updates based on dy), sigma is conceptually at (i, j+0.5).
# For Hy (updates based on dx), sigma is conceptually at (i+0.5, j).
# We approximate these by averaging sigma_e values at adjacent Ez grid points.
sigma_x_h_avg = (sigma_x_e[:-1] + sigma_x_e[1:]) / 2 # For Hy, averaged over x-direction
sigma_y_h_avg = (sigma_y_e[:-1] + sigma_y_e[1:]) / 2 # For Hx, averaged over y-direction

# FDTD Field Arrays Initialization
Ez = np.zeros((Nx, Ny), dtype=np.float64)
Hx = np.zeros((Nx, Ny), dtype=np.float64) # Stored as Nx by Ny for convenient slicing; Hx exists at Nx x (Ny-1) locations.
Hy = np.zeros((Nx, Ny), dtype=np.float64) # Stored as Nx by Ny for convenient slicing; Hy exists at (Nx-1) x Ny locations.

# Pre-calculate Update Coefficients (with PML terms)
# Vectorized calculation for significant performance improvement.

# Coefficients for Ez update (E-field at (i,j))
# sigma_e_eff for Ez depends on both x and y PML regions it sits in, combined using broadcasting.
sigma_e_eff = sigma_x_e[:, np.newaxis] + sigma_y_e[np.newaxis, :]
denom_ez = (1 + sigma_e_eff * dt / (2 * eps0 * eps_r))
C_ez_a = (1 - sigma_e_eff * dt / (2 * eps0 * eps_r)) / denom_ez
C_ez_b_x = (dt / (eps0 * eps_r * dx)) / denom_ez # Factor for Hy derivative term (x-derivative)
C_ez_b_y = (dt / (eps0 * eps_r * dy)) / denom_ez # Factor for Hx derivative term (y-derivative)

# Coefficients for Hx update (H-field at (i, j+1/2))
# sigma_h_eff_hx is based on sigma_y_h_avg (for y-direction PML effect on Hx)
# mu_r_hx is averaged across cells to approximate value at Hx location (i, j+0.5)
sigma_h_eff_hx = sigma_y_h_avg[np.newaxis, :] # Shape (1, Ny-1) for broadcasting
mu_r_hx = (mu_r[:, :-1] + mu_r[:, 1:]) / 2 # Shape (Nx, Ny-1)
denom_hx = (1 + sigma_h_eff_hx * dt / (2 * mu0 * mu_r_hx))
C_hx_a = (1 - sigma_h_eff_hx * dt / (2 * mu0 * mu_r_hx)) / denom_hx
C_hx_b = (dt / (mu0 * mu_r_hx * dy)) / denom_hx

# Coefficients for Hy update (H-field at (i+1/2, j))
# sigma_h_eff_hy is based on sigma_x_h_avg (for x-direction PML effect on Hy)
# mu_r_hy is averaged across cells to approximate value at Hy location (i+0.5, j)
sigma_h_eff_hy = sigma_x_h_avg[:, np.newaxis] # Shape (Nx-1, 1) for broadcasting
mu_r_hy = (mu_r[:-1, :] + mu_r[1:, :]) / 2 # Shape (Nx-1, Ny)
denom_hy = (1 + sigma_h_eff_hy * dt / (2 * mu0 * mu_r_hy))
C_hy_a = (1 - sigma_h_eff_hy * dt / (2 * mu0 * mu_r_hy)) / denom_hy
C_hy_b = (dt / (mu0 * mu_r_hy * dx)) / denom_hy

# Source Definition (Tilted Gaussian Plane Wave)
f0 = 5e9  # Center frequency (5 GHz)
lambda0 = c0 / f0 # Wavelength in vacuum
t0 = 6 / f0  # Time offset for pulse center
sigma_t = t0 / 6  # Pulse width

# Incident angle (from the normal to the source plane, e.g., x-axis)
theta_inc_deg = 30  # Angle in degrees
theta_inc_rad = np.deg2rad(theta_inc_deg)

# Source location: A line source on the left side of the grid.
# Placed a few cells inside the computational domain, outside the left PML.
src_x_idx = PML_cells + 5

# To create a tilted plane wave, we introduce a phase shift along the y-axis
# k_y = k * sin(theta_inc) where k = 2*pi*f0/c0
k_y_src = (2 * np.pi * f0 / c0) * np.sin(theta_inc_rad)

def gaussian_pulse_time(t: float, t_offset: float, sigma_t_val: float, f_center: float) -> float:
    """Gaussian pulse modulated by a sine wave."""
    return np.exp(-((t - t_offset) / sigma_t_val)**2) * np.sin(2 * np.pi * f_center * t)

# Visualization Setup
plt.ion() # Turn on interactive mode for live plotting
fig, ax = plt.subplots(figsize=(10, 6))

# Use a divergent colormap for Ez field
cmap = 'RdBu'
norm = mcolors.Normalize(vmin=-0.5, vmax=0.5) # Fixed color scale
img = ax.imshow(Ez.T, cmap=cmap, origin='lower', norm=norm,
                extent=[0, Nx*dx, 0, Ny*dy]) # Set actual spatial extent

ax.set_title(f"FDTD Metamaterial Simulation (t=0ns)")
ax.set_xlabel("x (m)")
ax.set_ylabel("y (m)")
colorbar = fig.colorbar(img)
colorbar.set_label("Ez Field Amplitude (V/m)")

# Add slab boundaries to the plot
slab_rect = patches.Rectangle((slab_x_start_idx * dx, 0),
                              slab_width_cells * dx, Ny * dy,
                              linewidth=1, edgecolor='gray', facecolor='none', linestyle='--', label='Metamaterial Slab')
ax.add_patch(slab_rect)

# Add PML boundaries to the plot
pml_rects = [
    patches.Rectangle((0, 0), PML_cells * dx, Ny * dy, linewidth=0, edgecolor='none', facecolor='lightgray', alpha=0.3), # Left
    patches.Rectangle(((Nx - PML_cells) * dx, 0), PML_cells * dx, Ny * dy, linewidth=0, edgecolor='none', facecolor='lightgray', alpha=0.3), # Right
    patches.Rectangle((PML_cells * dx, 0), (Nx - 2 * PML_cells) * dx, PML_cells * dy, linewidth=0, edgecolor='none', facecolor='lightgray', alpha=0.3), # Bottom
    patches.Rectangle((PML_cells * dx, (Ny - PML_cells) * dy), (Nx - 2 * PML_cells) * dx, PML_cells * dy, linewidth=0, edgecolor='none', facecolor='lightgray', alpha=0.3), # Top
]
for pml_r in pml_rects:
    ax.add_patch(pml_r)

ax.legend(handles=[slab_rect], loc='upper right')
plt.tight_layout()

print("Simulation Setup:")
print(f"  Grid: {Nx}x{Ny} cells, dx={dx*1e3:.1f}mm, dt={dt*1e12:.1f}ps")
print(f"  PML: {PML_cells} cells thick")
print(f"  Metamaterial slab: x={slab_x_start_idx*dx:.2f}m to {slab_x_end_idx*dx:.2f}m, thickness {slab_width_cells*dx:.2f}m")
print(f"    eps_r={eps_r_meta}, mu_r={mu_r_meta} (n_eff = {-np.sqrt(eps_r_meta*mu_r_meta):.2f})")
print(f"  Source: f0={f0*1e-9:.1f} GHz, incident angle={theta_inc_deg}°")
# A spatial step of 5mm for 5GHz (lambda ~ 6cm) provides ~12 cells/wavelength.
# For metamaterial simulations, 20-30 cells/wavelength might be desired for higher accuracy.

# Main FDTD Time-Stepping Loop
for t_step in range(Nt):
    time = t_step * dt

    # Update H fields (magnetic field components)
    # Hx update (uses Ez in y-direction derivative)
    # Hx[i, j+1/2] updated using Ez[i, j+1] and Ez[i, j]
    Hx[:, :-1] = C_hx_a * Hx[:, :-1] + C_hx_b * (Ez[:, 1:] - Ez[:, :-1])

    # Hy update (uses Ez in x-direction derivative)
    # Hy[i+1/2, j] updated using Ez[i+1, j] and Ez[i, j]
    # Note the minus sign for Hy derivative due to Maxwell's equations (curl E = -dB/dt)
    Hy[:-1, :] = C_hy_a * Hy[:-1, :] - C_hy_b * (Ez[1:, :] - Ez[:-1, :])

    # Apply Source for Ez (Vectorized)
    # We apply the source as a "soft source" directly on Ez.
    # The phase term `k_y_src * (j * dy)` creates the angle for the tilted wave.
    # The source is active for a specific duration (determined by Gaussian pulse width).
    source_amplitude = gaussian_pulse_time(time, t0, sigma_t, f0)
    
    # Vectorized source application for the y-range outside PML
    y_source_indices = np.arange(PML_cells, Ny - PML_cells)
    Ez[src_x_idx, y_source_indices] += source_amplitude * np.cos(k_y_src * (y_source_indices * dy))
    
    # NOTE: This "soft source" injection method (+=) will inherently cause reflections
    # from the source plane and diffraction from its vertical edges.
    # For more accurate plane wave injection without numerical artifacts, a Total-Field/Scattered-Field
    # (TF/SF) boundary condition is highly recommended for future improvements.

    # Update E field (electric field component Ez)
    # Ez[i, j] update (uses Hx and Hy derivatives)
    # Ez[i, j] updated using Hy[i,j] and Hy[i-1,j] (for x-derivative)
    # Ez[i, j] updated using Hx[i,j] and Hx[i,j-1] (for y-derivative)
    Ez[1:-1, 1:-1] = C_ez_a[1:-1, 1:-1] * Ez[1:-1, 1:-1] + \
                     C_ez_b_x[1:-1, 1:-1] * (Hy[1:-1, 1:-1] - Hy[:-2, 1:-1]) - \
                     C_ez_b_y[1:-1, 1:-1] * (Hx[1:-1, 1:-1] - Hx[1:-1, :-2])

    # Visualization Update
    if t_step % 10 == 0: # Update plot every N steps for performance
        img.set_data(Ez.T)
        ax.set_title(f"FDTD Metamaterial Simulation (t={time*1e9:.2f} ns, Step {t_step}/{Nt})")
        plt.draw()
        plt.pause(0.01) # Small pause to allow plot to render and for user to see

plt.ioff() # Turn off interactive mode
plt.show()

print("Simulation finished.")