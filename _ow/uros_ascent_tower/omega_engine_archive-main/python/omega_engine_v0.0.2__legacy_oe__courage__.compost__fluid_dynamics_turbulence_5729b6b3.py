import matplotlib.pyplot as plt
import numpy as np
import scipy.fft as sfft
from tqdm import tqdm  # For progress bar

# --- 1. Simulation Parameters ---
# Grid resolution (N x N)
N = 256 # Higher N provides better resolution and wider inertial range, but increases computation time significantly.
L = 2 * np.pi       # Length of the periodic box (e.g., 2*pi for convenience with k-space)
dt = 5e-3           # Time step (choose small enough for stability with RK4)
                    # For spectral methods, dt typically needs to satisfy CFL conditions
                    # for advection and viscous stability conditions. This dt might
                    # require tuning for larger N or smaller nu.
t_end = 50.0        # Total simulation time
nu = 1e-3           # Kinematic viscosity (molecular viscosity)

# Forcing parameters: To sustain turbulence, we inject energy at low wavenumbers.
# In 2D, this typically drives an inverse energy cascade.
force_magnitude = 0.1 # Magnitude of the forcing term
force_min_k = 1       # Smallest integer wavenumber for forcing
force_max_k = 3       # Largest integer wavenumber for forcing
# Forcing in a band [force_min_k, force_max_k] encourages an inverse energy cascade
# to lower k, and a forward enstrophy cascade to higher k.

# Diagnostics frequency
save_interval = 0.5 # Save data (total energy/enstrophy) every X seconds of simulation time
plot_interval = 5.0 # Plot spectra and field snapshots every X seconds of simulation time
energy_spectra_data = [] # List to store (k_bins, E(k), Z(k), time) tuples for analysis
time_points_history = [] # List to store time points when data is saved (for time series plots)

# --- 2. Grid and Wavenumber Setup ---
# Spatial grid
x = np.linspace(0, L, N, endpoint=False) # N points from 0 to L (exclusive of L)
y = np.linspace(0, L, N, endpoint=False)
X, Y = np.meshgrid(x, y)
dx = L/N # Grid spacing in both x and y

# Wavenumber grid
# sfft.fftfreq(N, d=dx) returns array of sample frequencies, where d is sample spacing.
# Frequencies are in cycles/unit. We need angular wavenumbers (rad/unit), so multiply by 2*pi.
k_vec = sfft.fftfreq(N, d=dx) * 2 * np.pi

# Define kx and ky for 2D wavenumber grid
kx, ky = np.meshgrid(k_vec, k_vec)

# Squared wavenumber magnitude K^2 = kx^2 + ky^2
K_squared = kx**2 + ky**2

# Handle the zero wavenumber mode (k=0).
# For K_squared, setting [0,0] to a non-zero value (e.g., 1.0) prevents division by zero
# later when calculating 1/K_squared, as the k=0 mode represents the mean flow
# which is typically conserved or removed.
K_squared[0, 0] = 1.0 # Avoid division by zero for k=0 mode

# Reciprocal of K_squared for convenience (e.g., in solving Poisson equations)
K_inv_squared = 1.0 / K_squared
# For the k=0 mode, K_inv_squared[0,0] is typically set to 0. This ensures that
# the mean of the stream function (which corresponds to mean velocity) is zero,
# consistent with a periodic box and no net flow.
K_inv_squared[0, 0] = 0.0 # Ensures zero mean for stream function

# --- 3. Initial Conditions ---
# Initialize vorticity (omega) in real space
omega = np.random.randn(N, N) * 0.1 # Small random perturbation

# Set the mean to zero (physical requirement for periodic box and no net flow)
omega -= np.mean(omega)

# Transform to spectral space
omega_hat = sfft.fft2(omega)

# --- 4. Forcing Term (in spectral space) ---
# Create a mask for the forcing wavenumbers
force_mask = (np.sqrt(K_squared) >= force_min_k) & (np.sqrt(K_squared) < force_max_k)
# Initialize forcing term to zero
F_hat = np.zeros_like(omega_hat)

def apply_forcing(t):
    # Time-dependent sinusoidal forcing for continuous energy injection
    # This provides a broad-band forcing in the specified wavenumber range.
    # The phase can be randomized for a more turbulent-like forcing.
    # For simplicity, a fixed pattern or slowly varying pattern is often used.
    # Here, we just pick a constant random forcing in the specified band.
    global F_hat # Modify the global forcing term if needed
    if t == 0 or t % 1.0 < dt: # Regenerate forcing periodically or at t=0
        random_phases = np.exp(1j * 2 * np.pi * np.random.rand(N,N))
        F_hat_real = np.zeros_like(omega_hat, dtype=complex)
        F_hat_real[force_mask] = force_magnitude * random_phases[force_mask]
        F_hat = F_hat_real # The forcing term is time-independent in this implementation.
                           # If time-dependent, regenerate inside this function based on 't'.
                           # For simplicity, we define it once and use it.
                           # This function call only needs to happen once if forcing is static.

# Call once to initialize the forcing. If forcing needs to change with time, call within time loop.
apply_forcing(0)


# --- 5. Helper Functions ---

def get_stream_function_hat(omega_hat):
    """Calculates stream function (psi_hat) from vorticity (omega_hat) in spectral space."""
    # Poisson equation: Laplacian(psi) = -omega
    # In spectral space: -K_squared * psi_hat = -omega_hat
    # So: psi_hat = omega_hat / K_squared (with K_squared[0,0] handled)
    return omega_hat * K_inv_squared

def get_velocity_hat(psi_hat):
    """Calculates velocity components (u_hat, v_hat) from stream function (psi_hat)."""
    # u = -d(psi)/dy, v = d(psi)/dx
    # In spectral space:
    # u_hat = -1j * ky * psi_hat
    # v_hat = 1j * kx * psi_hat
    u_hat = -1j * ky * psi_hat
    v_hat = 1j * kx * psi_hat
    return u_hat, v_hat

def calculate_nonlinear_term(omega_hat):
    """Calculates the nonlinear advection term (J(psi, omega)) in spectral space."""
    psi_hat = get_stream_function_hat(omega_hat)
    u_hat, v_hat = get_velocity_hat(psi_hat)

    # Transform back to real space for products
    u = sfft.ifft2(u_hat).real
    v = sfft.ifft2(v_hat).real
    omega = sfft.ifft2(omega_hat).real

    # Calculate advection terms in real space
    d_omega_dx = sfft.ifft2(1j * kx * omega_hat).real
    d_omega_dy = sfft.ifft2(1j * ky * omega_hat).real

    # J(psi, omega) = d(psi)/dx * d(omega)/dy - d(psi)/dy * d(omega)/dx
    #                 = v * d(omega)/dx - u * d(omega)/dy
    J_psi_omega_real = v * d_omega_dx - u * d_omega_dy

    # Transform back to spectral space
    return sfft.fft2(J_psi_omega_real)

def rk4_step(omega_hat, t, dt_step):
    """Performs one RK4 time step for omega_hat."""

    # Function to calculate d(omega_hat)/dt = -J(psi,omega) - nu*K^2*omega_hat + F_hat
    def rhs(current_omega_hat):
        nonlinear_term = calculate_nonlinear_term(current_omega_hat)
        viscous_term = -nu * K_squared * current_omega_hat
        # Forcing is assumed to be constant or slowly varying and defined globally F_hat
        return -nonlinear_term + viscous_term + F_hat

    k1 = dt_step * rhs(omega_hat)
    k2 = dt_step * rhs(omega_hat + k1 / 2)
    k3 = dt_step * rhs(omega_hat + k2 / 2)
    k4 = dt_step * rhs(omega_hat + k3)

    return omega_hat + (k1 + 2*k2 + 2*k3 + k4) / 6

def calculate_energy_spectrum(omega_hat):
    """Calculates the 2D energy spectrum E(k) and enstrophy spectrum Z(k)."""
    psi_hat = get_stream_function_hat(omega_hat)

    # Energy density in spectral space: E_hat(k) = 0.5 * |u_hat|^2 + 0.5 * |v_hat|^2
    # In terms of stream function: E_hat(k) = 0.5 * K^2 * |psi_hat|^2
    # Enstrophy density in spectral space: Z_hat(k) = 0.5 * |omega_hat|^2
    # Also Z_hat(k) = 0.5 * K^4 * |psi_hat|^2

    # The actual energy/enstrophy contribution is for K_squared, not K.
    # E(k) = sum_{k-0.5 < |K| < k+0.5} (1/2) * (K_squared * |psi_hat|^2) / (N^2 * N^2) * (normalization factor)
    # The factor (1/(N*N)) is needed because sfft.fft2 output is scaled by N*N.
    # The 0.5 factor is because |psi_hat|^2 corresponds to 0.5 * |u_hat|^2 + 0.5 * |v_hat|^2 already.

    k_abs = np.sqrt(K_squared)
    # Define wavenumber bins (integer values)
    max_k = int(N / 2) # Nyquist frequency
    k_bins = np.arange(1, max_k + 1) # Start from 1, exclude k=0

    energy_spectrum = np.zeros(len(k_bins))
    enstrophy_spectrum = np.zeros(len(k_bins))

    # Calculate magnitude squared of psi_hat and omega_hat
    abs_psi_hat_sq = np.abs(psi_hat)**2
    abs_omega_hat_sq = np.abs(omega_hat)**2

    for i, k_val in enumerate(k_bins):
        # Find all wavenumbers falling into this bin (annulus in k-space)
        mask = (k_abs >= k_val - 0.5) & (k_abs < k_val + 0.5)

        # Sum energy/enstrophy contributions in this bin
        # The 1/(N*N) factor comes from the scaling convention of numpy's fft
        # ifft2(fft2(f)) == N*N*f. So |f_hat|^2 / (N*N) gives physical units.
        # But for energy, we have 1/2 * (|u_hat|^2 + |v_hat|^2) which for spectral is 1/2 * K^2 * |psi_hat|^2
        # So sum( 0.5 * K_squared * |psi_hat|^2 ) / (N*N) is the energy in the bin.
        # Divide by L^2 later if we want energy per unit area.
        # Energy density is 0.5 * (u^2 + v^2) in real space.
        # Total energy = integral (0.5 * (u^2 + v^2)) dx dy.
        # In spectral space, this is sum_{k} 0.5 * (K_squared * |psi_hat(k)|^2) / (N^2).
        # We want E(k) such that sum E(k) dk = Total Energy.
        # E(k) is often defined such that E(k) dk = Energy in shell.
        # So E(k) = (1/2) * (sum_{k in shell} K_squared * |psi_hat(k)|^2 / N^2) / (delta_k)
        # Here delta_k = 1 for integer shells.

        energy_in_shell = 0.5 * np.sum(K_squared[mask] * abs_psi_hat_sq[mask]) / (N*N) # Factor 1/(N*N)
        enstrophy_in_shell = 0.5 * np.sum(abs_omega_hat_sq[mask]) / (N*N)

        # To get the conventional E(k) spectrum (energy per unit wavenumber shell)
        # we need to normalize by the "volume" of the shell.
        # For a 2D grid, this is 2*pi*k_val, but here we sum per integer shell.
        # The factor 1/L^2 is for energy density (energy per unit area)
        # E(k) is usually defined as energy per unit wavenumber.
        # So sum_k E(k) = Total Energy / L^2
        # For 2D, if we integrate over an annulus, the density is proportional to k.
        # Let's use the standard definition where the integral of E(k) over k is the total energy.
        # So we sum 0.5 * K_squared * |psi_hat|^2 for each shell.
        # Then normalize by L^2 to get energy per unit area.
        energy_spectrum[i] = energy_in_shell / L**2
        enstrophy_spectrum[i] = enstrophy_in_shell / L**2

    return k_bins, energy_spectrum, enstrophy_spectrum

def plot_fields(omega, t_current):
    """Plots the vorticity field."""
    plt.figure(figsize=(6, 5))
    plt.pcolormesh(X, Y, omega, cmap='RdBu_r', shading='auto')
    plt.colorbar(label='Vorticity $\\omega$')
    plt.title(f'Vorticity at t = {t_current:.2f}')
    plt.xlabel('x')
    plt.ylabel('y')
    plt.axis('equal')
    plt.tight_layout()
    plt.show()

def plot_spectra(k_bins, energy_spectrum, enstrophy_spectrum, t_current):
    """Plots energy and enstrophy spectra with Kolmogorov slopes."""
    plt.figure(figsize=(12, 5))

    plt.subplot(1, 2, 1)
    plt.loglog(k_bins, energy_spectrum, 'o-', markersize=4, label='E(k)')
    # Plot Kolmogorov -5/3 slope for reference (energy cascade in 3D, inverse in 2D)
    # The 2D inverse cascade predicts E(k) ~ k^(-5/3) for energy at low k.
    # In 2D, a forward enstrophy cascade predicts E(k) ~ k^(-3) at high k.
    # The -5/3 slope is for the inertial range of the *inverse* energy cascade in 2D.
    # Let's choose a reference point for the slope.
    if len(k_bins) > 10:
        k_ref = k_bins[int(len(k_bins)/4)]
        E_ref = energy_spectrum[int(len(k_bins)/4)]
        # Slope for E(k) ~ k^(-5/3)
        plt.loglog(k_bins, E_ref * (k_bins / k_ref)**(-5/3), 'k--', label='$k^{-5/3}$ slope (Inverse Energy Cascade)')
        # Slope for E(k) ~ k^(-3) (forward enstrophy cascade)
        plt.loglog(k_bins, E_ref * (k_bins / k_ref)**(-3), 'r:', label='$k^{-3}$ slope (Forward Enstrophy Cascade)')


    plt.title(f'Energy Spectrum at t = {t_current:.2f}')
    plt.xlabel('Wavenumber $k$')
    plt.ylabel('Energy Spectrum $E(k)$')
    plt.grid(True, which='both', linestyle='--')
    plt.legend()

    plt.subplot(1, 2, 2)
    plt.loglog(k_bins, enstrophy_spectrum, 'o-', markersize=4, label='Z(k)')
    # Enstrophy spectrum for 2D forward cascade (high k) is expected to be Z(k) ~ k^(-1).
    # Since Z(k) = k^2 * E(k), if E(k) ~ k^(-3), then Z(k) ~ k^(-1).
    if len(k_bins) > 10:
        k_ref_enst = k_bins[int(len(k_bins)/4)]
        Z_ref = enstrophy_spectrum[int(len(k_bins)/4)]
        plt.loglog(k_bins, Z_ref * (k_bins / k_ref_enst)**(-1), 'k--', label='$k^{-1}$ slope (Forward Enstrophy Cascade)')

    plt.title(f'Enstrophy Spectrum at t = {t_current:.2f}')
    plt.xlabel('Wavenumber $k$')
    plt.ylabel('Enstrophy Spectrum $Z(k)$')
    plt.grid(True, which='both', linestyle='--')
    plt.legend()

    plt.tight_layout()
    plt.show()

# --- 6. Time Integration Loop ---
num_steps = int(t_end / dt)
current_time = 0.0

# Initialize for diagnostics
last_save_time = 0.0
last_plot_time = 0.0

print(f"Starting 2D Navier-Stokes DNS with N={N}x{N} grid, dt={dt}, t_end={t_end}, nu={nu}")
print(f"Forcing wavenumbers: [{force_min_k}, {force_max_k}]")

for step in tqdm(range(num_steps), desc="Simulating 2D Turbulence"):
    omega_hat = rk4_step(omega_hat, current_time, dt)
    current_time += dt

    # Diagnostics
    if current_time - last_save_time >= save_interval or step == num_steps - 1:
        # Calculate spectra
        k_bins, E_k, Z_k = calculate_energy_spectrum(omega_hat)
        energy_spectra_data.append((k_bins, E_k, Z_k, current_time))
        time_points_history.append(current_time)
        last_save_time = current_time

    if current_time - last_plot_time >= plot_interval or step == num_steps - 1:
        # Transform vorticity back to real space for plotting
        omega_real = sfft.ifft2(omega_hat).real
        plot_fields(omega_real, current_time)
        plot_spectra(k_bins, E_k, Z_k, current_time) # Use the most recently calculated spectra
        last_plot_time = current_time

print("Simulation finished.")

# --- 7. Post-processing and Final Analysis (if simulation reached steady state) ---
if energy_spectra_data:
    # Take an average spectrum from the latter half of the simulation to ensure it's statistically steady
    start_avg_idx = len(energy_spectra_data) // 2
    avg_E_k = np.mean([data[1] for data in energy_spectra_data[start_avg_idx:]], axis=0)
    avg_Z_k = np.mean([data[2] for data in energy_spectra_data[start_avg_idx:]], axis=0)
    avg_k_bins = energy_spectra_data[0][0] # k_bins should be constant

    print("\nPlotting time-averaged spectra:")
    plot_spectra(avg_k_bins, avg_E_k, avg_Z_k, current_time)

    # You can add more detailed analysis here, e.g., finding inertial ranges and fitting slopes.
