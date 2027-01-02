import time

import matplotlib.pyplot as plt
import numpy as np
from scipy.integrate import simpson
from scipy.interpolate import interp1d

# --- Parameters and Grid Setup ---
slit_separation_d = 4.0   # Distance between the centers of the two slits
slit_width_sigma = 0.5    # Width (standard deviation) of each Gaussian slit
hbar = 1.0                # Reduced Planck constant (set to 1 for simplicity)

# Spatial grid (x-axis) for the wavefunction and Wigner function
x_min, x_max = -8, 8
nx = 256                  # Number of points on the x grid (power of 2 is good for FFT)
x = np.linspace(x_min, x_max, nx)
dx = x[1] - x[0]          # Spatial step size

# Momentum grid (p-axis) for the Wigner function and marginalization
# Adjusted range: For sigma=0.5, characteristic momentum spread sigma_p ~ hbar/sigma = 2.
# A double-slit introduces interference, broadening the momentum distribution.
# The FFT for psi(x) will cover a much wider range (~ +/-50). [-20, 20] is a
# reasonable compromise for Wigner calculation's computational cost vs. coverage.
p_min, p_max = -20, 20    # Increased momentum range for Wigner function
np_pts = 128              # Number of points on the p grid
p = np.linspace(p_min, p_max, np_pts)
dp = p[1] - p[0]          # Momentum step size

# Integration grid for the Wigner transform's 'y' variable
y_min, y_max = -8, 8      # Range for the integration variable y
ny_wigner = 512           # Number of points for the y integral (higher for accuracy)
y_wigner = np.linspace(y_min, y_max, ny_wigner)
dy_wigner = y_wigner[1] - y_wigner[0] # Step size for y integral

# --- Model a particle passing through a double slit as ψ = ψ₁ + ψ₂ (two Gaussians) ---
def gaussian_wavepacket(x_coords: np.ndarray, center_mu: float, width_sig: float) -> np.ndarray:
    """
    Returns a Gaussian wave packet normalized such that its |amplitude|^2 integral is 1.
    """
    normalization_factor = (1 / (width_sig * np.sqrt(2 * np.pi)))**0.5
    return normalization_factor * np.exp(-((x_coords - center_mu)**2) / (2 * width_sig**2))

# Create the two Gaussian wave packets centered at -d/2 and d/2
psi1 = gaussian_wavepacket(x, -slit_separation_d/2, slit_width_sigma)
psi2 = gaussian_wavepacket(x, slit_separation_d/2, slit_width_sigma)

# Superposition principle: the total wavefunction is the sum
psi_x = psi1 + psi2

# Normalize the total wavefunction such that ∫|ψ(x)|²dx = 1
norm_factor_psi = np.sqrt(simpson(np.abs(psi_x)**2, x))
psi_x = psi_x / norm_factor_psi

print(f"Wavefunction |ψ(x)|^2 normalized: ∫|ψ(x)|^2dx = {simpson(np.abs(psi_x)**2, x):.4f} (should be ~1.0)")

plt.figure(figsize=(8, 4))
plt.plot(x, np.abs(psi_x)**2, color='darkviolet', linewidth=2)
plt.title('Initial Position Probability Density $|\\psi(x)|^2$ (Double Slit)')
plt.xlabel('Position $x$')
plt.ylabel('Probability Density')
plt.grid(True, linestyle=':', alpha=0.7)
plt.axvline(-slit_separation_d/2, color='gray', linestyle='--', label='Slit Centers')
plt.axvline(slit_separation_d/2, color='gray', linestyle='--')
plt.legend()
plt.tight_layout()
plt.show()

# --- Compute the Wigner quasi-probability distribution W(x,p) ---
# The Wigner function is defined as:
# W(x,p) = (1 / (πħ)) * ∫ dy ψ*(x+y) ψ(x-y) exp(2ipy/ħ)

# Create an interpolator for ψ(x) to evaluate it at arbitrary points (x+y, x-y).
# bounds_error=False and fill_value=0+0j handle points outside the defined x-grid.
psi_interp = interp1d(x, psi_x, bounds_error=False, fill_value=0 + 0j)

# Prepare x and y_wigner for broadcasting across the (x,y_wigner) grid
x_reshaped = x[:, np.newaxis]          # Shape (nx, 1)
y_wigner_reshaped = y_wigner[np.newaxis, :] # Shape (1, ny_wigner)

# Pre-evaluate psi at arguments (x+y) and (x-y) for all (x,y) pairs.
# This results in arrays of shape (nx, ny_wigner).
psi_plus_y = psi_interp(x_reshaped + y_wigner_reshaped)
psi_minus_y = psi_interp(x_reshaped - y_wigner_reshaped)

# Initialize Wigner distribution array. W(x,p) is real for pure states.
W = np.zeros((nx, np_pts), dtype=float)

print(f"\nComputing Wigner distribution via vectorized integration (x={nx}, p={np_pts}, y_integral={ny_wigner})...")
start_time = time.time()

# Iterate over momentum points. For each p, perform vectorized integration over y for all x simultaneously.
for i_p in range(np_pts):
    current_p = p[i_p]
    # The exponential term depends on current_p and y_wigner.
    # This factor will broadcast across the nx dimension of psi_plus_y/psi_minus_y.
    exp_factor = np.exp(1j * 2 * current_p * y_wigner_reshaped / hbar) # Shape (1, ny_wigner)

    # Construct the integrand for all x and y for the current p.
    # Resulting shape is (nx, ny_wigner).
    integrand_for_all_x = np.conj(psi_plus_y) * psi_minus_y * exp_factor

    # Integrate along the y_wigner axis (axis=-1) for each x.
    # simpson handles complex numbers; we take the real part as W(x,p) is real.
    W_integrand_result = simpson(integrand_for_all_x, y_wigner, axis=-1) # Resulting shape is (nx,)

    # Store the real part of the integrated result for the current momentum slice.
    W[:, i_p] = np.real(W_integrand_result)

# Apply the final normalization factor for the Wigner distribution
W = (1 / (np.pi * hbar)) * W

end_time = time.time()
print(f"Wigner distribution computation finished in {end_time - start_time:.2f} seconds.")

# --- Plot W(x,p) as a 2D heatmap with clear negative (blue) and positive (red) regions ---
plt.figure(figsize=(10, 8))

# Define the color scale symmetrically around zero to clearly show positive and negative values.
vmax_plot = np.abs(W).max()
vmin_plot = -vmax_plot

plt.imshow(W.T, origin='lower', extent=[x_min, x_max, p_min, p_max],
           cmap='RdBu_r', vmin=vmin_plot, vmax=vmax_plot, aspect='auto') # .T transposes for correct axis mapping
plt.colorbar(label='W(x,p) (Quasi-Probability)')
plt.axhline(0, color='gray', linestyle='--', linewidth=0.8, alpha=0.7) # Highlight p=0 line
plt.axvline(0, color='gray', linestyle='--', linewidth=0.8, alpha=0.7) # Highlight x=0 line
plt.title(f'Wigner Quasi-Probability Distribution W(x,p) for Double Slit\n'
          f'($d={slit_separation_d}$, $\\sigma={slit_width_sigma}$, $\\hbar={hbar}$)')
plt.xlabel('Position $x$')
plt.ylabel('Momentum $p$')
plt.grid(True, linestyle=':', alpha=0.7)
plt.tight_layout()
plt.show()

# --- Marginalization: ∫W(x,p)dp = |ψ(x)|² and ∫W(x,p)dx = |φ(p)|² ---
print("\n--- Performing Marginalization Checks ---")

# --- Marginalization over momentum (p) to recover |ψ(x)|² ---
# Integrate W(x,p) along the momentum (p) axis for each position (x)
psi_x_squared_from_W = simpson(W, p, axis=1)

# --- Marginalization over position (x) to recover |φ(p)|² ---

# First, calculate |φ(p)|² directly from ψ(x) using a Fourier Transform
# φ(p) = (1 / sqrt(2*pi*hbar)) * Integral[ψ(x) * exp(-i*p*x/hbar), dx]
phi_p_unscaled_fft = np.fft.fft(psi_x)
# Shift the zero-frequency component to the center of the array
phi_p_unscaled_shifted = np.fft.fftshift(phi_p_unscaled_fft)

# Generate the corresponding momentum values for the FFT result
p_fft_vals = np.fft.fftshift(np.fft.fftfreq(nx, d=dx)) * (2 * np.pi * hbar)

# Apply the scaling factor to match the continuous Fourier Transform definition
phi_p_direct = phi_p_unscaled_shifted * dx / np.sqrt(2 * np.pi * hbar)
phi_p_squared_direct = np.abs(phi_p_direct)**2

# Now, integrate W(x,p) along the position (x) axis for each momentum (p)
phi_p_squared_from_W = simpson(W, x, axis=0)

# --- Verification of Normalizations for Marginal Distributions ---
print(f"  Integral of |ψ(x)|^2 (direct): {simpson(np.abs(psi_x)**2, x):.4f}")
print(f"  Integral of |ψ(x)|^2 (from W): {simpson(psi_x_squared_from_W, x):.4f}")
print(f"  Integral of |φ(p)|^2 (direct via FFT): {simpson(phi_p_squared_direct, p_fft_vals):.4f}")
print(f"  Integral of |φ(p)|^2 (from W): {simpson(phi_p_squared_from_W, p):.4f}")

# --- Plotting the Marginalizations for comparison ---
plt.figure(figsize=(15, 6))

# Plot for Position Space Probability Density
plt.subplot(1, 2, 1)
plt.plot(x, np.abs(psi_x)**2, 'r-', linewidth=2, label='$|\\psi(x)|^2$ (direct)')
plt.plot(x, psi_x_squared_from_W, 'b--', linewidth=2, label='$\\int W(x,p)dp$')
plt.title('Position Space Probability Density (Marginalization)')
plt.xlabel('Position $x$')
plt.ylabel('Probability Density')
plt.legend()
plt.grid(True, linestyle=':', alpha=0.7)
plt.xlim(x_min, x_max)
plt.axvline(-slit_separation_d/2, color='gray', linestyle='--', alpha=0.7)
plt.axvline(slit_separation_d/2, color='gray', linestyle='--', alpha=0.7)


# Plot for Momentum Space Probability Density
plt.subplot(1, 2, 2)
# Interpolate the direct |phi(p)|^2 onto the Wigner's p-grid for comparison.
# The direct FFT inherently covers a wider momentum range than the Wigner's p-grid,
# so the interpolated result effectively truncates the FFT result to the Wigner's range.
phi_p_squared_interp = interp1d(p_fft_vals, phi_p_squared_direct, bounds_error=False, fill_value=0.0)
plt.plot(p, phi_p_squared_interp(p), 'r-', linewidth=2, label='$|\\phi(p)|^2$ (direct via FFT, interpolated onto Wigner p-grid)')
plt.plot(p, phi_p_squared_from_W, 'b--', linewidth=2, label='$\\int W(x,p)dx$')
plt.title('Momentum Space Probability Density (Marginalization)')
plt.xlabel('Momentum $p$')
plt.ylabel('Probability Density')
plt.legend()
plt.grid(True, linestyle=':', alpha=0.7)
plt.xlim(p_min, p_max)

plt.tight_layout()
plt.show()

print("\n--- Simulation Complete ---")
print("Observe the distinct negative regions in the Wigner plot, which are the hallmark of quantum interference.")
print("The marginal plots confirm that the Wigner distribution correctly recovers the standard position and momentum probability densities (within the Wigner's p-grid limits).")
