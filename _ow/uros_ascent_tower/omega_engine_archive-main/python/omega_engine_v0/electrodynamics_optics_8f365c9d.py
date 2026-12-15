"""
--- yaml
title: electrodynamics_optics_8f365c9d
file_name: electrodynamics_optics_8f365c9d.py
file_location: ~/anomalon/anomalon_kernel/application/engines/hardened_lambdas/electrodynamics_optics_8f365c9d.py
status: Goo
invariance_level: Tier 0
logic_system: Subobject Classifier (Omega)
substrate: Python
---
"""

import numpy as np
import matplotlib.pyplot as plt
from matplotlib.patches import Rectangle
import warnings
from typing import List, Dict, Any, Union

# --- Constants and Type Aliases ---
_FP_TOLERANCE = 1e-12  # Floating point comparison tolerance for z-positions

Scalar = Union[float, np.float64]
ComplexScalar = np.complex128
NdArray = np.ndarray

# --- 1. Physical Constants and Initial Beam Parameters ---
wavelength: Scalar = 632.8e-9       # meters (e.g., HeNe laser)
initial_beam_waist_0: Scalar = 100e-6 # meters (e.g., 100 micrometers)

# --- 2. Gaussian Beam Parameter Functions ---

def get_initial_q(w0: Scalar, lambda_val: Scalar) -> ComplexScalar:
    """
    Calculates the initial complex beam parameter q for a beam waist at z=0.
    At a beam waist, the radius of curvature R is infinite.
    Definition: 1/q = 1/R - i * lambda / (pi * w^2)
    For R=inf, 1/q = -i * lambda / (pi * w0^2)
    Thus, q = i * pi * w0**2 / lambda
    """
    return 1j * np.pi * w0**2 / lambda_val

def get_beam_waist(q: ComplexScalar, lambda_val: Scalar) -> Scalar:
    """
    Extracts the beam waist 'w' from the complex beam parameter 'q'.
    Based on the definition: 1/q = 1/R - i * lambda / (pi * w^2)
    We take the imaginary part of -1/q to find w.
    w = sqrt( -lambda / (pi * Im(1/q)) )
    Returns np.nan if the beam is physically unpropagating (Im(1/q) >= 0).
    """
    inv_q = 1.0 / q
    if inv_q.imag >= 0:
        warnings.warn(
            "Imaginary part of 1/q is non-negative. Beam might be unphysical (e.g., diverging too rapidly). Returning NaN.",
            RuntimeWarning
        )
        return np.nan
    return np.sqrt(-lambda_val / (np.pi * inv_q.imag))

def get_radius_of_curvature(q: ComplexScalar) -> Scalar:
    """
    Extracts the radius of curvature 'R' from the complex beam parameter 'q'.
    Based on the definition: 1/q = 1/R - i * lambda / (pi * w^2)
    R = 1 / Re(1/q) (or inf if Re(1/q) is zero)
    """
    inv_q = 1.0 / q
    if np.isclose(inv_q.real, 0, atol=_FP_TOLERANCE):
        return np.inf
    return 1.0 / inv_q.real

# --- 3. ABCD Matrix Functions ---

def free_space_matrix(d: Scalar) -> NdArray:
    """Returns the ABCD matrix for free space propagation over distance d."""
    return np.array([[1, d], [0, 1]], dtype=float)

def thin_lens_matrix(f: Scalar) -> NdArray:
    """Returns the ABCD matrix for a thin lens with focal length f."""
    return np.array([[1, 0], [-1/f, 1]], dtype=float)

def apply_abcd_to_q(q_in: ComplexScalar, abcd_matrix: NdArray) -> ComplexScalar:
    """Applies an ABCD matrix transformation to the complex beam parameter q."""
    A, B = abcd_matrix[0, 0], abcd_matrix[0, 1]
    C, D = abcd_matrix[1, 0], abcd_matrix[1, 1]
    return (A * q_in + B) / (C * q_in + D)

# --- 4. Simulation Setup ---

optical_elements: List[Dict[str, Any]] = [
    {"type": "lens", "position": 0.3, "focal_length": 0.1},
    {"type": "lens", "position": 0.7, "focal_length": 0.2},
    {"type": "lens", "position": 1.2, "focal_length": 0.075}
]

propagation_end_z: Scalar = 2.0  # meters
sampling_resolution_dz: Scalar = 0.001 # meters (1 mm)

# --- 5. Simulation Execution ---

q_current = get_initial_q(initial_beam_waist_0, wavelength)
current_z: Scalar = 0.0

z_values: List[Scalar] = []
waist_values: List[Scalar] = []
radius_values: List[Scalar] = []

z_values.append(current_z)
waist_values.append(get_beam_waist(q_current, wavelength))
radius_values.append(get_radius_of_curvature(q_current))

lens_positions: List[Scalar] = []
lens_focal_lengths: List[Scalar] = []
lens_waists: List[Scalar] = []

events = sorted(optical_elements + [{"type": "end", "position": propagation_end_z}],
                key=lambda x: x["position"])

print(f"Starting Gaussian beam simulation with w0={initial_beam_waist_0*1e3:.1f}mm, lambda={wavelength*1e9:.1f}nm")
print("-" * 50)
print(f"Initial q: {q_current:.4e}")

for event in events:
    target_z = event["position"]

    # Propagate through free space from current_z up to target_z
    distance_to_propagate = target_z - current_z
    
    if distance_to_propagate > _FP_TOLERANCE:
        # Determine number of full `sampling_resolution_dz` steps
        num_intermediate_steps = int(np.floor(distance_to_propagate / sampling_resolution_dz))
        
        # Propagate in full steps
        for _ in range(num_intermediate_steps):
            abcd_free_space = free_space_matrix(sampling_resolution_dz)
            q_current = apply_abcd_to_q(q_current, abcd_free_space)
            current_z += sampling_resolution_dz
            z_values.append(current_z)
            waist_values.append(get_beam_waist(q_current, wavelength))
            radius_values.append(get_radius_of_curvature(q_current))

        # Propagate the remaining distance to precisely reach target_z
        remaining_distance = target_z - current_z
        if remaining_distance > _FP_TOLERANCE:
            abcd_free_space = free_space_matrix(remaining_distance)
            q_current = apply_abcd_to_q(q_current, abcd_free_space)
            current_z += remaining_distance
            z_values.append(current_z)
            waist_values.append(get_beam_waist(q_current, wavelength))
            radius_values.append(get_radius_of_curvature(q_current))
        elif remaining_distance < -_FP_TOLERANCE:
            warnings.warn(
                f"Propagation overshot target_z at {target_z:.3f}m. Current z: {current_z:.3f}m. Forcing current_z to target_z.",
                RuntimeWarning
            )
            current_z = target_z

    # Ensure current_z is precisely at target_z for lens application.
    if not np.isclose(current_z, target_z, atol=_FP_TOLERANCE):
        current_z = target_z

    # Apply the element's transformation (if it's a lens)
    if event["type"] == "lens":
        f = event["focal_length"]
        abcd_lens = thin_lens_matrix(f)
        q_current = apply_abcd_to_q(q_current, abcd_lens)
        
        lens_positions.append(current_z)
        lens_focal_lengths.append(f)
        lens_waists.append(get_beam_waist(q_current, wavelength))

        print(f"Applied Lens (f={f*1e3:.0f}mm) at z={current_z:.3f}m")
        print(f"  q after lens: {q_current:.4e}")

        # Record the state *after* the lens at its position.
        z_values.append(current_z)
        waist_values.append(get_beam_waist(q_current, wavelength))
        radius_values.append(get_radius_of_curvature(q_current))
    
    if event["type"] == "end":
        print("-" * 50)
        print(f"Simulation completed at z={current_z:.3f}m.")
        break

# --- 6. Plotting the Results ---

def add_lens_visual_patch(ax: plt.Axes, position: Scalar, plot_width_z: Scalar, 
                          color: str = 'lightblue', alpha: Scalar = 0.5, zorder: int = 2) -> None:
    """Adds a visual rectangle to represent a lens on a matplotlib axis,
    scaling its height to the current y-axis limits."""
    ymin, ymax = ax.get_ylim()
    rect_height = ymax - ymin
    rect_width = plot_width_z * 0.005 # Small width for visualization
    lens_rect = Rectangle((position - rect_width/2, ymin), rect_width, rect_height,
                          color=color, alpha=alpha, zorder=zorder)
    ax.add_patch(lens_rect)

plt.style.use('seaborn-v0_8-darkgrid')

fig, (ax1, ax2) = plt.subplots(2, 1, figsize=(14, 8), sharex=True)

z_np = np.array(z_values)
waist_np = np.array(waist_values)
radius_np = np.array(radius_values)

# --- Plot Beam Waist Evolution ---
ax1.plot(z_np, waist_np * 1e3, label='Beam Waist (w)', color='darkorange', linewidth=2.5)
ax1.plot(z_np, -waist_np * 1e3, color='darkorange', linestyle='--', linewidth=1.5, alpha=0.6, label='_nolegend_')

for idx, (pos, f, waist) in enumerate(zip(lens_positions, lens_focal_lengths, lens_waists)):
    ax1.axvline(x=pos, color='gray', linestyle=':', linewidth=1, alpha=0.7)
    add_lens_visual_patch(ax1, pos, propagation_end_z)
    ax1.text(pos + 0.015, ax1.get_ylim()[1] * 0.85, 
             f'L{idx+1}\\nf={f*1e3:.0f}mm\\nw={waist*1e3:.2f}mm', 
             verticalalignment='top', horizontalalignment='left',
             fontsize=9, color='darkblue',
             bbox=dict(boxstyle="round,pad=0.3", fc="lemonchiffon", ec="darkgray", lw=0.7, alpha=0.9))

ax1.axhline(y=initial_beam_waist_0 * 1e3, color='blue', linestyle='--', alpha=0.7, 
            label=f'Initial Waist (w0={initial_beam_waist_0*1e3:.1f}mm)')
ax1.axhline(y=-initial_beam_waist_0 * 1e3, color='blue', linestyle='--', alpha=0.7, label='_nolegend_')

ax1.set_ylabel('Beam Waist w (mm)', fontsize=12)
ax1.set_title('Gaussian Beam Waist Evolution Through Thin Lenses (ABCD Method)', fontsize=14, weight='bold')
ax1.legend(fontsize=10, loc='upper left')
ax1.set_ylim([-np.nanmax(waist_np)*1e3 * 1.2, np.nanmax(waist_np)*1e3 * 1.2])
ax1.set_xlim([0, propagation_end_z])


# --- Plot Radius of Curvature Evolution ---
ax2.plot(z_np, radius_np, label='Radius of Curvature (R)', color='skyblue', linewidth=2.5)

for pos, _ in zip(lens_positions, lens_focal_lengths):
    ax2.axvline(x=pos, color='gray', linestyle=':', linewidth=1, alpha=0.7)
    add_lens_visual_patch(ax2, pos, propagation_end_z)

ax2.set_xlabel('Propagation Distance z (m)', fontsize=12)
ax2.set_ylabel('Radius of Curvature R (m)', fontsize=12)
ax2.set_title('Gaussian Beam Radius of Curvature Evolution', fontsize=14, weight='bold')
ax2.legend(fontsize=10, loc='upper left')
ax2.set_xlim([0, propagation_end_z])
ax2.set_ylim(auto=True)

fig.tight_layout(rect=[0, 0.03, 1, 0.95])
fig.suptitle('Gaussian Beam Propagation Through a Series of Thin Lenses', 
             fontsize=16, weight='bold', y=0.99)
plt.show()