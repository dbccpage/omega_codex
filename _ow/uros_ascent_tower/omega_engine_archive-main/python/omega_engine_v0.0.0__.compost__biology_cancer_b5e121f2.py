import numpy as np
import matplotlib.pyplot as plt
from matplotlib.animation import FuncAnimation # FuncAnimation is imported directly

# --- 1. Model Parameters ---
# Biological/Physical Parameters
D = 0.01      # Diffusion coefficient (e.g., mm^2/day) - Rate of cell dispersal
r = 0.1       # Growth rate (e.g., 1/day) - Intrinsic proliferation rate
K = 1.0       # Carrying capacity (normalized cell density) - Max density sustainable

# Spatial Domain Parameters
Lx = 100.0    # Length of the 1D domain (e.g., mm)
Nx = 401      # Number of spatial grid points (must be odd for symmetric initial condition)
dx = Lx / (Nx - 1) # Spatial step size

# Temporal Domain Parameters
T = 500.0     # Total simulation time (e.g., days)
# Determine time step (dt) based on stability criteria for explicit finite differences:
# 1. Diffusion stability: dt <= dx^2 / (2*D)
# 2. Reaction stability (logistic term): dt <= C / (max(|r - 2*r*u/K|)) where C approx 2. Max derivative is r (at u=0 or u=K). So dt <= 2/r.
dt = min(0.9 * dx**2 / (2 * D), 0.9 * 1 / r) # Apply a safety factor of 0.9
num_steps = int(T / dt) # Total number of time steps

# --- 2. Initialize the Domain and Tumor ---
x = np.linspace(0, Lx, Nx) # Spatial grid

# Initial condition: A localized Gaussian "tumor" in the center
u = np.zeros(Nx)
center_idx = Nx // 2
sigma = 2.0 # Standard deviation of the Gaussian (controls initial tumor size)
# Peak initial density slightly below K to allow for growth
u = np.exp(-(x - x[center_idx])**2 / (2 * sigma**2)) * 0.9 * K

# Ensure initial density is within valid range [0, K]
u = np.clip(u, 0, K)

# --- 3. Simulation Loop (Explicit Finite Difference Method) ---
# Store snapshots for visualization and analysis
u_history = [u.copy()]
time_points = [0.0]
snapshot_interval = int(num_steps / 10) # Save ~10 snapshots plus initial/final

# Data for front velocity calculation
front_positions = [] # Stores (time, left_front_x, right_front_x)
front_threshold = 0.5 * K # Define the "front" as where u crosses 50% of K

print(f"--- Fisher-KPP Tumor Growth Simulation ---")
print(f"Parameters:")
print(f"  Diffusion Coeff (D): {D}, Growth Rate (r): {r}, Carrying Capacity (K): {K}")
print(f"  Domain Length (Lx): {Lx}, Grid Points (Nx): {Nx}, Spatial Step (dx): {dx:.4f}")
print(f"  Total Time (T): {T}, Time Step (dt): {dt:.6f}, Total Steps: {num_steps}")

# Theoretical Fisher-KPP invasion speed
theoretical_velocity = 2 * np.sqrt(D * r)
print(f"  Theoretical Front Velocity (v = 2*sqrt(D*r)): {theoretical_velocity:.4f}")

current_time = 0.0
for step in range(num_steps):
    u_prev = u.copy() # Store previous state for explicit update

    # Calculate Reaction Term (Logistic Growth)
    reaction_term = r * u_prev * (1 - u_prev / K)

    # Calculate Diffusion Term (Second Spatial Derivative)
    d2u_dx2 = np.zeros(Nx)
    # Central difference for interior points
    d2u_dx2[1:-1] = (u_prev[2:] - 2 * u_prev[1:-1] + u_prev[:-2]) / dx**2

    # Apply Neumann Boundary Conditions (No-flux: ∂u/∂x = 0)
    # For i=0: d2u_dx2[0] = (u[1] - 2u[0] + u[1]) / dx^2 = (2*u[1] - 2*u[0]) / dx^2
    d2u_dx2[0] = (2 * u_prev[1] - 2 * u_prev[0]) / dx**2
    # For i=Nx-1: d2u_dx2[Nx-1] = (u[Nx-2] - 2u[Nx-1] + u[Nx-2]) / dx^2 = (2*u[Nx-2] - 2*u[Nx-1]) / dx**2
    d2u_dx2[Nx-1] = (2 * u_prev[Nx-2] - 2 * u_prev[Nx-1]) / dx**2

    # Update u using Explicit Euler Method
    u = u_prev + dt * (D * d2u_dx2 + reaction_term)

    # Ensure cell density remains within biological bounds [0, K]
    u = np.clip(u, 0, K)

    current_time += dt

    # Store snapshots for visualization
    if (step + 1) % snapshot_interval == 0 or step == num_steps - 1:
        u_history.append(u.copy())
        time_points.append(current_time)

    # Track front positions for velocity calculation
    # We find the indices where u crosses the front_threshold
    indices_above_threshold = np.where(u > front_threshold)[0]
    if len(indices_above_threshold) > 1: # Ensure a front exists and is wide enough
        left_front_x = x[indices_above_threshold[0]]
        right_front_x = x[indices_above_threshold[-1]]
        front_positions.append((current_time, left_front_x, right_front_x))
    else:
        # If no clear front or tumor has not reached threshold, store NaN
        front_positions.append((current_time, np.nan, np.nan))


# --- 4. Visualization of Tumor Density Profiles ---
fig1, ax1 = plt.subplots(figsize=(12, 7))
ax1.set_title('Tumor Cell Density (u) Evolution (Fisher-KPP)', fontsize=14)
ax1.set_xlabel('Position (x)', fontsize=12)
ax1.set_ylabel('Cell Density (u)', fontsize=12)
ax1.grid(True, linestyle=':', alpha=0.7)
ax1.set_xlim(0, Lx)
ax1.set_ylim(-0.1, K * 1.1)

# Plot initial, intermediate, and final states
for i, u_snap in enumerate(u_history):
    ax1.plot(x, u_snap, label=f'Time: {time_points[i]:.1f} days', alpha=0.8)
ax1.legend(loc='upper left', bbox_to_anchor=(1, 1), fontsize=10)
plt.tight_layout(rect=[0, 0, 0.88, 1]) # Adjust layout to make room for legend
plt.show()

# --- 5. Front Velocity Calculation and Visualization ---
fig2, ax2 = plt.subplots(figsize=(12, 7))
ax2.set_title('Invasion Front Position Over Time', fontsize=14)
ax2.set_xlabel('Time (t) [days]', fontsize=12)
ax2.set_ylabel('Position (x) [mm]', fontsize=12)
ax2.grid(True, linestyle=':', alpha=0.7)

# Extract valid front data (where front was detected)
front_times_all = np.array([f[0] for f in front_positions])
left_front_x_all = np.array([f[1] for f in front_positions])
right_front_x_all = np.array([f[2] for f in front_positions])

# Filter out NaN values (times when no front was clearly detected)
valid_indices = ~np.isnan(right_front_x_all) & (front_times_all > 0) # Exclude t=0 and NaNs
if np.sum(valid_indices) > 1:
    front_times_valid = front_times_all[valid_indices]
    left_front_x_valid = left_front_x_all[valid_indices]
    right_front_x_valid = right_front_x_all[valid_indices]

    ax2.plot(front_times_valid, right_front_x_valid, 'o-', markersize=4, label='Right Front Position (u=0.5K)')
    ax2.plot(front_times_valid, left_front_x_valid, 'o-', markersize=4, label='Left Front Position (u=0.5K)')

    # Calculate numerical velocity from a linear fit
    # We take the latter part of the simulation for a more stable velocity estimate,
    # as the front takes some time to establish its asymptotic speed.
    if len(front_times_valid) > 10: # Ensure enough points for robust fitting
        fit_start_idx = len(front_times_valid) // 2
        # Fit a line (y = mx + c) to the right front data
        slope, intercept = np.polyfit(front_times_valid[fit_start_idx:], right_front_x_valid[fit_start_idx:], 1)
        numerical_velocity = slope

        # Plot the numerical velocity fit line
        ax2.plot(front_times_valid, intercept + numerical_velocity * front_times_valid,
                 '-.', color='darkgreen', linewidth=2, label=f'Numerical Velocity Fit (v={numerical_velocity:.4f})')
        print(f"\nCalculated Numerical Front Velocity (from right front fit): {numerical_velocity:.4f}")

    else:
        # Fallback for too few points: simple average velocity
        numerical_velocity = (right_front_x_valid[-1] - right_front_x_valid[0]) / (front_times_valid[-1] - front_times_valid[0])
        print(f"\nCalculated Numerical Front Velocity (avg of last two points): {numerical_velocity:.4f}")

    # Plot the theoretical velocity line for comparison
    # Start it from an estimated initial front position to align with the data
    initial_right_front_pos = right_front_x_valid[0]
    ax2.plot(front_times_valid, initial_right_front_pos + theoretical_velocity * (front_times_valid - front_times_valid[0]),
             '--', color='red', linewidth=2, label=f'Theoretical Velocity (v={theoretical_velocity:.4f})')

    print(f"Comparison:")
    print(f"  Theoretical Fisher-KPP Velocity: {theoretical_velocity:.4f}")
    print(f"  Absolute Difference: {abs(numerical_velocity - theoretical_velocity):.4f}")
    print(f"  Relative Difference: {abs((numerical_velocity - theoretical_velocity) / theoretical_velocity) * 100:.2f}%")

else:
    print("\nWarning: Not enough front position data to reliably calculate velocity.")
    ax2.text(0.5, 0.5, 'Not enough front data for velocity calculation.',
             horizontalalignment='center', verticalalignment='center',
             transform=ax2.transAxes, fontsize=12, color='red')

ax2.legend(fontsize=10)
plt.tight_layout()
plt.show()

# --- Optional: Animation of Tumor Growth ---
# Uncomment the following block to generate an animation
"""
print("\\nGenerating animation of tumor growth (this may take a moment)...")

fig_anim, ax_anim = plt.subplots(figsize=(10, 6))
ax_anim.set_xlim(0, Lx)
ax_anim.set_ylim(-0.1, K * 1.1)
ax_anim.set_xlabel('Position (x)', fontsize=12)
ax_anim.set_ylabel('Cell Density (u)', fontsize=12)
ax_anim.set_title('Fisher-KPP Tumor Growth Animation', fontsize=14)
ax_anim.grid(True, linestyle=':', alpha=0.7)

line, = ax_anim.plot([], [], lw=2, color='blue')
time_text = ax_anim.text(0.02, 0.95, '', transform=ax_anim.transAxes, fontsize=10)

def init_anim():
    line.set_data([], [])
    time_text.set_text('')
    return line, time_text

def update_anim(frame):
    current_u = u_history[frame]
    current_t = time_points[frame]
    line.set_data(x, current_u)
    time_text.set_text(f'Time: {current_t:.1f} days')
    return line, time_text

# Create the animation
# interval is in milliseconds
ani = FuncAnimation(fig_anim, update_anim, frames=len(u_history),
                    init_func=init_anim, blit=True, interval=100)

# To save the animation, you might need ffmpeg installed and available in your PATH
# e.g., ani.save('tumor_growth_fisher_kpp_animation.mp4', writer='ffmpeg', fps=15)

plt.show()
print("Animation finished.")
"""