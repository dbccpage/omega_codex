import numpy as np
import matplotlib.pyplot as plt

# --- 1. Constants and Global Parameters (m=ω=ℏ=1) ---
m = 1.0       # Mass
omega = 1.0   # Angular frequency
hbar = 1.0    # Reduced Planck constant

N = 20        # Number of time slices for discretization
num_paths = 10000 # Number of paths for Monte Carlo sampling

# --- 2. Discretized Action Components (Vectorized) ---
# S_kinetic_term is used for the importance sampling proposal distribution.
# S_classical_single_step_HO is used for the main action calculation in MC.

def S_kinetic_term(path, dt, m):
    """
    Computes the kinetic energy part of the discretized action (real-time).
    Used to construct S_free_euclidean for importance sampling.
    path: array of N+1 positions (x_0, ..., x_N)
    dt: time step
    m: mass
    """
    dx = path[1:] - path[:-1]
    kinetic_action = (m / 2) * np.sum((dx / dt)**2) * dt
    return kinetic_action

def S_classical_single_step_HO(x_final, x_initial, dt, m, omega):
    """
    Computes the exact classical action for a single time step (dt)
    of the harmonic oscillator, from x_initial to x_final.
    This is used as the building block for the full discretized action in the MC.
    """
    sin_omega_dt = np.sin(omega * dt)

    # If sin(omega*dt) is very close to zero, the classical action is singular.
    # This means dt is a multiple of pi/omega. This implies the single-step
    # propagator is singular. For MC, we let this propagate as inf.
    if np.isclose(sin_omega_dt, 0.0):
        return np.inf

    cos_omega_dt = np.cos(omega * dt)
    action = (m * omega / (2 * sin_omega_dt)) * \
             ((x_initial**2 + x_final**2) * cos_omega_dt - 2 * x_initial * x_final)
    return action

# --- 3. Exact Propagator Components ---

def S_classical(xf, T, xi, ti, m, omega):
    """
    Computes the exact classical action for the harmonic oscillator.
    Assumes T_eff > 0 and sin(omega*T_eff) is not zero.
    These boundary/singular cases are handled by K_exact.
    """
    T_eff = T - ti
    
    sin_omega_T = np.sin(omega * T_eff)
    cos_omega_T = np.cos(omega * T_eff)
    action = (m * omega / (2 * sin_omega_T)) * \
             ((xi**2 + xf**2) * cos_omega_T - 2 * xi * xf)
    return action

def K_exact(xf, T, xi, ti, m, omega, hbar):
    """
    Computes the exact quantum propagator K(xf,tf;xi,ti) for the harmonic oscillator.
    """
    T_eff = T - ti

    if T_eff <= 0:
        # Propagator is 0 for T_eff < 0, a delta function for T_eff = 0.
        return 0j

    sin_omega_T = np.sin(omega * T_eff)

    if np.isclose(sin_omega_T, 0.0):
        # This is a focal point where the propagator is a delta function.
        # We represent the peak with a large finite value for plotting visibility.
        if np.isclose(xf, xi * np.cos(omega * T_eff)):
            return 1e10 + 0j
        else:
            # If not at the peak, K is effectively zero.
            return 0j
    
    # If we reach here, T_eff > 0 and sin_omega_T is not close to zero.
    # Now, S_classical can be safely called as its denominator is non-zero.
    S_cl = S_classical(xf, T, xi, ti, m, omega)

    prefactor_magnitude = np.sqrt(m * omega / (2 * np.pi * 1j * hbar * sin_omega_T))
    propagator = prefactor_magnitude * np.exp(1j * S_cl / hbar)
    return propagator

# --- 4. Monte Carlo Propagator Computation with Importance Sampling ---

def compute_propagator_mc(xf, T, xi, ti, N, num_paths, m, omega, hbar):
    """
    Computes the quantum propagator K(xf,tf;xi,ti) using discretized path integral
    with Monte Carlo sampling and importance sampling (Brownian bridge proposal).

    The discretization uses the exact single-step harmonic oscillator action
    and its corresponding prefactor, as suggested by the critique for improved accuracy.
    The importance sampling uses a Brownian bridge (free particle in Euclidean time).
    """
    T_eff = T - ti
    if T_eff <= 0:
        return 0j

    dt = T_eff / N

    sin_omega_dt = np.sin(omega * dt)
    if np.isclose(sin_omega_dt, 0.0):
        # If the single time step dt is itself a multiple of pi/omega,
        # the short-time harmonic oscillator propagator becomes singular.
        # This implies the Monte Carlo calculation using this discretization would also diverge.
        # Returning 0j to signify a problematic calculation point.
        return 0j

    # Overall prefactor for the N-step propagator based on exact short-time HO propagators.
    # This factor comes from multiplying N single-step propagators each with a sqrt(m*omega/(2*pi*i*hbar*sin(omega*dt))) prefactor.
    K_prefactor_HO = (m * omega / (2 * np.pi * 1j * hbar * sin_omega_dt))**(N / 2)

    sum_of_importance_weights = 0.0 + 0.0j

    # Normalization factor for the free particle Brownian bridge proposal distribution.
    # P_prop(path) = (m / (2*pi*hbar*dt))**(N/2) * exp(-S_free_euclidean(path) / hbar)
    # The ( (2*pi*hbar*dt) / m )**(N/2) term arises from 1/P_prop_normalization.
    P_prop_norm_inv = ((2 * np.pi * hbar * dt) / m)**(N / 2)

    for _ in range(num_paths):
        path = np.zeros(N + 1, dtype=float)
        path[0] = xi
        path[N] = xf

        # Generate intermediate points for the path using Brownian bridge.
        # This is a Gaussian distribution conditional on x_0 and x_N.
        # mean_j = x_i + (x_f - x_i) * (j/N) (linear interpolation)
        # var_j = j * (N - j) * hbar * dt / (m * N) (variance for Euclidean free particle)
        for j in range(1, N): # Loops N-1 times for intermediate points
            mean_j = xi + (xf - xi) * (j / N)
            var_j = j * (N - j) * hbar * dt / (m * N)
            
            # Ensure variance is strictly positive to prevent numerical issues
            if var_j <= 0:
                var_j = 1e-18
            
            path[j] = np.random.normal(mean_j, np.sqrt(var_j))

        # Calculate the "full" action for the harmonic oscillator using exact short-time steps.
        S_full_path_HO = 0.0
        for j in range(N):
            S_full_path_HO += S_classical_single_step_HO(path[j+1], path[j], dt, m, omega)
        
        # S_classical_single_step_HO returns np.inf if sin_omega_dt is close to zero,
        # which would make S_full_path_HO np.inf. Handle this.
        if np.isinf(S_full_path_HO):
            continue # Skip this path, it's effectively an invalid contribution

        # Calculate the Euclidean kinetic action for the importance sampling denominator.
        # This corresponds to -hbar * log(P_prop_unnormalized) / P_prop_normalization
        S_kinetic_euclidean_path = S_kinetic_term(path, dt, m)

        # Calculate the importance sampling weight for this path:
        # W_k = exp(i * S_HO_path / hbar) / P_prop(path)
        # W_k = exp( (i * S_HO_path - S_free_euclidean_path) / hbar ) * P_prop_norm_inv
        importance_weight_exp_term = np.exp( (1j * S_full_path_HO - S_kinetic_euclidean_path) / hbar )
        
        sum_of_importance_weights += importance_weight_exp_term * P_prop_norm_inv

    # Average the importance sampling weights and multiply by the HO prefactor
    K_mc_estimate = K_prefactor_HO * (sum_of_importance_weights / num_paths)
    return K_mc_estimate

# --- 5. Main Execution for Plotting ---
if __name__ == "__main__":
    xi = 0.0 # Initial position
    ti = 0.0 # Initial time

    # Define final times for plotting
    T_values = [np.pi / (2 * omega), np.pi / omega]

    # Define a range of final positions (xf)
    xf_values = np.linspace(-3.0, 3.0, 100)

    plt.figure(figsize=(12, 6))

    for T in T_values:
        exact_K_squared = []
        mc_K_squared = []

        for xf in xf_values:
            # Calculate exact propagator
            k_exact_val = K_exact(xf, T, xi, ti, m, omega, hbar)
            exact_K_squared.append(np.abs(k_exact_val)**2)

            # Calculate Monte Carlo propagator
            k_mc_val = compute_propagator_mc(xf, T, xi, ti, N, num_paths, m, omega, hbar)
            mc_K_squared.append(np.abs(k_mc_val)**2)
        
        plt.plot(xf_values, exact_K_squared, label=f'Exact |K|^2 (T={T/omega:.2f}$\pi/\omega$)', linestyle='--')
        plt.plot(xf_values, mc_K_squared, label=f'MC |K|^2 (T={T/omega:.2f}$\pi/\omega$, {num_paths} paths)', marker='o', markersize=3, alpha=0.6)

    plt.xlabel('$x_f$')
    plt.ylabel('$|K(x_f, T; 0, 0)|^2$')
    plt.title('Propagator Squared for Harmonic Oscillator via Feynman Path Integral')
    plt.legend()
    plt.grid(True)
    plt.ylim(bottom=0) # Ensure y-axis starts at 0
    plt.tight_layout()
    plt.show()