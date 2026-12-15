"""
--- yaml
title: electrodynamics_nonlinear_346f5933
file_name: electrodynamics_nonlinear_346f5933.py
file_location: ~/anomalon/anomalon_kernel/application/engines/hardened_lambdas/electrodynamics_nonlinear_346f5933.py
status: Goo
invariance_level: Tier 0
logic_system: Subobject Classifier (Omega)
substrate: Python
---
"""

import numpy
import matplotlib.pyplot
import matplotlib.animation
from scipy.fft import fft, ifft, fftfreq, fftshift # fftshift re-added to match required_imports

class SolitonSimulator:
    """
    Simulates optical soliton propagation in a Kerr medium using the split-step Fourier method.
    Demonstrates soliton collision stability.
    """

    def __init__(self,
                 T0: float = 30.0,
                 beta2: float = -20.0,
                 gamma: float = 1.2,
                 Z_max: float = 200.0,
                 NT: int = 2**11,
                 NZ: int = 2000,
                 animation_frames: int = 200):
        """
        Initializes the SolitonSimulator with physical and simulation parameters.

        Args:
            T0 (float): Reference pulse width in ps.
            beta2 (float): Group velocity dispersion parameter in ps^2/km (anomalous).
            gamma (float): Nonlinear coefficient in 1/(W*km) (Kerr effect).
            Z_max (float): Total propagation distance in km.
            NT (int): Number of time points for discretization.
            NZ (int): Number of z steps for the split-step method.
            animation_frames (int): Number of frames to save for the animation (subset of NZ).
        """
        # Simulation Physical Parameters
        self.T0 = T0
        self.beta2 = beta2
        self.gamma = gamma
        self.Z_max = Z_max
        self.NT = NT
        self.NZ = NZ
        self.animation_frames = animation_frames

        self.dz = self.Z_max / self.NZ # Step size in z direction (km)

        # Soliton Derived Parameters
        self.P0 = numpy.abs(self.beta2) / (self.gamma * self.T0**2) # Peak power for a fundamental (N=1) soliton
        self.T_span = 10 * self.T0       # ps, Total width of the time window
        self.T_shift = 3 * self.T0       # ps, Initial temporal separation for colliding solitons
        self.delta_omega = 0.75 / self.T0 # ps^-1, Frequency shift parameter for collision

        # Simulation state and history (initialized after setup)
        self.T: numpy.ndarray
        self.omega: numpy.ndarray
        self.U: numpy.ndarray # Current complex field
        self.L_operator_half_step: numpy.ndarray
        self.U_history: list[numpy.ndarray] = [] # Stores U at animation frames
        self.Z_history: numpy.ndarray | None = None # Stores z-values corresponding to U_history

        # Matplotlib objects for animation (initialized during animation setup)
        self.fig: matplotlib.figure.Figure | None = None
        self.ax: matplotlib.axes.Axes | None = None
        self.line: matplotlib.lines.Line2D | None = None

        self._print_parameters()
        self._initialize_domain_and_initial_condition()

    def _print_parameters(self) -> None:
        """Prints the simulation parameters with clear labels."""
        print(f"--- Optical Soliton Simulation Parameters ---")
        print(f"Reference Pulse Width (T0): {self.T0:.2f} ps")
        print(f"Group Velocity Dispersion (beta2): {self.beta2:.2f} ps^2/km (Anomalous)")
        print(f"Nonlinear Coefficient (gamma): {self.gamma:.2f} /W/km")
        print(f"Total Propagation Distance (Z_max): {self.Z_max:.2f} km")
        print(f"Number of Time Points (NT): {self.NT}")
        print(f"Number of Z Steps (NZ): {self.NZ}")
        print(f"Propagation Step Size (dz): {self.dz:.4f} km")
        print(f"Fundamental Soliton Peak Power (P0): {self.P0:.4f} W")
        print(f"Time Window (T_span): {self.T_span:.2f} ps")
        print(f"Initial Soliton Separation: +/- {self.T_shift:.2f} ps")
        print(f"Soliton Frequency Shift (delta_omega): {self.delta_omega:.4f} ps^-1")
        print("-" * 50)

    def _initialize_domain_and_initial_condition(self) -> None:
        """
        Discretizes time and frequency domains and sets up the initial condition
        for two colliding solitons according to the NLSE formulation.
        """
        # Discretize Time and Frequency Domains
        self.T = numpy.linspace(-self.T_span/2, self.T_span/2, self.NT, endpoint=False)
        self.omega = 2 * numpy.pi * fftfreq(self.NT, d=self.T[1]-self.T[0])

        # Initial Condition: Two Colliding Solitons
        # U(0, T) = sqrt(P0) * sech((T - T_shift)/T0) * exp(-i * delta_omega * T)
        #         + sqrt(P0) * sech((T + T_shift)/T0) * exp(i * delta_omega * T)
        amplitude = numpy.sqrt(self.P0)
        U_soliton1 = amplitude * (1 / numpy.cosh((self.T - self.T_shift) / self.T0)) * numpy.exp(-1j * self.delta_omega * self.T)
        U_soliton2 = amplitude * (1 / numpy.cosh((self.T + self.T_shift) / self.T0)) * numpy.exp(1j * self.delta_omega * self.T)
        self.U = U_soliton1 + U_soliton2 # Superposition of the two solitons

        # Pre-calculate Linear Operator (Dispersion Term)
        # For NLSE: i * dU/dz + 0.5 * beta2 * d^2U/dT^2 + gamma * |U|^2 * U = 0
        # The linear part is i * dU/dz + 0.5 * beta2 * d^2U/dT^2 = 0
        # In frequency domain: i * dU_tilde/dz - 0.5 * beta2 * omega^2 * U_tilde = 0
        # => dU_tilde/dz = -0.5j * beta2 * omega^2 * U_tilde
        # So, linear operator is exp(-0.5j * beta2 * omega^2 * dz)
        # For symmetric split-step, it's exp(-0.5j * beta2 * omega^2 * dz / 2)
        self.L_operator_half_step = numpy.exp(-0.5j * self.beta2 * (self.omega**2) * self.dz / 2)

    def run_simulation(self) -> None:
        """
        Runs the optical soliton propagation simulation using the split-step Fourier method.
        The simulation results are stored in instance variables for subsequent animation.
        """
        if self.U is None or self.L_operator_half_step is None:
            raise ValueError("Simulation not properly initialized. Call _initialize_domain_and_initial_condition first.")

        self.U_history.clear() # Clear any previous simulation data
        
        full_z_values = numpy.linspace(0, self.Z_max, self.NZ + 1) # +1 includes the initial condition
        
        # Select specific indices to store for animation, to reduce memory and processing.
        frame_indices = numpy.unique(numpy.round(numpy.linspace(0, self.NZ, self.animation_frames)).astype(int))
        animation_U_history: list[numpy.ndarray] = []
        animation_Z_values: list[float] = []
        
        # Store the initial state (z=0)
        animation_U_history.append(self.U.copy()) 
        animation_Z_values.append(full_z_values[0])

        print(f"Starting simulation for {self.NZ} steps...")
        for n in range(self.NZ):
            # 1. Half-step Linear Propagation (Dispersion) in Frequency Domain
            self.U = ifft(self.L_operator_half_step * fft(self.U))

            # 2. Full-step Nonlinear Propagation (Kerr Effect) in Time Domain
            # For NLSE: dU/dz = i * gamma * |U|^2 * U
            # Operator: exp(i * gamma * |U|^2 * dz)
            self.U = self.U * numpy.exp(1j * self.gamma * numpy.abs(self.U)**2 * self.dz)

            # 3. Half-step Linear Propagation (Dispersion) in Frequency Domain
            self.U = ifft(self.L_operator_half_step * fft(self.U))

            # Store the current state if it corresponds to an animation frame
            if (n + 1) in frame_indices:
                animation_U_history.append(self.U.copy())
                animation_Z_values.append(full_z_values[n+1])
            
            if (n + 1) % (self.NZ // 10) == 0: # Print progress every 10%
                print(f"Progress: {100 * (n+1) / self.NZ:.1f}% of {self.Z_max:.1f} km")

        self.U_history = animation_U_history
        self.Z_history = numpy.array(animation_Z_values)
        print("Simulation complete.")
        print("-" * 50)

    def plot_initial_final_states(self) -> None:
        """
        Plots the initial and final soliton intensity profiles from the simulation.
        """
        if not self.U_history or self.Z_history is None or self.T is None:
            raise ValueError("Simulation results not available. Run simulation first.")

        fig_static, (ax_initial, ax_final) = matplotlib.pyplot.subplots(2, 1, figsize=(10, 8))

        ax_initial.plot(self.T, numpy.abs(self.U_history[0])**2, 'b-', label='Initial Soliton Intensity')
        ax_initial.set_xlabel("Time (ps)")
        ax_initial.set_ylabel("Intensity (W)")
        ax_initial.set_title("Initial Soliton Profiles (Z = 0 km)")
        ax_initial.grid(True)
        ax_initial.legend()

        ax_final.plot(self.T, numpy.abs(self.U_history[-1])**2, 'r-', label=f'Final Soliton Intensity (Z = {self.Z_max:.2f} km)')
        ax_final.set_xlabel("Time (ps)")
        ax_final.set_ylabel("Intensity (W)")
        ax_final.set_title("Final Soliton Profiles after Collision")
        ax_final.grid(True)
        ax_final.legend()

        matplotlib.pyplot.tight_layout()
        matplotlib.pyplot.show()

    def _animate_frame(self, i: int) -> tuple[matplotlib.lines.Line2D]:
        """
        Updates the plot for each frame of the animation, showing the evolution
        of the soliton intensity over propagation distance.
        This is an internal method called by FuncAnimation.

        Args:
            i (int): The current frame index.

        Returns:
            tuple[matplotlib.lines.Line2D]: A tuple containing the updated Line2D object,
                                             required for blitting in FuncAnimation.
        """
        # Ensure that animation objects are initialized. This check should ideally not be hit
        # if setup_animation is called correctly before FuncAnimation.
        if self.line is None or self.ax is None or self.T is None or self.Z_history is None or not self.U_history:
            raise RuntimeError("Animation objects not properly initialized before _animate_frame call.")

        intensity = numpy.abs(self.U_history[i])**2
        self.line.set_ydata(intensity)
        self.ax.set_title(f"Soliton Collision Simulation at Z: {self.Z_history[i]:.2f} km")
        return self.line, # Return a tuple (list of artists) for blitting

    def setup_animation(self) -> None:
        """
        Sets up the matplotlib figure, axis, and initial line for the animation.
        This must be called after run_simulation to prepare the data.
        """
        if not self.U_history or self.Z_history is None or self.T is None:
            raise ValueError("Simulation results not available. Run simulation first.")

        self.fig, self.ax = matplotlib.pyplot.subplots(figsize=(10, 6))
        
        # Calculate global max intensity for consistent Y-axis limits in animation.
        max_intensity = numpy.max([numpy.max(numpy.abs(u_frame)**2) for u_frame in self.U_history])

        self.line, = self.ax.plot(self.T, numpy.abs(self.U_history[0])**2, 'b-', label='Soliton Intensity')
        self.ax.set_xlim(self.T.min(), self.T.max())
        self.ax.set_ylim(0, max_intensity * 1.1) # Add 10% buffer
        self.ax.set_xlabel("Time (ps)")
        self.ax.set_ylabel("Intensity (W)")
        self.ax.set_title(f"Optical Soliton Collision (Z={self.Z_history[0]:.2f} km)")
        self.ax.grid(True)
        self.ax.legend()

    def show_animation(self) -> None:
        """
        Generates and displays the animation of soliton propagation.
        This must be called after setup_animation.
        """
        if self.fig is None or self.ax is None or self.line is None or not self.U_history:
            raise ValueError("Animation not set up. Call setup_animation first.")

        print("\nGenerating propagation animation...")
        ani = matplotlib.animation.FuncAnimation(
            self.fig, self._animate_frame, frames=len(self.U_history), interval=50, blit=True, repeat=False
        )
        
        # Uncomment the following lines to save the animation.
        # This might require 'ffmpeg' or 'imagemagick' to be installed and in your PATH.
        # For GIF: `pip install Pillow` and use writer='pillow'
        # For MP4: `pip install ffmpeg-python` and use writer='ffmpeg'
        # print("Saving animation... This might take a while and requires 'ffmpeg' or 'Pillow'.")
        # ani.save('soliton_collision.gif', writer='pillow', fps=20)
        # ani.save('soliton_collision.mp4', writer='ffmpeg', fps=20)
        print("Animation ready. Displaying plot window.")
        matplotlib.pyplot.show()

# Main execution block
if __name__ == '__main__':
    simulator = SolitonSimulator()
    simulator.run_simulation()
    simulator.plot_initial_final_states()
    simulator.setup_animation()
    simulator.show_animation()