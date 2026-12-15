"""
--- yaml
title: biology_neuroscience_a29a411d
file_name: biology_neuroscience_a29a411d.py
file_location: ~/anomalon/anomalon_kernel/application/engines/hardened_lambdas/biology_neuroscience_a29a411d.py
status: Goo
invariance_level: Tier 0
logic_system: Subobject Classifier (Omega)
substrate: Python
---
"""

import numpy as np
import matplotlib.pyplot as plt
from scipy.integrate import solve_ivp
from typing import Callable, Tuple, List, Union

def safe_div_exp(numerator_factor: float, V_diff: float, denominator_factor: float) -> float:
    """
    Helper to compute expressions like `factor * (V + X) / (1 - exp(-(V + X) / Y))`
    while maintaining numerical stability when `(V + X)` is very close to zero.
    Uses a first-order Taylor expansion approximation for small arguments of exp.
    """
    if np.abs(V_diff) < 1e-6:
        # For x / (1 - e^(-x/Y)) when x is small, we use the Taylor expansion:
        # x / (1 - (1 - x/Y + (x/Y)^2/2! - ...)) = x / (x/Y - (x/Y)^2/2! + ...)
        # = 1 / (1/Y - x/(2Y^2) + ...) = Y / (1 - x/(2Y) + ...)
        # Approximating to first order: Y * (1 + x/(2Y)) = Y + x/2
        # So, the expression becomes numerator_factor * (denominator_factor + V_diff / 2.0)
        return numerator_factor * (denominator_factor + V_diff / 2.0)
    else:
        return numerator_factor * V_diff / (1.0 - np.exp(-V_diff / denominator_factor))

class HodgkinHuxley:
    """
    A comprehensive implementation of the Hodgkin-Huxley neuron model.
    """
    def __init__(self,
                 C_m: float = 1.0,  # Membrane capacitance (uF/cm^2)
                 g_Na: float = 120.0, # Maximum Na+ conductance (mS/cm^2)
                 g_K: float = 36.0,   # Maximum K+ conductance (mS/cm^2)
                 g_L: float = 0.3,    # Leak conductance (mS/cm^2)
                 E_Na: float = 50.0,  # Na+ reversal potential (mV)
                 E_K: float = -77.0,  # K+ reversal potential (mV)
                 E_L: float = -54.387, # Leak reversal potential (mV)
                 V_init: float = -65.0, # Initial membrane potential (mV)
                 T_deg_C: float = 6.3, # Temperature in Celsius for standard kinetics
                 Q10: float = 3.0 # Temperature coefficient (typically 2.5-3.0)
                ) -> None:

        self.C_m = C_m
        self.g_Na = g_Na
        self.g_K = g_K
        self.g_L = g_L
        self.E_Na = E_Na
        self.E_K = E_K
        self.E_L = E_L
        self.V_init = V_init
        self.T_deg_C = T_deg_C
        self.Q10 = Q10

        # Temperature compensation factor
        self.phi = self.Q10 ** ((self.T_deg_C - 6.3) / 10.0)

        # Initialize gating variables to their steady-state values at V_init
        self.m_init = self._m_inf(V_init)
        self.h_init = self._h_inf(V_init)
        self.n_init = self._n_inf(V_init)

        self.initial_conditions: List[float] = [self.V_init, self.m_init, self.h_init, self.n_init]

    def _alpha_m(self, V: float) -> float:
        """Alpha function for Na activation gate m."""
        return self.phi * safe_div_exp(0.1, V + 40.0, 10.0)

    def _beta_m(self, V: float) -> float:
        """Beta function for Na activation gate m."""
        return self.phi * 4.0 * np.exp(-(V + 65.0) / 18.0)

    def _alpha_h(self, V: float) -> float:
        """Alpha function for Na inactivation gate h."""
        return self.phi * 0.07 * np.exp(-(V + 65.0) / 20.0)

    def _beta_h(self, V: float) -> float:
        """Beta function for Na inactivation gate h."""
        return self.phi * 1.0 / (1.0 + np.exp(-(V + 35.0) / 10.0))

    def _alpha_n(self, V: float) -> float:
        """Alpha function for K activation gate n."""
        return self.phi * safe_div_exp(0.01, V + 55.0, 10.0)

    def _beta_n(self, V: float) -> float:
        """Beta function for K activation gate n."""
        return self.phi * 0.125 * np.exp(-(V + 65.0) / 80.0)

    def _m_inf(self, V: float) -> float:
        """Steady-state value for m."""
        alpha = self._alpha_m(V)
        beta = self._beta_m(V)
        return alpha / (alpha + beta)

    def _h_inf(self, V: float) -> float:
        """Steady-state value for h."""
        alpha = self._alpha_h(V)
        beta = self._beta_h(V)
        return alpha / (alpha + beta)

    def _n_inf(self, V: float) -> float:
        """Steady-state value for n."""
        alpha = self._alpha_n(V)
        beta = self._beta_n(V)
        return alpha / (alpha + beta)

    def _tau_m(self, V: float) -> float:
        """Time constant for m."""
        alpha = self._alpha_m(V)
        beta = self._beta_m(V)
        return 1.0 / (alpha + beta)

    def _tau_h(self, V: float) -> float:
        """Time constant for h."""
        alpha = self._alpha_h(V)
        beta = self._beta_h(V)
        return 1.0 / (alpha + beta)

    def _tau_n(self, V: float) -> float:
        """Time constant for n."""
        alpha = self._alpha_n(V)
        beta = self._beta_n(V)
        return 1.0 / (alpha + beta)

    def _I_Na(self, V: float, m: float, h: float) -> float:
        """Sodium current (Na+)."""
        return self.g_Na * (m**3) * h * (V - self.E_Na)

    def _I_K(self, V: float, n: float) -> float:
        """Potassium current (K+)."""
        return self.g_K * (n**4) * (V - self.E_K)

    def _I_L(self, V: float) -> float:
        """Leak current."""
        return self.g_L * (V - self.E_L)

    def _hh_odes(self, t: float, y: List[float], I_inj_func: Callable[[float], float]) -> List[float]:
        """
        The Hodgkin-Huxley system of coupled ordinary differential equations.
        Args:
            t: Current time (ms).
            y: Current state variables [V, m, h, n].
            I_inj_func: A function `I_inj_func(t)` returning injected current.
        Returns:
            Derivatives [dV/dt, dm/dt, dh/dt, dn/dt].
        """
        V, m, h, n = y

        alpha_m = self._alpha_m(V)
        beta_m = self._beta_m(V)
        alpha_h = self._alpha_h(V)
        beta_h = self._beta_h(V)
        alpha_n = self._alpha_n(V)
        beta_n = self._beta_n(V)

        dm_dt = alpha_m * (1.0 - m) - beta_m * m
        dh_dt = alpha_h * (1.0 - h) - beta_h * h
        dn_dt = alpha_n * (1.0 - n) - beta_n * n

        I_Na = self._I_Na(V, m, h)
        I_K = self._I_K(V, n)
        I_L = self._I_L(V)
        I_inj = I_inj_func(t)

        dV_dt = (I_inj - I_Na - I_K - I_L) / self.C_m

        return [dV_dt, dm_dt, dh_dt, dn_dt]

    def simulate(self, t_span: Tuple[float, float], I_inj_func: Callable[[float], float], dt_output: float = 0.01) -> Tuple[np.ndarray, np.ndarray, np.ndarray, np.ndarray, np.ndarray]:
        """
        Simulates the Hodgkin-Huxley model using scipy.integrate.solve_ivp.
        Args:
            t_span: (start_time, end_time) in ms.
            I_inj_func: A function `I_inj_func(t)` that takes time (t)
                        and returns the injected current (uA/cm^2) at that time.
            dt_output: Time step for the returned results (ms).
        Returns:
            (time_array, V_array, m_array, h_array, n_array)
        """
        t_eval = np.arange(t_span[0], t_span[1] + dt_output, dt_output)

        sol = solve_ivp(self._hh_odes, t_span, self.initial_conditions,
                        args=(I_inj_func,), dense_output=True,
                        rtol=1e-6, atol=1e-6, t_eval=t_eval)

        # Unpack results
        V: np.ndarray = sol.y[0, :]
        m: np.ndarray = sol.y[1, :]
        h: np.ndarray = sol.y[2, :]
        n: np.ndarray = sol.y[3, :]

        return sol.t, V, m, h, n

    def _detect_spikes(self, V: np.ndarray, t: np.ndarray, threshold: float = 0.0, min_peak_voltage_mV: float = 10.0, min_interval_ms: float = 5.0) -> List[float]:
        """
        Detects action potentials by identifying peaks above a threshold,
        and ensuring a minimum time interval between detected spikes.
        """
        spikes: List[float] = []
        last_spike_time = -np.inf

        # Find indices where V crosses the threshold upwards
        crossings = np.where(np.diff(V > threshold))[0]

        for cross_idx in crossings:
            if V[cross_idx+1] > threshold and V[cross_idx] <= threshold: # Ensure it's an upward crossing
                search_start_idx = cross_idx + 1
                if search_start_idx >= len(V):
                    continue

                # Define a search window for the peak
                # Assuming t is uniformly spaced; calculate max_lookahead_indices based on min_interval_ms
                if len(t) > 1:
                    dt = t[1] - t[0]
                    max_lookahead_indices = int(min_interval_ms / dt) + 1
                else:
                    max_lookahead_indices = 1 # Fallback for extremely short or single-point arrays

                search_end_idx = min(len(V) - 1, search_start_idx + max_lookahead_indices)

                # Find the maximum voltage in the defined search window
                window_V = V[search_start_idx : search_end_idx+1]
                if window_V.size == 0:
                    continue # No data in window

                peak_V_in_window = np.max(window_V)
                peak_idx_in_window = np.argmax(window_V) + search_start_idx
                peak_time = t[peak_idx_in_window]

                if peak_V_in_window >= min_peak_voltage_mV and (peak_time - last_spike_time) >= min_interval_ms:
                    spikes.append(peak_time)
                    last_spike_time = peak_time
        return spikes

    def plot_gating_vars_characteristics(self, V_range: Tuple[float, float] = (-80, 40)) -> None:
        """
        Plots steady-state values (x_infinity) and time constants (tau_x)
        for the gating variables (m, h, n) across a range of membrane potentials.
        """
        V_vals = np.linspace(V_range[0], V_range[1], 500)
        m_inf_vals = np.array([self._m_inf(v) for v in V_vals])
        h_inf_vals = np.array([self._h_inf(v) for v in V_vals])
        n_inf_vals = np.array([self._n_inf(v) for v in V_vals])
        tau_m_vals = np.array([self._tau_m(v) for v in V_vals])
        tau_h_vals = np.array([self._tau_h(v) for v in V_vals])
        tau_n_vals = np.array([self._tau_n(v) for v in V_vals])

        fig, axes = plt.subplots(2, 1, figsize=(10, 8), sharex=True)

        axes[0].plot(V_vals, m_inf_vals, label=r'$m_\infty(V)$', color='red', linewidth=2)
        axes[0].plot(V_vals, h_inf_vals, label=r'$h_\infty(V)$', color='green', linewidth=2)
        axes[0].plot(V_vals, n_inf_vals, label=r'$n_\infty(V)$', color='blue', linewidth=2)
        axes[0].set_ylabel('Steady-state value')
        axes[0].legend(loc='upper left')
        axes[0].set_title(f'Hodgkin-Huxley Gating Variables: Steady-State Values (T={self.T_deg_C}°C)')
        axes[0].grid(True, linestyle='--', alpha=0.7)
        axes[0].set_ylim(-0.1, 1.1)

        axes[1].plot(V_vals, tau_m_vals, label=r'$\tau_m(V)$', color='red', linestyle='--', linewidth=2)
        axes[1].plot(V_vals, tau_h_vals, label=r'$\tau_h(V)$', color='green', linestyle='--', linewidth=2)
        axes[1].plot(V_vals, tau_n_vals, label=r'$\tau_n(V)$', color='blue', linestyle='--', linewidth=2)
        axes[1].set_xlabel('Membrane Potential (mV)')
        axes[1].set_ylabel('Time Constant (ms)')
        axes[1].legend(loc='upper right')
        axes[1].set_title(f'Hodgkin-Huxley Gating Variables: Time Constants (T={self.T_deg_C}°C)')
        axes[1].grid(True, linestyle='--', alpha=0.7)
        axes[1].set_ylim(0, max(np.max(tau_m_vals), np.max(tau_h_vals), np.max(tau_n_vals)) * 1.1)

        plt.tight_layout()
        plt.show()


if __name__ == '__main__':
    hh_model = HodgkinHuxley(T_deg_C=20.0, Q10=3.0)

    print(f"--- Hodgkin-Huxley Neuron Model Simulation (T={hh_model.T_deg_C}°C, Q10={hh_model.Q10}) ---")
    print(f"Initial membrane potential: {hh_model.V_init:.2f} mV")
    print(f"Initial gating variables: m={hh_model.m_init:.4f}, h={hh_model.h_init:.4f}, n={hh_model.n_init:.4f}")

    # hh_model.plot_gating_vars_characteristics()

    # ============================================
    # 1. Simulate Action Potential Generation
    # ============================================
    print("\n1. Simulating Action Potential Generation...")

    t_span_ap = (0, 100.0) # Simulation duration in ms
    I_inj_pulse_amplitude = 10.0 # uA/cm^2 (suprathreshold current)
    pulse_start = 20.0 # ms
    pulse_duration = 1.0 # ms

    def I_inj_single_pulse(t: float) -> float:
        if pulse_start <= t <= pulse_start + pulse_duration:
            return I_inj_pulse_amplitude
        return 0.0

    t_ap, V_ap, m_ap, h_ap, n_ap = hh_model.simulate(t_span_ap, I_inj_single_pulse)

    plt.figure(figsize=(12, 8))

    plt.subplot(2, 1, 1)
    plt.plot(t_ap, V_ap, 'b-', linewidth=2)
    plt.ylabel('Membrane Potential (mV)')
    plt.title('Action Potential Generation with a Single Current Pulse')
    plt.grid(True, linestyle='--', alpha=0.7)
    plt.axvspan(pulse_start, pulse_start + pulse_duration, color='gray', alpha=0.3, label='Injected Current')
    plt.legend(loc='upper right')
    plt.ylim(min(V_ap)-5, max(V_ap)+5)

    plt.subplot(2, 1, 2)
    plt.plot(t_ap, m_ap, label='m (Na activation)', color='red')
    plt.plot(t_ap, h_ap, label='h (Na inactivation)', color='green')
    plt.plot(t_ap, n_ap, label='n (K activation)', color='blue')
    plt.xlabel('Time (ms)')
    plt.ylabel('Gating Variable Value')
    plt.legend(loc='upper right')
    plt.grid(True, linestyle='--', alpha=0.7)
    plt.ylim(-0.1, 1.1)

    plt.tight_layout()
    plt.show()

    # ============================================
    # 2. Compute f-I Curve (Firing Rate vs. Injected Current)
    # ============================================
    print("\n2. Computing f-I Curve (Firing Rate vs. Injected Current)...")

    I_inj_values = np.linspace(0.0, 30.0, 20)
    firing_rates: List[float] = []
    simulation_duration_fi = 1000.0
    spike_detection_threshold = 0.0
    spike_min_peak_voltage = 10.0
    spike_min_interval = 5.0

    plt.figure(figsize=(12, 8))
    plt.suptitle('Hodgkin-Huxley Neuron: Voltage Traces for f-I Curve (Selected Currents)')
    gs = plt.GridSpec(4, 2)

    representative_currents = [2.0, 5.0, 10.0, 15.0, 20.0, 25.0, 30.0]
    plot_idx = 0

    for i_val in I_inj_values:
        def I_inj_constant(t: float) -> float:
            return i_val

        t_fi, V_fi, _, _, _ = hh_model.simulate((0.0, simulation_duration_fi), I_inj_constant)

        spikes = hh_model._detect_spikes(V_fi, t_fi,
                                          threshold=spike_detection_threshold,
                                          min_peak_voltage_mV=spike_min_peak_voltage,
                                          min_interval_ms=spike_min_interval)

        num_spikes = len(spikes)
        firing_rate = (num_spikes / simulation_duration_fi) * 1000.0 # Hz
        firing_rates.append(firing_rate)

        if i_val in representative_currents:
            ax = plt.subplot(gs[plot_idx // 2, plot_idx % 2])
            ax.plot(t_fi, V_fi, label=f'I_inj = {i_val:.1f} uA/cm^2')
            ax.set_title(f'I_inj = {i_val:.1f} uA/cm^2')
            ax.grid(True, linestyle='--', alpha=0.7)
            ax.set_ylim(-80, 50)
            if plot_idx % 2 == 0:
                ax.set_ylabel('V (mV)')
            if plot_idx >= len(representative_currents) - 2:
                 ax.set_xlabel('Time (ms)')
            plot_idx += 1

    plt.tight_layout(rect=[0, 0.03, 1, 0.95])
    plt.show()

    plt.figure(figsize=(8, 6))
    plt.plot(I_inj_values, firing_rates, 'o-', color='purple', linewidth=2)
    plt.xlabel('Injected Current (uA/cm^2)')
    plt.ylabel('Firing Rate (Hz)')
    plt.title(f'Hodgkin-Huxley Neuron: f-I Curve (T={hh_model.T_deg_C}°C)')
    plt.grid(True, linestyle='--', alpha=0.7)
    plt.show()

    # ============================================
    # 3. Demonstrate Refractory Period
    # ============================================
    print("\n3. Demonstrating Refractory Period...")

    t_span_refractory = (0.0, 200.0)
    I_pulse_amplitude_ref = 15.0
    pulse_width_ref = 1.0

    first_pulse_start = 20.0

    delays_ref = [0.0, 1.0, 2.0, 5.0, 10.0, 20.0, 50.0]

    plt.figure(figsize=(12, len(delays_ref) * 2))
    plt.suptitle(f'Hodgkin-Huxley Neuron: Refractory Period Demonstration (T={hh_model.T_deg_C}°C)',
                 fontsize=16, y=0.98)

    for i, delay in enumerate(delays_ref):
        def I_inj_refractory(t: float) -> float:
            current = 0.0
            if first_pulse_start <= t <= first_pulse_start + pulse_width_ref:
                current += I_pulse_amplitude_ref
            second_pulse_start = first_pulse_start + pulse_width_ref + delay
            if second_pulse_start <= t <= second_pulse_start + pulse_width_ref:
                current += I_pulse_amplitude_ref
            return current

        t_ref, V_ref, _, _, _ = hh_model.simulate(t_span_refractory, I_inj_refractory)

        ax = plt.subplot(len(delays_ref), 1, i + 1)
        ax.plot(t_ref, V_ref, label=f'Delay = {delay:.1f} ms', color='purple' if delay > 5 else 'red', linewidth=1.5)
        ax.set_ylabel('V (mV)')
        ax.set_title(f'Delay between pulses: {delay:.1f} ms', fontsize=10)
        ax.grid(True, linestyle='--', alpha=0.7)
        ax.axvspan(first_pulse_start, first_pulse_start + pulse_width_ref,
                   color='blue', alpha=0.2, label='1st Pulse')
        second_pulse_start_vis = first_pulse_start + pulse_width_ref + delay
        ax.axvspan(second_pulse_start_vis, second_pulse_start_vis + pulse_width_ref,
                   color='red', alpha=0.2, label='2nd Pulse')
        ax.legend(loc='lower right', fontsize='small')
        ax.set_xlim(0, t_span_refractory[1])
        ax.set_ylim(-80, 50)

        if i == len(delays_ref) - 1:
            ax.set_xlabel('Time (ms)')

    plt.tight_layout(rect=[0, 0.03, 1, 0.95])
    plt.show()

    print("\nAll Hodgkin-Huxley simulations complete. Examine the generated plots!")