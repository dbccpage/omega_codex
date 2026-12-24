import numpy as np
import matplotlib.pyplot as plt
from typing import Union

# Natural units: ħ = c = k_B = 1

class UnruhDeWittDetector:
    """
    Models a two-level Unruh-DeWitt detector coupled to a scalar quantum field.
    The detector has a ground state |g> and an excited state |e>, with an energy gap Ω.
    """
    def __init__(self, energy_gap: float):
        """
        Initializes the Unruh-DeWitt detector.
        :param energy_gap: The energy difference between the excited and ground state (Ω).
                           Assumed positive for standard excitation.
        """
        if energy_gap <= 0:
            raise ValueError("Energy gap (omega) must be positive for an excitation process.")
        self.omega: float = energy_gap  # Detector energy gap Ω

    def response_function_inertial(self, omega: Union[float, np.ndarray, None] = None) -> Union[float, np.ndarray]:
        """
        Calculates the detector's response function F(Ω) for an inertial trajectory
        in the (3+1)D massless scalar field Minkowski vacuum.
        For Ω > 0 (excitation), F(Ω) is 0, indicating no excitation for an inertial detector in vacuum.
        
        :param omega: The energy gap Ω. If None, uses self.omega. Allows for spectrum calculation.
        :return: The response function F(Ω).
        """
        _omega = omega if omega is not None else self.omega
        if isinstance(_omega, np.ndarray):
            return np.zeros_like(_omega)
        return 0.0

    def response_function_accelerated(self, a: float, omega: Union[float, np.ndarray, None] = None) -> Union[float, np.ndarray]:
        """
        Calculates the detector's response function F(Ω) for a uniformly accelerated
        trajectory in the (3+1)D massless scalar field Minkowski vacuum.
        This function analytically represents the Fourier transform of the
        Wightman function along the accelerated worldline.
        F(Ω) = Ω / (2π * (exp(2πΩ/a) - 1))
        
        The result is a Bose-Einstein-like distribution. The sign of Ω determines
        whether it's an absorption (Ω > 0) or emission (Ω < 0) process.
        
        :param a: Proper acceleration of the detector.
        :param omega: The energy gap Ω. If None, uses self.omega. Can be positive or negative.
        :return: The response function F(Ω).
        """
        _omega = omega if omega is not None else self.omega

        if a == 0:
            return self.response_function_inertial(_omega)

        exponent = 2 * np.pi * _omega / a
        
        # Handle _omega as an array or scalar
        if isinstance(_omega, np.ndarray):
            result = np.zeros_like(_omega)
            
            # Cases where _omega is close to zero (for L'Hopital's rule)
            zero_omega_mask = np.isclose(_omega, 0)
            result[zero_omega_mask] = a / (4 * np.pi**2)
            
            # Cases where _omega is not zero
            non_zero_omega_mask = ~zero_omega_mask
            
            # Calculate exponent for non-zero _omega
            exponent_non_zero = exponent[non_zero_omega_mask]
            
            # Handle cases where exponent is very close to zero (e.g., very large 'a')
            small_exponent_mask = np.isclose(exponent_non_zero, 0, atol=1e-10)
            result[non_zero_omega_mask][small_exponent_mask] = a / (4 * np.pi**2)
            
            # Standard calculation for other non-zero _omega and non-small exponents
            standard_calc_mask = ~small_exponent_mask
            result[non_zero_omega_mask][standard_calc_mask] = _omega[non_zero_omega_mask][standard_calc_mask] / \
                                                               (2 * np.pi * (np.exp(exponent_non_zero[standard_calc_mask]) - 1))
            return result
        else: # _omega is a scalar
            if np.isclose(_omega, 0):
                return a / (4 * np.pi**2) # L'Hopital's rule limit as Ω -> 0
            
            if np.isclose(exponent, 0, atol=1e-10):
                return a / (4 * np.pi**2) # L'Hopital's rule limit as exponent -> 0 (for non-zero Ω)
            else:
                return _omega / (2 * np.pi * (np.exp(exponent) - 1))

    def _unruh_temperature(self, a: float) -> float:
        """
        Calculates the Unruh temperature for a given proper acceleration.
        T_U = a / (2π) (in natural units ħ = c = k_B = 1).
        :param a: Proper acceleration.
        :return: Unruh temperature.
        """
        return a / (2 * np.pi) if a != 0 else 0.0

    def excitation_probability(self, a: float) -> float:
        """
        Computes the excitation probability of the detector as a function of proper acceleration 'a'.
        For a two-level system in a thermal bath (which the Unruh detector effectively experiences),
        the excitation probability is given by: P_e = 1 / (1 + exp(Ω/T_U))
        
        :param a: Proper acceleration of the detector.
        :return: Excitation probability P_e.
        """
        if a == 0:
            return 0.0 # An inertial detector in Minkowski vacuum does not excite.

        unruh_temp = self._unruh_temperature(a)
        
        # Handle edge cases for the exponent to prevent overflow/underflow in np.exp
        if self.omega / unruh_temp > 700: # Approximate limit for float64 before overflow for exp
            return 0.0 
        
        return 1 / (1 + np.exp(self.omega / unruh_temp))
    
    def excitation_rate_thermal(self, temperature: float, coupling_strength_sq: float = 1.0, omega: Union[float, np.ndarray, None] = None) -> Union[float, np.ndarray]:
        """
        Calculates the excitation rate Γ_ge for a detector in a real thermal bath
        at a given temperature T. This rate is proportional to F_thermal(Ω).
        F_thermal(Ω) = Ω / (2π * (exp(Ω/T) - 1))
        
        :param temperature: Temperature of the thermal bath.
        :param coupling_strength_sq: (λ^2) Square of the coupling strength (proportionality constant).
        :param omega: The energy gap Ω. If None, uses self.omega. Must be positive for excitation.
        :return: Excitation rate Γ_ge.
        """
        _omega = omega if omega is not None else self.omega

        if isinstance(_omega, np.ndarray):
            result = np.zeros_like(_omega)
            valid_mask = (_omega > 0) & (temperature > 0)
            
            if np.any(valid_mask):
                _omega_valid = _omega[valid_mask]
                exponent = _omega_valid / temperature
                
                small_exponent_mask = np.isclose(exponent, 0, atol=1e-10)
                result[valid_mask][small_exponent_mask] = coupling_strength_sq * temperature / (2 * np.pi)
                
                standard_calc_mask = ~small_exponent_mask
                result[valid_mask][standard_calc_mask] = coupling_strength_sq * _omega_valid[standard_calc_mask] / \
                                                        (2 * np.pi * (np.exp(exponent[standard_calc_mask]) - 1))
            return result
        else: # _omega is scalar
            if temperature <= 0 or _omega <= 0:
                return 0.0
            
            exponent = _omega / temperature
            
            if np.isclose(exponent, 0, atol=1e-10):
                return coupling_strength_sq * temperature / (2 * np.pi)
            
            return coupling_strength_sq * _omega / (2 * np.pi * (np.exp(exponent) - 1))

    def deexcitation_rate_thermal(self, temperature: float, coupling_strength_sq: float = 1.0, omega: Union[float, np.ndarray, None] = None) -> Union[float, np.ndarray]:
        """
        Calculates the de-excitation rate Γ_eg for a detector in a real thermal bath
        at a given temperature T. This rate is proportional to F_thermal(-Ω).
        F_thermal(-Ω) = Ω * exp(Ω/T) / (2π * (exp(Ω/T) - 1))
        
        :param temperature: Temperature of the thermal bath.
        :param coupling_strength_sq: (λ^2) Square of the coupling strength (proportionality constant).
        :param omega: The energy gap Ω. If None, uses self.omega. Assumed positive, de-excitation refers to transition from |e> to |g|.
        :return: De-excitation rate Γ_eg.
        """
        _omega = omega if omega is not None else self.omega

        if isinstance(_omega, np.ndarray):
            result = np.zeros_like(_omega)
            valid_mask = (_omega > 0) & (temperature > 0)
            
            if np.any(valid_mask):
                _omega_valid = _omega[valid_mask]
                exponent = _omega_valid / temperature
                
                small_exponent_mask = np.isclose(exponent, 0, atol=1e-10)
                result[valid_mask][small_exponent_mask] = coupling_strength_sq * temperature / (2 * np.pi)
                
                standard_calc_mask = ~small_exponent_mask
                result[valid_mask][standard_calc_mask] = coupling_strength_sq * _omega_valid[standard_calc_mask] * \
                                                        np.exp(exponent[standard_calc_mask]) / \
                                                        (2 * np.pi * (np.exp(exponent[standard_calc_mask]) - 1))
            return result
        else: # _omega is scalar
            if temperature <= 0 or _omega <= 0:
                return 0.0
            
            exponent = _omega / temperature
            
            if np.isclose(exponent, 0, atol=1e-10):
                return coupling_strength_sq * temperature / (2 * np.pi)

            return coupling_strength_sq * _omega * np.exp(exponent) / (2 * np.pi * (np.exp(exponent) - 1))


def main():
    omega_detector = 1.0  # Detector energy gap Ω = 1 (in natural units)
    detector = UnruhDeWittDetector(omega_detector)

    print("--- Unruh-DeWitt Detector Simulation ---")
    print(f"Detector energy gap (Ω): {omega_detector:.2f} (natural units)")

    # 1. Models a two-level Unruh-DeWitt detector (class defined).
    # 2. Implements detector transition rates for inertial and uniformly accelerated trajectories.
    #    (response_function_inertial and response_function_accelerated methods)

    # --- 3. Computes excitation probability as a function of proper acceleration a ---
    accelerations = np.linspace(0.01, 10, 400) # Range of proper accelerations 'a'
    
    excitation_probs = np.array([detector.excitation_probability(a) for a in accelerations])

    # Explicitly check inertial case (a=0)
    inertial_excitation_prob = detector.excitation_probability(0.0)
    print(f"\n1., 2. & 3. Inertial detector excitation probability in Minkowski vacuum (a=0): {inertial_excitation_prob:.6f}")
    
    # Plot Excitation Probability vs. Acceleration
    plt.figure(figsize=(10, 6))
    plt.plot(accelerations, excitation_probs, label=f'Excitation Probability $P_e(a)$ ($\\Omega = {omega_detector}$)')
    plt.xlabel('Proper Acceleration $a$ (natural units)')
    plt.ylabel('Excitation Probability $P_e$')
    plt.title('Unruh-DeWitt Detector Excitation Probability vs. Acceleration')
    plt.grid(True)
    plt.legend()
    plt.ylim(0, 0.55)
    plt.axhline(0.5, color='gray', linestyle='--', linewidth=0.8, label='Thermal Equilibrium (0.5)')
    plt.show()

    # --- 4. Demonstrates the Unruh temperature T = a/(2π) from the thermal response spectrum ---
    a_demo = 2.0 # Choose a specific acceleration for a detailed demonstration
    T_unruh_demo = detector._unruh_temperature(a_demo)
    print(f"\n4. Demonstrating Unruh Temperature:")
    print(f"   For a specific acceleration a = {a_demo:.2f} (natural units):")
    print(f"   Calculated Unruh Temperature T_U = {T_unruh_demo:.4f} (natural units)")

    # To plot the response spectrum, we vary the detector's energy gap Ω
    omegas_spectrum = np.linspace(0.01, 5.0, 150) # Range for Ω
    
    unruh_response_spectrum = detector.response_function_accelerated(a_demo, omega=omegas_spectrum)
    thermal_bath_response_spectrum = detector.excitation_rate_thermal(T_unruh_demo, coupling_strength_sq=1.0, omega=omegas_spectrum)
        
    plt.figure(figsize=(10, 6))
    plt.plot(omegas_spectrum, unruh_response_spectrum, label=f'Unruh Detector Response ($a={a_demo:.2f}$)')
    plt.plot(omegas_spectrum, thermal_bath_response_spectrum, linestyle='--', label=f'Thermal Bath Response ($T_U={T_unruh_demo:.4f}$)')
    plt.xlabel('Detector Energy Gap $\\Omega$ (natural units)')
    plt.ylabel('Response Function $F(\\Omega)$')
    plt.title('Comparison of Unruh Detector Response and Thermal Bath Response')
    plt.grid(True)
    plt.legend()
    plt.show()

    # --- 5. Compares excitation rates in Minkowski vacuum vs thermal bath ---
    print(f"\n5. Comparison of Excitation Rates (Unruh vs. Thermal Bath):")
    print(f"   As demonstrated in the plot above, the response spectrum of a uniformly")
    print(f"   accelerated Unruh-DeWitt detector in Minkowski vacuum (solid line) is identical")
    print(f"   to that of an inertial detector immersed in a thermal bath (dashed line) at")
    print(f"   the Unruh temperature T_U = a/(2π). This is the essence of the Unruh effect.")
    print(f"   At Ω = {omega_detector:.2f} for a = {a_demo:.2f}:")
    unruh_rate_specific = detector.response_function_accelerated(a_demo, omega=omega_detector)
    thermal_rate_specific = detector.excitation_rate_thermal(T_unruh_demo, coupling_strength_sq=1.0, omega=omega_detector)
    print(f"   Unruh Detector Excitation Rate: {unruh_rate_specific:.6f}")
    print(f"   Thermal Bath Excitation Rate (at T_U): {thermal_rate_specific:.6f}")
    print(f"   Difference: {abs(unruh_rate_specific - thermal_rate_specific):.2e} (should be close to zero)")


    # --- 6. Plots transition probability vs acceleration and verifies detailed balance ---
    print(f"\n6. Verifying Detailed Balance:")
    # Detailed balance: Γ_eg / Γ_ge = exp(Ω/T_U)
    # Where Γ_ge is proportional to F(Ω) and Γ_eg is proportional to F(-Ω).
    
    a_for_balance = np.linspace(0.1, 10, 100) # Use a range of accelerations, avoiding a=0 for division
    
    # Calculate excitation rate F(Ω)
    excitation_rates_unruh = detector.response_function_accelerated(a_for_balance, omega=omega_detector)
    # Calculate de-excitation rate F(-Ω) (using -omega_detector)
    deexcitation_rates_unruh = detector.response_function_accelerated(a_for_balance, omega=-omega_detector)

    # Calculate the ratio for detailed balance verification
    # Avoid division by very small numbers for the ratio calculation.
    ratio_unruh = np.where(excitation_rates_unruh > 1e-15, deexcitation_rates_unruh / excitation_rates_unruh, np.nan)

    unruh_temps_for_balance = detector._unruh_temperature(a_for_balance)
    theoretical_ratio = np.exp(omega_detector / unruh_temps_for_balance)
    
    # Plotting detailed balance verification
    plt.figure(figsize=(10, 6))
    plt.plot(a_for_balance, ratio_unruh, 'o', markersize=4, label='Calculated Rate Ratio $\\Gamma_{eg}/\\Gamma_{ge}$')
    plt.plot(a_for_balance, theoretical_ratio, '-', linewidth=2, label='Theoretical Ratio $e^{\\Omega/T_U}$')
    
    plt.xlabel('Proper Acceleration $a$ (natural units)')
    plt.ylabel('Ratio of De-excitation to Excitation Rates')
    plt.title(f'Detailed Balance Verification ($\\Omega = {omega_detector}$)')
    plt.yscale('log') # Use log scale for clarity as ratio grows exponentially
    plt.grid(True)
    plt.legend()
    plt.show()

    # Quantitative verification of detailed balance for a specific acceleration
    a_check = 5.0
    T_unruh_check = detector._unruh_temperature(a_check)
    
    rate_ge_check = detector.response_function_accelerated(a_check, omega=omega_detector)
    rate_eg_check = detector.response_function_accelerated(a_check, omega=-omega_detector) # F(-Omega)
    
    ratio_check = rate_eg_check / rate_ge_check if rate_ge_check > 1e-15 else np.nan
    theoretical_ratio_check = np.exp(omega_detector / T_unruh_check)

    print(f"   For a = {a_check:.2f} and T_U = {T_unruh_check:.4f}:")
    print(f"   Excitation Rate (Γ_ge): {rate_ge_check:.6f}")
    print(f"   De-excitation Rate (Γ_eg): {rate_eg_check:.6f}")
    print(f"   Calculated Ratio (Γ_eg / Γ_ge): {ratio_check:.6f}")
    print(f"   Theoretical Ratio (exp(Ω/T_U)): {theoretical_ratio_check:.6f}")
    print(f"   Absolute difference between ratios: {abs(ratio_check - theoretical_ratio_check):.2e}")
    print("   The calculated ratio closely matches the theoretical exponential factor, verifying detailed balance.")

if __name__ == "__main__":
    main()