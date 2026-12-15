"""
--- yaml
title: cr_tumor_growth_fitting
file_name: cr_tumor_growth_fitting.py
file_location: ~/anomalon/anomalon_kernel/application/engines/hardened_lambdas/cr_tumor_growth_fitting.py
status: Goo
invariance_level: Tier 0
logic_system: Subobject Classifier (Omega)
substrate: Python
---
"""

import pandas as pd
import numpy as np
import matplotlib.pyplot as plt
from scipy.optimize import curve_fit, OptimizeWarning
from scipy.integrate import solve_ivp
from sklearn.metrics import r2_score
import warnings
from typing import Dict, List, Tuple, Callable, Any, Optional

# --- Global Warning Suppression (Contextualized) ---
# Will be used with `warnings.catch_warnings` for specific noisy functions.

# --- 1. Synthetic Data Generation (for demonstration) ---
def generate_synthetic_data(num_patients: int = 5, filepath: str = 'tumor_data.csv') -> pd.DataFrame:
    """
    Generates synthetic longitudinal tumor volume data for multiple patients.
    Includes varying growth patterns and simulated treatment effects using ODEs for consistency.
    """
    data_records: List[Dict[str, Any]] = []
    np.random.seed(42)  # for reproducibility

    print(f"Generating synthetic data for {num_patients} patients...")

    for i in range(1, num_patients + 1):
        patient_id = f'Patient_{i}'
        # Vary number of time points per patient
        total_time = np.random.uniform(100, 200)
        time_points = np.sort(np.random.uniform(0, total_time, 10 + np.random.randint(-3, 4)))  # 7-13 measurements

        V0_base = np.random.uniform(50, 150)  # Initial volume

        # Choose a base growth model for synthetic data
        growth_type = np.random.choice(['exponential', 'logistic', 'gompertz'])

        if growth_type == 'exponential':
            r_base = np.random.uniform(0.015, 0.035)
            growth_func = lambda t, V0, r: V0 * np.exp(r * t)
            growth_params = {'V0': V0_base, 'r': r_base}
            # dV/dt for exponential growth
            def dVdt_base_exp(t: float, V: float, r: float) -> float:
                return r * V
            ode_growth_func = lambda t, V: dVdt_base_exp(t, V, r_base)

        elif growth_type == 'logistic':
            K_base = np.random.uniform(1000, 3000)
            A_base = (K_base / V0_base) - 1 if K_base / V0_base > 1 else 0.1 # Derived from V0 = K / (1+A), ensure A > 0
            r_base = np.random.uniform(0.02, 0.05)
            growth_func = lambda t, K, A, r: K / (1 + A * np.exp(-r * t))
            growth_params = {'K': K_base, 'A': A_base, 'r': r_base}
            # dV/dt for logistic growth
            def dVdt_base_log(t: float, V: float, K: float, r: float) -> float:
                return r * V * (1 - V / K)
            ode_growth_func = lambda t, V: dVdt_base_log(t, V, K_base, r_base)

        elif growth_type == 'gompertz':
            K_base = np.random.uniform(1500, 4000)
            r_base = np.random.uniform(0.02, 0.04)
            t0_base = np.random.uniform(50, 100)
            growth_func = lambda t, K, r, t0: K * np.exp(-np.exp(-r * (t - t0)))
            growth_params = {'K': K_base, 'r': r_base, 't0': t0_base}
            # dV/dt for Gompertz growth
            def dVdt_base_gomp(t: float, V: float, K: float, r: float) -> float:
                return r * V * np.log(K / np.maximum(V, 1e-6)) # Clamp V for log stability
            ode_growth_func = lambda t, V: dVdt_base_gomp(t, V, K_base, r_base)
        else:
            raise ValueError("Invalid growth type") # Should not happen with fixed choices

        volumes = np.array([growth_func(t, *growth_params.values()) for t in time_points])

        # Add realistic noise (proportional to volume)
        noise = np.random.normal(0, volumes * np.random.uniform(0.03, 0.07))  # 3-7% noise
        volumes = np.maximum(10, volumes + noise)  # Ensure volume is never too low

        # Simulate treatment effect for roughly half the patients, past a certain time
        if i % 2 == 0:
            t_treatment_sim = np.random.uniform(time_points.min() + 0.6 * (time_points.max() - time_points.min()), time_points.max() - 10)
            t_treatment_sim = np.clip(t_treatment_sim, time_points.min() + 20, time_points.max() - 10) # Ensure a reasonable range for treatment onset

            # Find the time point closest to or after simulated treatment onset
            treatment_idx = np.searchsorted(time_points, t_treatment_sim)
            
            if treatment_idx < len(time_points) and treatment_idx > 0: # Ensure there are data points after treatment and at least one before
                k_drug_sim = np.random.uniform(0.005, 0.02)

                # Use the volume at treatment onset (from pre-treatment model) as a starting point
                V_init_at_treatment = growth_func(t_treatment_sim, *growth_params.values())
                V_init_at_treatment = np.maximum(10.0, V_init_at_treatment) # Ensure positive start

                # Define the ODE for post-treatment simulation
                def dVdt_with_drug(t: float, V: float) -> float:
                    # Clamp V to prevent non-physical negative values or log(0)
                    V_clamped = np.maximum(V, 1e-6)
                    growth_rate = ode_growth_func(t, V_clamped) # Use the specific growth ODE
                    kill_rate = k_drug_sim * V_clamped
                    return growth_rate - kill_rate

                # Solve the ODE for the post-treatment phase
                # Ensure the time span covers all remaining observed time points after treatment onset
                t_span = (t_treatment_sim, time_points[-1])
                t_eval_sim = time_points[treatment_idx:]
                
                # If t_eval_sim is empty or t_span is invalid, skip simulation
                if len(t_eval_sim) > 0 and t_span[1] > t_span[0]:
                    sol = solve_ivp(dVdt_with_drug, t_span, [V_init_at_treatment], t_eval=t_eval_sim,
                                    method='RK45', rtol=1e-6, atol=1e-8)
                    if sol.success:
                        # Update volumes for the data points after treatment onset
                        for j, t_obs in enumerate(t_eval_sim):
                            simulated_v = sol.y[0][j]
                            # Add noise to the simulated volume for observed data points
                            volumes[time_points == t_obs] = np.maximum(10, simulated_v + np.random.normal(0, simulated_v * np.random.uniform(0.03, 0.07)))
                    else:
                        print(f"Warning: Synthetic ODE simulation failed for {patient_id} post-treatment. Using pre-treatment model.")

        for t, v in zip(time_points, volumes):
            data_records.append({'PatientID': patient_id, 'Time': t, 'Volume': v})

    df = pd.DataFrame(data_records)
    df.to_csv(filepath, index=False)
    print(f"Synthetic data '{filepath}' created successfully.")
    return df

# --- 2. Growth Model Definitions ---
def exponential_growth(t: np.ndarray, V0: float, r: float) -> np.ndarray:
    """Exponential Growth Model: V(t) = V0 * exp(r*t)"""
    return V0 * np.exp(r * t)

def logistic_growth(t: np.ndarray, K: float, A: float, r: float) -> np.ndarray:
    """Logistic Growth Model: V(t) = K / (1 + A * exp(-r*t))"""
    return K / (1 + A * np.exp(-r * t))

def gompertz_growth(t: np.ndarray, K: float, r: float, t0: float) -> np.ndarray:
    """Gompertz Growth Model: V(t) = K * exp(-exp(-r*(t - t0)))"""
    exponent_inner = -r * (t - t0)
    # Clip to avoid overflow/underflow for large positive/negative values of exp(exponent_inner)
    # np.exp(-700) is close to 0, np.exp(700) is large. The inner exp is negative, so clip it.
    exponent_inner = np.clip(exponent_inner, -50, 50) # -exp(50) is still -large, but -exp(-50) is -small
    return K * np.exp(-np.exp(exponent_inner))

# --- 3. Differential Equation for Treatment Simulation ---\
# --- 9. Brittle parameter handling in `ode_treatment_factory` ---
def ode_treatment_factory(growth_model_name: str, fitted_params: np.ndarray, param_names: List[str], k_drug: float) -> Callable[[float, float], float]:
    """
    Factory function to create a `dV/dt` function for `scipy.integrate.solve_ivp`.
    This ODE function combines the underlying growth model's rate with a drug kill term.
    dV/dt = growth_rate(V, params) - k_drug * V
    """
    params_dict = dict(zip(param_names, fitted_params))

    def dVdt_func(t: float, V: float) -> float:
        # Clamp V to prevent non-physical negative values or log(0) for calculations
        V_clamped = np.maximum(V, 1e-8) # Ensure V is always positive for log and division

        growth_rate: float
        if growth_model_name == 'Exponential':
            r_growth = params_dict['r']
            growth_rate = r_growth * V_clamped
        elif growth_model_name == 'Logistic':
            K_growth = params_dict['K']
            r_growth = params_dict['r']
            growth_rate = r_growth * V_clamped * (1 - V_clamped / K_growth)
        elif growth_model_name == 'Gompertz':
            K_growth = params_dict['K']
            r_growth = params_dict['r']
            # --- 4. Potential for `solve_ivp` instability with zero/negative volumes ---
            # Handled by V_clamped for log, and overall rate clamping for safety
            growth_rate = r_growth * V_clamped * np.log(K_growth / V_clamped)
        else:
            raise ValueError(f"Unsupported growth model for ODE treatment: {growth_model_name}")
        
        # Total rate includes drug effect
        total_rate = growth_rate - k_drug * V_clamped
        
        # If volume is extremely small and rate makes it negative, ensure it approaches 0 but not below
        if V <= 1e-7 and total_rate < 0:
            return total_rate # Allow it to become negative if it means stopping at ~0 or slightly below for numerical purposes
        elif V <= 1e-7 and total_rate > 0:
             return 0.0 # If V is effectively zero, it cannot grow spontaneously
        return total_rate

    return dVdt_func

# --- Helper Functions for Model Evaluation ---
def calculate_aic_bic(n: int, k: int, rss: float) -> Tuple[float, float]:
    """Calculate AIC and BIC given number of data points (n), parameters (k), and Residual Sum of Squares (rss)."""
    if n <= k: # Not enough data points to fit k parameters or degrees of freedom issue
        return np.inf, np.inf
    
    # Add a small epsilon to RSS/n to avoid log(0) for perfect fits (though unlikely)
    rss_per_n = rss / n
    if rss_per_n < 1e-10: # Avoid log of very small or zero number
        rss_per_n = 1e-10

    aic = 2 * k + n * np.log(rss_per_n)
    bic = k * np.log(n) + n * np.log(rss_per_n)
    return aic, bic

# --- Main Modeler Class ---
class TumorGrowthModeler:
    def __init__(self, filepath: str = 'tumor_data.csv'):
        """Initializes the modeler by loading data."""
        self.df = pd.read_csv(filepath)
        self.patients = self.df['PatientID'].unique()
        self.results: Dict[str, Any] = {} # Stores fitting, evaluation, and bootstrap results per patient

    def fit_and_evaluate_patient(self, patient_id: str) -> Optional[Dict[str, Any]]:
        """
        Fits competing growth models to a single patient's data and evaluates them.
        """
        patient_data = self.df[self.df['PatientID'] == patient_id].sort_values('Time')
        time = patient_data['Time'].values
        volume = patient_data['Volume'].values
        n_data_points = len(time)

        if n_data_points < 2:
            print(f"Skipping {patient_id}: Not enough data points ({n_data_points}) for fitting.")
            self.results[patient_id] = {'error': 'Not enough data points'}
            return None

        patient_results: Dict[str, Any] = {'data': patient_data.copy(), 'models': {}}

        models_to_fit: Dict[str, Tuple[Callable, List[str]]] = {
            'Exponential': (exponential_growth, ['V0', 'r']),
            'Logistic': (logistic_growth, ['K', 'A', 'r']),
            'Gompertz': (gompertz_growth, ['K', 'r', 't0'])
        }

        # Dynamic initial guesses and bounds based on patient's data
        V0_init = volume[0] if volume[0] > 0 else 1.0 # Ensure V0 is positive
        max_V = np.max(volume)
        min_V_obs = np.min(volume)
        avg_time = np.mean(time)
        
        # Robust initial guesses for curve_fit
        initial_guesses: Dict[str, List[float]] = {
            'Exponential': [V0_init, 0.02], 
            'Logistic': [max_V * 1.5, max((max_V * 1.5 / V0_init) - 1, 0.1), 0.03], # K, A, r; A must be positive
            'Gompertz': [max_V * 1.5, 0.03, avg_time] 
        }

        # Parameter bounds to constrain the search space and prevent unphysical parameters
        bounds: Dict[str, Tuple[List[float], List[float]]] = {
            'Exponential': ([V0_init * 0.1, 0.001], [max_V * 5, 0.1]),
            'Logistic': ([max(max_V, min_V_obs*1.1), 0.01, 0.001], [max_V * 10, 1000, 0.1]), 
            'Gompertz': ([max(max_V, min_V_obs*1.1), 0.001, time[0]], [max_V * 10, 0.1, time[-1] + (time[-1]-time[0])/2]) 
        }

        for model_name, (model_func, param_names) in models_to_fit.items():
            try:
                p0 = initial_guesses[model_name]
                p_bounds = bounds[model_name]
                
                # Use warnings.catch_warnings contextually to suppress OptimizeWarning from curve_fit
                with warnings.catch_warnings():
                    warnings.simplefilter("ignore", OptimizeWarning)
                    params, pcov = curve_fit(model_func, time, volume, p0=p0, bounds=p_bounds, maxfev=10000)
                
                predicted_volume = model_func(time, *params)
                residuals = volume - predicted_volume
                rss = np.sum(residuals**2) # Residual Sum of Squares

                r_squared = r2_score(volume, predicted_volume)
                # --- 3. Arbitrary R-squared capping --- Removed
                
                n_params = len(params)
                aic, bic = calculate_aic_bic(n_data_points, n_params, rss)

                patient_results['models'][model_name] = {
                    'func': model_func,
                    'param_names': param_names,
                    'params': params,
                    'pcov': pcov,
                    'predicted_volume': predicted_volume,
                    'residuals': residuals,
                    'r_squared': r_squared,
                    'aic': aic,
                    'bic': bic,
                    'n_params': n_params, # Store for bootstrap and general info
                    'p0': p0, # Store initial guess for bootstrap
                    'bounds': p_bounds # Store bounds for bootstrap
                }
            except Exception as e:
                # print(f"Fitting {model_name} for {patient_id} failed: {e}")
                patient_results['models'][model_name] = {'error': str(e)}

        self.results[patient_id] = patient_results
        return patient_results

    def get_best_model(self, patient_id: str, criterion: str = 'aic') -> Tuple[Optional[str], Optional[Dict[str, Any]]]:
        """
        Determines the best model for a patient based on AIC or BIC. Lower values are better.
        """
        patient_results = self.results.get(patient_id)
        if not patient_results or 'error' in patient_results or not patient_results['models']:
            return None, None

        best_model_name: Optional[str] = None
        best_criterion_value: float = np.inf

        for model_name, model_data in patient_results['models'].items():
            if 'error' not in model_data:
                current_criterion_value = model_data.get(criterion)
                if current_criterion_value is not None and current_criterion_value < best_criterion_value:
                    best_criterion_value = current_criterion_value
                    best_model_name = model_name
        return best_model_name, patient_results['models'].get(best_model_name)

    # --- 5 & 6. Treatment Simulation ---
    def simulate_treatment(self, patient_id: str, model_name: str, treatment_onset_time: float, k_drug: float, sim_end_time: Optional[float] = None) -> Dict[str, np.ndarray]:
        """
        Simulates post-treatment tumor dynamics using an ODE solver.
        """
        patient_data_full = self.df[self.df['PatientID'] == patient_id].sort_values('Time')
        patient_data_fitted = self.results.get(patient_id)
        
        if not patient_data_fitted:
            raise ValueError(f"No fitted models for patient {patient_id}")

        model_info = patient_data_fitted['models'].get(model_name)
        if not model_info or 'error' in model_info:
            raise ValueError(f"Model {model_name} not successfully fitted for {patient_id}")

        growth_model_func = model_info['func']
        fitted_params = model_info['params']
        param_names = model_info['param_names'] # Get parameter names for the ODE factory
        time_data = patient_data_full['Time'].values
        
        # Determine initial volume for simulation at treatment_onset_time
        # Use the fitted model to predict V(t_T)
        V_init_treatment = growth_model_func(np.array([treatment_onset_time]), *fitted_params)[0]
        V_init_treatment = np.maximum(1.0, V_init_treatment) # Ensure positive starting volume

        if sim_end_time is None:
            # Simulate 50 days beyond the last observed data point or 100 days total after onset, whichever is larger
            sim_end_time = max(np.max(time_data) + 50, treatment_onset_time + 100) 

        # Create the specific ODE function for solve_ivp
        ode_func = ode_treatment_factory(model_name, fitted_params, param_names, k_drug)

        # Time span for ODE solver
        t_span = (treatment_onset_time, sim_end_time)
        t_eval = np.linspace(treatment_onset_time, sim_end_time, 200) # Evaluate at 200 points for smooth plot

        sol = solve_ivp(ode_func, t_span, [V_init_treatment], t_eval=t_eval, method='RK45', 
                        rtol=1e-6, atol=1e-8) # Increase precision for stability

        # Generate pre-treatment prediction for visualization up to onset time
        pre_treatment_times_plot = np.linspace(time_data.min(), treatment_onset_time, 100)
        pre_treatment_volumes_plot = growth_model_func(pre_treatment_times_plot, *fitted_params)
        
        # Ensure simulated volumes are not negative for plotting
        simulated_treatment_volumes = np.maximum(0.0, sol.y[0])

        return {
            'pre_treatment_times_plot': pre_treatment_times_plot,
            'pre_treatment_volumes_plot': pre_treatment_volumes_plot,
            'treatment_times': sol.t,
            'treatment_volumes': simulated_treatment_volumes
        }

    # --- 7. Bootstrap Resampling for Confidence Intervals ---
    def bootstrap_params(self, patient_id: str, model_name: str, n_bootstraps: int = 1000) -> Optional[Dict[str, Tuple[float, float]]]:
        """
        Performs bootstrap resampling to estimate parameter confidence intervals.
        """
        patient_data = self.df[self.df['PatientID'] == patient_id].sort_values('Time')
        time = patient_data['Time'].values
        volume = patient_data['Volume'].values

        model_info = self.results[patient_id]['models'].get(model_name)
        if not model_info or 'error' in model_info:
            print(f"Skipping bootstrap for {patient_id} - {model_name} due to fitting error.")
            return None

        model_func = model_info['func']
        param_names = model_info['param_names']
        
        # --- 5. Repetitive calculation of bounds for bootstrapping ---
        # Retrieve p0 and bounds from the original fit
        p0 = model_info['p0']
        p_bounds = model_info['bounds']

        bootstrapped_params: List[np.ndarray] = []
        data_indices = np.arange(len(time))
        failed_bootstraps = 0

        for _ in range(n_bootstraps):
            # Resample data points with replacement
            resample_indices = np.random.choice(data_indices, size=len(data_indices), replace=True)
            boot_time = time[resample_indices]
            boot_volume = volume[resample_indices]

            # Use warnings.catch_warnings contextually to suppress OptimizeWarning from curve_fit
            with warnings.catch_warnings():
                warnings.simplefilter("ignore", OptimizeWarning)
                try:
                    # Attempt to fit. If it fails, parameters for this bootstrap are skipped.
                    params_boot, _ = curve_fit(model_func, boot_time, boot_volume, p0=p0, bounds=p_bounds, maxfev=5000)
                    bootstrapped_params.append(params_boot)
                except Exception:
                    # --- 6. Silent failure of bootstrap fits ---
                    failed_bootstraps += 1
                    pass # Silently skip failed bootstrap fits

        if not bootstrapped_params:
            print(f"Warning: All {n_bootstraps} bootstrap fits failed for {patient_id} - {model_name}. Cannot estimate CIs.")
            return None
        elif failed_bootstraps > 0.2 * n_bootstraps: # Warn if more than 20% failed
            print(f"Warning: {failed_bootstraps}/{n_bootstraps} ({failed_bootstraps/n_bootstraps:.1%}) bootstrap fits failed for {patient_id} - {model_name}. CIs might be less reliable.")


        bootstrapped_params_arr = np.array(bootstrapped_params)
        
        param_cis: Dict[str, Tuple[float, float]] = {}
        for i, param_name in enumerate(param_names):
            # Calculate 95% confidence intervals from the distribution of bootstrapped parameters
            q2_5 = np.percentile(bootstrapped_params_arr[:, i], 2.5)
            q97_5 = np.percentile(bootstrapped_params_arr[:, i], 97.5)
            param_cis[param_name] = (q2_5, q97_5)
        
        return param_cis


    # --- 8. Visualization Functions ---
    def plot_patient_fits(self, patient_id: str) -> plt.Figure:
        """
        Plots observed data, fitted growth curves for all models, and their residuals.
        Returns the matplotlib Figure object.
        """
        patient_results = self.results.get(patient_id)
        if not patient_results or 'error' in patient_results:
            print(f"No results to plot for patient {patient_id}")
            return plt.figure() # Return an empty figure to prevent errors

        data = patient_results['data']
        time = data['Time'].values
        volume = data['Volume'].values

        fig, ax = plt.subplots(1, 2, figsize=(18, 6))

        # Plot 1: Model Fits
        ax[0].plot(time, volume, 'o', label='Actual Data', color='gray', markersize=6, alpha=0.8)
        ax[0].set_title(f'Patient {patient_id}: Tumor Growth Model Fits')
        ax[0].set_xlabel('Time (days)')
        ax[0].set_ylabel('Tumor Volume (arbitrary units)')
        
        metrics_text = f"Patient {patient_id} Model Metrics:\n"
        best_aic_model, _ = self.get_best_model(patient_id, criterion='aic')
        best_bic_model, _ = self.get_best_model(patient_id, criterion='bic')

        for model_name, model_data in patient_results['models'].items():
            if 'error' not in model_data:
                # Plot fits over a slightly denser range for smoother curves
                fit_line_time = np.linspace(time.min(), time.max(), 200)
                fit_line_volume = model_data['func'](fit_line_time, *model_data['params'])
                
                line_style = '-'
                line_width = 1.5
                if model_name == best_aic_model or model_name == best_bic_model:
                    line_style = '--' if model_name == best_aic_model and model_name == best_bic_model else '-'
                    line_width = 2.5
                
                ax[0].plot(fit_line_time, fit_line_volume, label=f'{model_name}', linestyle=line_style, linewidth=line_width)
                
                # Append to info text for summary
                metrics_text += (\
                    f"--- {model_name} ({'AIC Best' if model_name == best_aic_model else ''}{' BIC Best' if model_name == best_bic_model else ''})---\\n"\
                    f"  R²: {model_data['r_squared']:.3f}\\n"\
                    f"  AIC: {model_data['aic']:.1f}\\n"\
                    f"  BIC: {model_data['bic']:.1f}\\n"\
                    f"  Params: {', '.join(f'{n}={v:.2e}' for n, v in zip(model_data['param_names'], model_data['params']))}\\n"
                )
        
        ax[0].legend()
        ax[0].grid(True, linestyle='--', alpha=0.6)

        # Plot 2: Residuals
        ax[1].axhline(0, color='black', linestyle='--', linewidth=0.8)
        ax[1].set_title(f'Patient {patient_id}: Residuals')
        ax[1].set_xlabel('Time (days)')
        ax[1].set_ylabel('Residuals (Actual - Predicted)')

        for model_name, model_data in patient_results['models'].items():
            if 'error' not in model_data:
                ax[1].plot(time, model_data['residuals'], 'o', alpha=0.6, label=f'{model_name} Residuals', markersize=5)
        ax[1].legend()
        ax[1].grid(True, linestyle='--', alpha=0.6)

        # --- 8. Hardcoded text position and blocking plot display ---
        # Add overall metrics as text using fig.text with better positioning
        fig.text(0.02, 0.95, metrics_text, ha='left', va='top', fontsize=9, wrap=True,
                 bbox=dict(boxstyle="round,pad=0.5", fc="wheat", ec="b", lw=0.5, alpha=0.7), transform=fig.transFigure)
                 
        plt.tight_layout(rect=[0.15, 0, 1, 1]) # Adjust layout to make space for text on the left
        # plt.show() removed, return figure instead
        return fig

    # --- 8. Incomplete snippet for `plot_treatment_response` (Completed) ---
    def plot_treatment_response(self, patient_id: str, model_name: str, treatment_onset_time: float, k_drug_values: List[float], sim_end_time: Optional[float] = None) -> plt.Figure:
        """
        Visualizes the simulated tumor response under different drug efficacies (k_drug).
        Returns the matplotlib Figure object.
        """
        patient_data_results = self.results.get(patient_id)
        if not patient_data_results or not patient_data_results['models'].get(model_name) or 'error' in patient_data_results['models'][model_name]:
            print(f"Skipping treatment plot for {patient_id} - {model_name} (no fit found).")
            return plt.figure() # Return an empty figure

        fig, ax = plt.subplots(figsize=(10, 7))
        patient_data_full = self.df[self.df['PatientID'] == patient_id].sort_values('Time')
        ax.plot(patient_data_full['Time'], patient_data_full['Volume'], 'o', label='Observed Data', color='gray', alpha=0.8)

        # Plot pre-treatment baseline from the fitted model (up to treatment onset)
        model_info = patient_data_results['models'][model_name]
        fitted_params = model_info['params']
        growth_model_func = model_info['func']
        
        # Determine the earliest time point to start plotting the fitted curve
        min_plot_time = patient_data_full['Time'].min()
        
        pre_treatment_times = np.linspace(min_plot_time, treatment_onset_time, 100)
        pre_treatment_volumes = growth_model_func(pre_treatment_times, *fitted_params)
        ax.plot(pre_treatment_times, pre_treatment_volumes, 'k--', label=f'{model_name} (Pre-Treatment Fit)')

        # Mark treatment onset
        ax.axvline(treatment_onset_time, color='red', linestyle=':', label='Treatment Onset')

        colors = plt.cm.viridis(np.linspace(0, 1, len(k_drug_values))) # type: ignore

        for i, k_drug in enumerate(k_drug_values):
            sim_results = self.simulate_treatment(patient_id, model_name, treatment_onset_time, k_drug, sim_end_time)
            ax.plot(sim_results['treatment_times'], sim_results['treatment_volumes'], color=colors[i], 
                    label=f'k_drug={k_drug:.3f}')

        ax.set_title(f'Patient {patient_id}: Simulated Treatment Response ({model_name} Model)')
        ax.set_xlabel('Time (days)')
        ax.set_ylabel('Tumor Volume (arbitrary units)')
        ax.legend()
        ax.grid(True, linestyle='--', alpha=0.6)
        plt.tight_layout()
        # plt.show() removed, return figure instead
        return fig


# --- Main Execution Block ---
if __name__ == "__main__":
    # Generate synthetic data if not already present
    data_file = 'synthetic_tumor_data.csv'
    try:
        pd.read_csv(data_file)
        print(f"Using existing data file: {data_file}")
    except FileNotFoundError:
        generate_synthetic_data(num_patients=5, filepath=data_file)

    modeler = TumorGrowthModeler(filepath=data_file)

    all_figures: List[plt.Figure] = []

    for patient_id in modeler.patients:
        print(f"\n--- Processing {patient_id} ---")
        
        # 1. Fit and Evaluate
        results = modeler.fit_and_evaluate_patient(patient_id)
        if results is None:
            continue

        # 2. Get Best Model
        best_model_name, best_model_info = modeler.get_best_model(patient_id, criterion='aic')
        if best_model_name:
            print(f"Best model for {patient_id} (AIC): {best_model_name}")
            print(f"  Parameters: {best_model_info['params']}")
            print(f"  R²: {best_model_info['r_squared']:.3f}, AIC: {best_model_info['aic']:.1f}, BIC: {best_model_info['bic']:.1f}")
            
            # 3. Bootstrap Parameters for Best Model
            print(f"Bootstrapping parameters for {best_model_name}...")
            param_cis = modeler.bootstrap_params(patient_id, best_model_name, n_bootstraps=500)
            if param_cis:
                print(f"  95% Confidence Intervals for {best_model_name} parameters:")
                for param, (lower, upper) in param_cis.items():
                    print(f"    {param}: ({lower:.3e}, {upper:.3e})")
            
            # 4. Simulate Treatment for Best Model (if enough data points for a meaningful onset)
            if len(modeler.df[modeler.df['PatientID'] == patient_id]['Time']) > 5:
                # Find a suitable treatment onset time (e.g., 70% of max observed time)
                max_observed_time = modeler.df[modeler.df['PatientID'] == patient_id]['Time'].max()
                t_treatment_onset = np.random.uniform(max_observed_time * 0.5, max_observed_time * 0.8)
                t_treatment_onset = np.clip(t_treatment_onset, 10, max_observed_time - 10) # Ensure it's not too early or too late
                
                k_drug_test_values = [0.00, 0.005, 0.01, 0.02] # Varying drug efficacies
                print(f"Simulating treatment for {patient_id} with {best_model_name} model at t={t_treatment_onset:.1f} days...")
                try:
                    treatment_fig = modeler.plot_treatment_response(patient_id, best_model_name, t_treatment_onset, k_drug_test_values)
                    all_figures.append(treatment_fig)
                except ValueError as ve:
                    print(f"  Treatment simulation skipped for {patient_id}: {ve}")
            else:
                print(f"  Not enough data points for {patient_id} to meaningfully simulate treatment.")

        # 5. Plot Fits and Residuals
        fit_fig = modeler.plot_patient_fits(patient_id)
        all_figures.append(fit_fig)

    # Display all generated figures at the end
    plt.show()

    print("\nProcessing complete.")