"""
--- yaml
title: hc_load_bearing_beam_optimizer
file_name: hc_load_bearing_beam_optimizer.py
file_location: ~/anomalon/anomalon_kernel/application/engines/hardened_lambdas/hc_load_bearing_beam_optimizer.py
status: Goo
invariance_level: Tier 0
logic_system: Subobject Classifier (Omega)
substrate: Python
---
"""

import pandas as pd
import numpy as np
import matplotlib.pyplot as plt

# Custom exception for when no feasible beam is found
class NoFeasibleBeamFoundError(Exception):
    """Raised when no beam satisfies all structural and deflection constraints."""
    pass

def get_user_inputs() -> tuple[float, float, float]:
    """
    Accepts user-defined span length L (ft), uniform load w (lb/ft),
    and allowable deflection limit denominator (e.g., 360 for L/360).
    """
    print("--- Home Construction: Load-Bearing Beam Selection and Cost Optimization ---")
    print("Please provide the required design parameters.")

    while True:
        try:
            L_ft = float(input("\nEnter span length L (feet): "))
            if L_ft <= 0:
                raise ValueError
            break
        except ValueError:
            print("Invalid input. Please enter a positive number for span length.")

    while True:
        try:
            w_lb_per_ft = float(input("Enter uniform load w (pounds per linear foot): "))
            if w_lb_per_ft < 0:
                raise ValueError
            break
        except ValueError:
            print("Invalid input. Please enter a non-negative number for uniform load.")

    while True:
        try:
            deflection_ratio = float(input("Enter allowable deflection limit denominator (e.g., 360 for L/360): "))
            if deflection_ratio <= 0:
                raise ValueError
            break
        except ValueError:
            print("Invalid input. Please enter a positive number for the deflection ratio (e.g., 360).")

    return L_ft, w_lb_per_ft, deflection_ratio

def load_beam_data() -> pd.DataFrame:
    """
    Loads a dataset of candidate beam sections from a CSV.
    Properties are assumed to be in consistent units for calculations (e.g., inches, pounds).

    Expected CSV columns:
    - Beam_ID: Unique identifier (e.g., 'W8x10_A992')
    - Material_Type: (e.g., 'Wood', 'LVL', 'Steel')
    - Nominal_Size: (e.g., '2x8', 'W8x10')
    - I_in4: Moment of Inertia in in^4
    - S_in3: Section Modulus in in^3
    - Modulus_of_Elasticity_psi: Modulus of Elasticity in psi (pounds per square inch)
    - Allowable_Stress_psi: Allowable Bending Stress in psi
    - Cost_per_foot_usd: Cost per linear foot in USD
    - Material_Density_lb_per_ft3: Material density in pounds per cubic foot (optional, not used in current calculations)

    Example CSV content:
    Beam_ID,Material_Type,Nominal_Size,I_in4,S_in3,Modulus_of_Elasticity_psi,Allowable_Stress_psi,Cost_per_foot_usd,Material_Density_lb_per_ft3
    2x8_DFL_No2,Wood,2x8,53.5,13.5,1600000,1450,3.50,34
    2x10_DFL_No2,Wood,2x10,98.9,21.4,1600000,1450,4.50,34
    2x12_DFL_No2,Wood,2x12,177.0,29.5,1600000,1450,6.00,34
    1.75x9.5_LVL_1.8E,LVL,1.75x9.5,119.0,25.1,1800000,2600,7.00,40
    1.75x11.875_LVL_1.8E,LVL,1.75x11.875,244.0,41.1,1800000,2600,9.50,40
    1.75x14_LVL_2.0E,LVL,1.75x14,408.0,58.3,2000000,2800,12.00,40
    W8x10_A992,Steel,W8x10,32.5,8.16,29000000,33000,18.00,490
    W10x12_A992,Steel,W10x12,69.4,13.9,29000000,33000,22.00,490
    W12x14_A992,Steel,W12x14,88.0,14.7,29000000,33000,26.00,490
    W14x22_A992,Steel,W14x22,199.0,28.3,29000000,33000,35.00,490
    Glulam_3.5x15_2.0E,Glulam,3.5x15,1054.0,140.5,2000000,2400,18.00,36
    """
    # Using StringIO for demonstration to avoid external file dependency
    # In a real application, replace this with pd.read_csv('beams.csv')
    from io import StringIO
    csv_data = StringIO("""
Beam_ID,Material_Type,Nominal_Size,I_in4,S_in3,Modulus_of_Elasticity_psi,Allowable_Stress_psi,Cost_per_foot_usd,Material_Density_lb_per_ft3
2x8_DFL_No2,Wood,2x8,53.5,13.5,1600000,1450,3.50,34
2x10_DFL_No2,Wood,2x10,98.9,21.4,1600000,1450,4.50,34
2x12_DFL_No2,Wood,2x12,177.0,29.5,1600000,1450,6.00,34
1.75x9.5_LVL_1.8E,LVL,1.75x9.5,119.0,25.1,1800000,2600,7.00,40
1.75x11.875_LVL_1.8E,LVL,1.75x11.875,244.0,41.1,1800000,2600,9.50,40
1.75x14_LVL_2.0E,LVL,1.75x14,408.0,58.3,2000000,2800,12.00,40
W8x10_A992,Steel,W8x10,32.5,8.16,29000000,33000,18.00,490
W10x12_A992,Steel,W10x12,69.4,13.9,29000000,33000,22.00,490
W12x14_A992,Steel,W12x14,88.0,14.7,29000000,33000,26.00,490
W14x22_A992,Steel,W14x22,199.0,28.3,29000000,33000,35.00,490
Glulam_3.5x15_2.0E,Glulam,3.5x15,1054.0,140.5,2000000,2400,18.00,36
""")
    beams_df = pd.read_csv(csv_data)
    print("\n--- Candidate Beam Sections Loaded ---")
    print(beams_df[['Beam_ID', 'Material_Type', 'Nominal_Size', 'S_in3', 'I_in4', 'Cost_per_foot_usd']].to_string())
    return beams_df

def select_optimal_beam(L_ft: float, w_lb_per_ft: float, deflection_ratio: float, beams_df: pd.DataFrame) -> tuple[pd.Series, pd.DataFrame]:
    """
    Performs structural calculations (bending moment, required section modulus,
    deflection), filters beams based on stress and deflection limits, computes
    total costs, and returns the minimum-cost beam that satisfies all constraints.
    """
    L_in = L_ft * 12
    w_lb_per_in = w_lb_per_ft / 12

    print(f"\n--- Analysis for Span L = {L_ft:.2f} ft ({L_in:.2f} in) ---")
    print(f"Uniform Load w = {w_lb_per_ft:.2f} lb/ft ({w_lb_per_in:.2f} lb/in)")
    print(f"Allowable Deflection Limit: L/{deflection_ratio:.1f} = {L_ft/deflection_ratio:.4f} ft = {L_in/deflection_ratio:.4f} in")

    M_max_lb_in = (w_lb_per_in * L_in**2) / 8
    print(f"Maximum Bending Moment (M_max): {M_max_lb_in / 12:.2f} lb-ft ({M_max_lb_in:.2f} lb-in)")

    calc_beams_df = beams_df.copy()

    # Calculate required section modulus (S_req varies by beam due to Allowable_Stress_psi)
    calc_beams_df['S_req_in3'] = M_max_lb_in / calc_beams_df['Allowable_Stress_psi']

    # Filter beams based on bending stress limit (S_in3 >= S_req_in3)
    calc_beams_df['Pass_Stress'] = calc_beams_df['S_in3'] >= calc_beams_df['S_req_in3']

    allowable_deflection_in = L_in / deflection_ratio

    # Calculate actual deflection δ_max = 5wL^4/(384EI) for each beam
    calc_beams_df['Calculated_Deflection_in'] = np.where(
        (calc_beams_df['Modulus_of_Elasticity_psi'] * calc_beams_df['I_in4']) == 0,
        np.inf, # Assign infinity if denominator is zero
        (5 * w_lb_per_in * L_in**4) / \
        (384 * calc_beams_df['Modulus_of_Elasticity_psi'] * calc_beams_df['I_in4'])
    )

    # Filter beams based on deflection limit (δ_max <= allowable_deflection_in)
    calc_beams_df['Pass_Deflection'] = calc_beams_df['Calculated_Deflection_in'] <= allowable_deflection_in

    # Filter beams that satisfy BOTH stress and deflection limits
    feasible_beams = calc_beams_df[calc_beams_df['Pass_Stress'] & calc_beams_df['Pass_Deflection']].copy()

    if feasible_beams.empty:
        print("\n!!! No beams found that satisfy ALL structural and deflection constraints. !!!")
        print("Consider increasing beam sizes, using stronger materials, or re-evaluating design parameters.")
        # Show some top failing beams to give context
        print("\n--- Top 5 Beams Failing (Sorted by how close they might be to passing total cost) ---")
        failing_beams = calc_beams_df[~(calc_beams_df['Pass_Stress'] & calc_beams_df['Pass_Deflection'])].copy()

        # Temporarily calculate cost for sorting failing beams
        failing_beams['Total_Cost_USD'] = failing_beams['Cost_per_foot_usd'] * L_ft
        failing_beams_sorted = failing_beams.sort_values(by='Total_Cost_USD').head(5)

        if not failing_beams_sorted.empty:
            print(failing_beams_sorted[[
                'Beam_ID', 'Material_Type', 'S_in3', 'S_req_in3',
                'Calculated_Deflection_in', 'Pass_Stress', 'Pass_Deflection',
                'Total_Cost_USD'
            ]].to_string())
        raise NoFeasibleBeamFoundError("No beam found satisfying all constraints.")

    print(f"\n--- Feasible Beams Found (Meeting S >= S_req and Deflection <= L/{deflection_ratio:.1f}) ---")
    print(f"Allowable Deflection: {allowable_deflection_in:.4f} in")

    # Compute total material cost for each feasible option
    feasible_beams['Total_Cost_USD'] = feasible_beams['Cost_per_foot_usd'] * L_ft

    # Return the minimum-cost beam
    min_cost_beam = feasible_beams.sort_values(by='Total_Cost_USD').iloc[0]

    print("\n--- Summary of All Feasible Beams (Sorted by Total Cost) ---")
    print(feasible_beams[[
        'Beam_ID', 'Material_Type', 'Nominal_Size', 'S_in3', 'S_req_in3',
        'Calculated_Deflection_in', 'Total_Cost_USD'
    ]].sort_values(by='Total_Cost_USD').to_string())

    print("\n--- Optimal Beam Selected (Minimum Cost) ---")
    print(f"Beam ID: {min_cost_beam['Beam_ID']}")
    print(f"Material Type: {min_cost_beam['Material_Type']}")
    print(f"Nominal Size: {min_cost_beam['Nominal_Size']}")
    print(f"Moment of Inertia (I): {min_cost_beam['I_in4']:.2f} in^4")
    print(f"Section Modulus (S): {min_cost_beam['S_in3']:.2f} in^3 (Required S: {min_cost_beam['S_req_in3']:.2f} in^3)")
    print(f"Modulus of Elasticity (E): {min_cost_beam['Modulus_of_Elasticity_psi'] / 1e6:.2f} Mpsi")
    print(f"Allowable Stress (σ_allow): {min_cost_beam['Allowable_Stress_psi']:.2f} psi")
    print(f"Calculated Deflection (δ_max): {min_cost_beam['Calculated_Deflection_in']:.4f} in (Allowed: {allowable_deflection_in:.4f} in)")
    print(f"Total Material Cost: ${min_cost_beam['Total_Cost_USD']:.2f}")

    return min_cost_beam, feasible_beams.sort_values(by='Total_Cost_USD')

def plot_deflection_vs_span(top_beams_df: pd.DataFrame, initial_L_ft: float, initial_w_lb_per_ft: float, deflection_ratio: float):
    """
    Plots deflection vs. span for the top 3 cheapest valid beams and the
    allowable deflection limit.
    """
    if top_beams_df.empty:
        print("No feasible beams to plot.")
        return

    plot_beams = top_beams_df.head(min(3, len(top_beams_df)))

    min_L_ft = max(1, initial_L_ft * 0.8)
    max_L_ft = initial_L_ft * 1.2
    span_range_ft = np.linspace(min_L_ft, max_L_ft, 100)
    L_in_range = span_range_ft * 12 # Convert span range to inches
    w_lb_per_in = initial_w_lb_per_ft / 12 # Uniform load w (lb/in) is constant for the plot

    plt.figure(figsize=(12, 8))

    # Plot the allowable deflection line, which also changes with span (L/ratio)
    allowable_deflection_in_range = L_in_range / deflection_ratio
    plt.plot(span_range_ft, allowable_deflection_in_range, 'k--',
             label=f'Allowable Deflection (L/{deflection_ratio:.1f})')

    for _, beam in plot_beams.iterrows():
        # Calculate deflection for each point in the span range
        deflection_in_range = np.where(
            (beam['Modulus_of_Elasticity_psi'] * beam['I_in4']) == 0,
            np.inf, # Assign infinity if denominator is zero
            (5 * w_lb_per_in * L_in_range**4) / \
            (384 * beam['Modulus_of_Elasticity_psi'] * beam['I_in4'])
        )

        plt.plot(span_range_ft, deflection_in_range,
                 label=f"{beam['Beam_ID']} (Cost: ${beam['Cost_per_foot_usd']:.2f}/ft)")

    plt.title(f'Beam Deflection vs. Span Length for Uniform Load w={initial_w_lb_per_ft:.1f} lb/ft')
    plt.xlabel('Span Length (feet)')
    plt.ylabel('Deflection (inches)')
    plt.grid(True, linestyle='--', alpha=0.7)
    plt.legend()
    # Highlight the original design span
    plt.axvline(x=initial_L_ft, color='r', linestyle=':', label=f'Original Span L={initial_L_ft:.1f} ft')
    plt.tight_layout()
    plt.show()

if __name__ == "__main__":
    try:
        L_ft, w_lb_per_ft, deflection_ratio = get_user_inputs()
        beams_df = load_beam_data()

        optimal_beam, feasible_beams_sorted = select_optimal_beam(L_ft, w_lb_per_ft, deflection_ratio, beams_df)

        plot_deflection_vs_span(feasible_beams_sorted, L_ft, w_lb_per_ft, deflection_ratio)

    except NoFeasibleBeamFoundError as e:
        print(f"\nError: {e}")
    except Exception as e:
        print(f"\nAn unexpected error occurred: {e}")