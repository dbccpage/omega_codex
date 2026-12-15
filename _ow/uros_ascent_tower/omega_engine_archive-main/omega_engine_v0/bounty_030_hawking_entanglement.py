import os
import json
import math

def simulate_page_curve_island(initial_mass=100, g_n=1.0):
    """
    Simulates the Page curve calculation under the Island Formula paradigm.
    
    Returns:
    dict: Output mapping time steps `t` to computed values of naively computed radiation 
          entropy, the Bekenstein-Hawking bound, and the Island-corrected Page curve.
    """
    history = {
        "time": [],
        "S_naive": [],
        "S_bh": [],
        "S_page_true": []
    }
    
    # Let S_max be proportional to initial_mass^2 (Area)
    # For simplicity, we just use a linear approximation where area scales with remaining mass
    area_initial = initial_mass
    
    for t in range(0, initial_mass + 1):
        remaining_mass = max(0, initial_mass - t)
        
        # 1. Naive Hawking Radiation Bulk Entropy
        # S_bulk(R) grows as radiation is emitted
        s_naive_rad = t
        
        # 2. Bekenstein-Hawking Entropy Bound 
        # S_BH forms the area limit of the island's boundary ∂I
        s_area_bound = remaining_mass / (4 * g_n) if g_n > 0 else 0
        
        # 3. The Island Formula defines the true entanglement entropy:
        # S(R) = min(S_bulk(R), S_Area(∂I) + S_bulk(R U I))
        # Since S_bulk(R U I) ~ 0 for a fully evaporating black hole where I encapsulates the interior modes:
        s_page_true = min(s_naive_rad, s_area_bound)
        
        history["time"].append(t)
        history["S_naive"].append(s_naive_rad)
        history["S_bh"].append(s_area_bound)
        history["S_page_true"].append(s_page_true)
        
    return history

def register_lambda():
    """
    Registers this lambda in the intelligence registry.
    """
    lambda_metadata = {
        "id": "lambda_030_page_curve_island",
        "bounty": "BOUNTY_030",
        "description": "Simulates the Island Formula computing entanglement entropy bounding via Bekenstein-Hawking.",
        "path": __file__,
        "tags": ["FSP", "Topological Graph", "Sheaf Descent", "Hawking Paradigm", "AMPS Monogamy"]
    }
    
    registry_path = os.path.join(
        os.path.dirname(os.path.dirname(os.path.dirname(__file__))),
        ".intelligence", ".knowledge", ".hardened_lambdas", "lambda_registry.jsonl"
    )
    
    # Ensure directory
    os.makedirs(os.path.dirname(registry_path), exist_ok=True)
    
    # Append to JSONL
    with open(registry_path, "a") as f:
        f.write(json.dumps(lambda_metadata) + "\n")
        
    print(f"Registered Lambda: {lambda_metadata['id']}")

if __name__ == "__main__":
    result = simulate_page_curve_island(initial_mass=100)
    
    # Output numerical preview
    print("\\n--- Simulation of Island Formula (Page Curve) ---")
    print(f"{'Time':<10} | {'S_naive(R)':<15} | {'S_BH(Boundary)':<15} | {'S_TRUE (Island)':<15}")
    print("-" * 65)
    for i in range(0, len(result["time"]), 10):
        print(f"{result['time'][i]:<10} | {result['S_naive'][i]:<15.2f} | {result['S_bh'][i]:<15.2f} | {result['S_page_true'][i]:<15.2f}")
    
    try:
        import matplotlib.pyplot as plt
        plt.figure(figsize=(10, 6))
        plt.plot(result["time"], result["S_naive"], label="S_naive (Hawking/AMPS)", linestyle="--", color='red')
        plt.plot(result["time"], result["S_bh"], label="S_Bekenstein_Hawking (Area Bound)", linestyle="--", color='black')
        plt.plot(result["time"], result["S_page_true"], label="S_true (Island Formula)", linewidth=3, color='blue')
        
        plt.title("BOUNTY 030: Island Formula Emergence of the Page Curve")
        plt.xlabel("Evaporation Time / Emitted Quanta (t)")
        plt.ylabel("Entanglement Entropy S(R)")
        plt.legend()
        plt.grid(True)
        
        # Save output graphic loosely to results
        output_dir = os.path.dirname(__file__)
        plt_path = os.path.join(output_dir, "island_page_curve.png")
        plt.savefig(plt_path)
        print(f"\\n✅ Graphic rendered and saved to: {plt_path}")
    except ImportError:
        print("\\nmatplotlib not installed. Skipping rendering.")
        
    try:
        register_lambda()
    except Exception as e:
        print(f"Registry appending failed: {e}")
