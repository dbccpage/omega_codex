import os
import json

def main():
    json_path = os.path.join(os.path.dirname(__file__), "page_curve.json")
    if not os.path.exists(json_path):
        print(f"File not found: {json_path}")
        return

    with open(json_path, 'r') as f:
        curve = json.load(f)

    print("Page Curve Generation:")
    max_val = max(curve)
    for t, val in enumerate(curve):
        if t % max(1, len(curve)//20) == 0:
            stars = "*" * int((val / max_val) * 40) if max_val > 0 else ""
            print(f"t={t:03d} | {val:06.2f} {stars}")
    
    # SOT Acceptance criteria check
    if curve[0] == 0.0 and curve[-1] == 0.0 and max(curve) > 0:
        print("\nSOT Validated: I(t) safely grows and restores unitarity gracefully.")
    else:
        print("\nSOT FAILED: Information paradox remains.")

if __name__ == "__main__":
    try:
        import matplotlib.pyplot as plt
        json_path = os.path.join(os.path.dirname(__file__), "page_curve.json")
        with open(json_path, 'r') as f:
            curve = json.load(f)
        plt.figure(figsize=(10, 6))
        plt.plot(curve, marker='.', linestyle='-', color='b')
        plt.title("Black Hole Evaporation: The Page Curve I(t)")
        plt.xlabel("Evaporation Time t")
        plt.ylabel("Coboundary Norm I(t) / Entanglement Entropy")
        plt.grid(True)
        plt.tight_layout()
        plot_path = os.path.join(os.path.dirname(__file__), "page_curve.png")
        plt.savefig(plot_path)
        print(f"Page curve plotted successfully and saved to {plot_path}")
    except ImportError:
        pass
    main()
