# Evaluated Path Kernels Report — HWE

## Configuration
- **Trajectories (N)**: 10
- **Inference Temperature (Beta)**: 1.0
- **Random Seed**: 7

## Metric Table
| Metric | Value | Description |
| :--- | :--- | :--- |
| **LPR** (Joint Local Pass Rate) | 0.90000 | Percentage of paths passing all local validators |
| **GPR** (Global Pass Rate) | 0.60000 | Percentage of paths passing the global validator |
| **Avg $\Delta_{\mathrm{Eval}}$** (Evaluator Defect Mass) | -0.30000 | Difference between global and local verification rate |
| **NGD** (Negative Gluing Defect Rate) | 0.30000 | Rate of safety-critical hidden failures |
| **PGD** (Positive Gluing Defect Rate) | 0.00000 | Rate of rescue/global-only success effects |
| **ZDR** (Zero Defect Rate) | 0.70000 | Rate of local/global compositor agreement |
| **EGD** (Absolute Evaluator Defect Rate) | 0.30000 | Absolute rate of non-compositional failures |
| **RKE** (Residual Kernel Error) | 0.02024 | Discrepancy between actual and estimated path kernel |
| **nRKE** (Normalized Residual Error) | 0.50000 | Residual kernel error relative to actual kernel mass |
| **Avg Action Defect** | N/A | Cumulative cost composition deviation |

## Verification Check
- **Evaluator Defect Identity** (GPR - LPR = Avg $\Delta_{\mathrm{Eval}}$): **PASSED** (-0.30000 = -0.30000)
- **Unity Partition Check** (NGD + PGD + ZDR = 1.0): **PASSED** (1.00000 = 1.00000)
- **EGD Consistency Check** (EGD = NGD + PGD): **PASSED** (0.30000 = 0.30000)

> [!NOTE]
> Synthetic simulation results are for mathematical correctness checking of the path calculus only and do not represent empirical verification on real LLM trajectories.
