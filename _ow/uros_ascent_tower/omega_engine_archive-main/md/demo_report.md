# Evaluated Path Kernels Report — DEMO

## Configuration
- **Trajectories (N)**: 1
- **Inference Temperature (Beta)**: 1.0
- **Random Seed**: 7

## Metric Table
| Metric | Value | Description |
| :--- | :--- | :--- |
| **LPR** (Joint Local Pass Rate) | 1.00000 | Percentage of paths passing all local validators |
| **GPR** (Global Pass Rate) | 0.00000 | Percentage of paths passing the global validator |
| **Avg $\Delta_{\mathrm{Eval}}$** (Evaluator Defect Mass) | -1.00000 | Difference between global and local verification rate |
| **NGD** (Negative Gluing Defect Rate) | 1.00000 | Rate of safety-critical hidden failures |
| **PGD** (Positive Gluing Defect Rate) | 0.00000 | Rate of rescue/global-only success effects |
| **ZDR** (Zero Defect Rate) | 0.00000 | Rate of local/global compositor agreement |
| **EGD** (Absolute Evaluator Defect Rate) | 1.00000 | Absolute rate of non-compositional failures |
| **RKE** (Residual Kernel Error) | N/A | Discrepancy between actual and estimated path kernel |
| **nRKE** (Normalized Residual Error) | N/A | Residual kernel error relative to actual kernel mass |
| **Avg Action Defect** | N/A | Cumulative cost composition deviation |

## Verification Check
- **Evaluator Defect Identity** (GPR - LPR = Avg $\Delta_{\mathrm{Eval}}$): **PASSED** (-1.00000 = -1.00000)
- **Unity Partition Check** (NGD + PGD + ZDR = 1.0): **PASSED** (1.00000 = 1.00000)
- **EGD Consistency Check** (EGD = NGD + PGD): **PASSED** (1.00000 = 1.00000)

> [!NOTE]
> Synthetic simulation results are for mathematical correctness checking of the path calculus only and do not represent empirical verification on real LLM trajectories.
