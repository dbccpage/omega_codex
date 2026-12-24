# Evaluated Path Kernels (EPK)

Evaluated Path Kernels is a tests-first finite reliability harness for measuring when local agent validators fail to compose into global success.

It does not run agents.  
It does not call models.  
It does not train models.  
It does not validate benchmark claims.

It computes gluing defects, kernel residuals, and local/global reliability gaps from normalized finite trajectory records.

## Installation

From the repository root, activate the repository virtual environment and expose the repository root on `PYTHONPATH`.

PowerShell:

```powershell
$env:PYTHONPATH="."
```

Unix shell:

```bash
export PYTHONPATH=.
```

## Canonical Demo

The CLI demo begins with the canonical single-path hidden failure:

```
E_1 = 1,  E_2 = 1,  E_g = 0
```

Both local validators pass; the global validator fails. This is the minimal demonstration of a negative gluing defect.

Run:

```bash
python -m epk.cli demo
```

Expected output:

```text
Running canonical single-path failure:
LPR: 1.000
GPR: 0.000
AvgDelta: -1.000
NGD: 1.000
PGD: 0.000
ZDR: 0.000
EGD: 1.000
GPR-LPR: -1.000
```

This validates the evaluator defect identity:

```
GPR - LPR = AvgDelta
```

## Synthetic Examples

Synthetic examples are diagnostic fixtures for validating the finite calculus. They are not empirical evidence about real LLM agents.

Run SWE, HWE, and tau-style synthetic examples:

```bash
python -m epk.cli simulate swe --n 1000 --beta 1.0 --seed 7
python -m epk.cli simulate hwe --n 1000 --beta 1.0 --seed 7
python -m epk.cli simulate tau --n 1000 --beta 1.0 --seed 7
```

Run activation-density and PoE/MoE synthetic examples:

```bash
python -m epk.cli simulate activation --seed 7
python -m epk.cli simulate poe-moe --seed 7
```

Sampled synthetic simulations report local/global pass and evaluator gluing metrics only.
RKE/nRKE are omitted unless actual and estimated kernel data are supplied by an exact boundary-product fixture or another explicitly labeled kernel source.

## Running Tests

```bash
python -m pytest -v omega_engine/products/anomalon_ai_agents_epk/tests
```

## Required Invariants

Every metric report must satisfy all three identities:

**Evaluator defect identity:**
```
GPR - LPR = E[Delta_Eval]
```

**Defect unity partition:**
```
NGD + PGD + ZDR = 1
```

**EGD consistency:**
```
EGD = NGD + PGD
```

POC0 is accepted only when all tests pass, the canonical demo produces the expected output, and generated reports validate these identities.
