# Discrete Deformation Algebra (DDA) & Algorithm Prime Demo Package

**Series:** `008_engine_runtime` / `_demos/omega_discreate_deformation_algebra`  
**AuthorityEffect:** `None`  
**Layout:** Flat package containing DDA and Algorithm Prime demo code, tests, and foundational derivation text documents.

---

## Overview

This directory contains the Python reference implementations and dialectical derivation text files for Discrete Deformation Algebra (DDA) and Algorithm Prime (000–002):

### Code Modules
* **`dda.py`**: Core `DdaTraceEngine` step-receipt emitter and DDA tape logger.
* **`dda_demos.py`**: Standard DDA minimal scenario demos (1–8), including boundary cancellation, local-green/global-red, closed survivors, detector collapse, scale descent, and Round 9 firewall demos.
* **`round9.py`**: Round 9 Red Team Audit hard runtime invariants (closed diagnostic schema validation, monotone loss ledger pushforward, CODA re-entry `GlobalRunEnvelope` budget decay and trace-id containment).
* **`prime000.py`**: Algorithm Prime 000 packet builder and 11-slot declaration pipeline runner.
* **`cochain.py`**: Discrete coboundary complex ($d^0, d^1$), Helmholtz-Hodge decomposition, and $\Phi_1/\Gamma_2$ residual verdicts.
* **`dda_hodge_solver.py`**: Maurer-Cartan deformation controller ($d^1 \mu^0 + \mu^1 d^0 + \mu^1 \mu^0 = 0$).
* **`integer_lattice_solver.py`**: Integer coexact CVP lattice solver and $H^1(K;\mathbb{Z})$ torsion classifier.
* **`terminalizer.py`**: $\Phi_1/\Gamma_2$ trichotomy classifier.
* **`packets.py`**: `ProposalEnvelope`, `FidelityPacket`, and `ObstructionDescentPacket` types.
* **`pfp.py`**: Proposal Fidelity Protocol (PFP) frontend engine.
* **`lce.py`**: Local Cochain Extension (LCE) engine.
* **`types.py`**: Core 4-axis runtime enums (`DiagnosticClass`, `RoutingTerminal`, `AuthorityStatus`, `DdaLetter`, `CohomologicalStatus`).
* **`test_models.py`**: Co-located unit test suite.
* **`cli.py` / `__main__.py`**: Command-line interface for running DDA and Prime demos.

---

## Dialectical Derivation Text Files

* **`008_dda_first_principles_dialogue_synthesis.md`**: Master synthesis of the dialectical debate deriving DDA from homological algebra and discrete exterior calculus.
* **`008_dda_first_principles_dialogue_raw_text.md`**: Full dialectical transcript (Rounds 1–4, Passes 1–10).

---

## Running Demos & Tests

From repository root:

```powershell
$demos = "omega_engine/research/published/008_engine_runtime/_demos"
$env:PYTHONPATH = $demos

# Run unit tests
python -m unittest discover -s "$demos/omega_discreate_deformation_algebra" -p "test_*.py"

# Run DDA demos CLI
python -m omega_discreate_deformation_algebra dda-demos
python -m omega_discreate_deformation_algebra prime000
```
