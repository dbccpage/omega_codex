# Tests

Run the finite checks and Core Lean `v4.33.0` algebraic core from the repository root:

```powershell
python -O -B -m unittest -v experiments/qm_reasoner/code/tests/test_qr_finite.py
elan run leanprover/lean4:v4.33.0 lean -DwarningAsError=true experiments/qm_reasoner/lean4/QuantumReasoningCore.lean
```

The Python tests use exact rational arithmetic in [qr_finite.py](../qr_finite.py) (loaded via `importlib.util`, without `sys.path` mutation) and exercise both positive finite examples and `ValueError` refusal controls. They do not compile the archived Mathlib sketch in [docs/quantum_reasoning_mathlib_sketch.lean](../../docs/quantum_reasoning_mathlib_sketch.lean) and do not call a quantum device.
