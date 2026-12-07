# Tests

Run the finite checks from the repository root:

```powershell
python -m unittest experiments/qm_reasoner/code/tests/test_qr_finite.py
```

The tests use the rational arithmetic in [qr_finite.py](../qr_finite.py). They do not compile the Lean specification and they do not call a quantum device.
