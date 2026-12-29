# LGGR III checks

Run these commands from the paper directory. The repository root pins
Lean 4.35.0. This checkout uses a standalone Lean file.

## Lean

    lean -DwarningAsError=true lean4/LGGRIII.lean

The [claim map](lean_claim_map.md) lists the mathematical scope.
To inspect the dependency reports for two central results, use a
temporary output directory.

```bash
out=$(mktemp -d)
lean -o "$out/LGGRIII.olean" lean4/LGGRIII.lean
LEAN_PATH="$out" lean --stdin <<'LEAN'
import LGGRIII
#print axioms LGGR3.quotient_descent_iff
#print axioms LGGR3.transport_exists_iff
LEAN
```

## Finite Python checks

Use Python 3.11 or later with pytest installed.

```bash
PYTHONPATH=code python -m pytest -q code/tests/test_lean_claims.py code/tests/test_epk_gtla_overlay_core.py code/tests/test_invasive_injections.py
PYTHONPATH=code python -c 'from byte_order_transport import scan_domain; print(scan_domain())'
```

The scan returns 256 direct passes, 65,536 passes after transport and
a direct failure fraction of 255/256. These checks do not require a
notebook, a publication archive or a TeX installation.
