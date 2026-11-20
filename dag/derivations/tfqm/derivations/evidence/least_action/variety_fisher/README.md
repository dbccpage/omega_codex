# variety_fisher

Lean core port of `checks/independent/var-fisher-variation-is-bohm-potential.py`: the Euler-Lagrange
expression of the Fisher density k (D rho)^2 / rho, with k = hbar^2/8m, is Bohm's quantum potential
Q (Smolin 2015, arXiv:1506.02938, eqs. 31, 52).

Scope: ok1 (Fisher Euler-Lagrange expression = Q) holds for d = 1, 2, 3. ok2 and ok3 (the wave
residual) are proved for d = 1 and d = 3 only, and as implications from the Hamilton-Jacobi-with-Q
and continuity hypotheses (ok2) or from the classical equations (ok3), not as hypothesis-free
identities. The d = 2 wave statements are NOT PORTED.

- Source: `lean4/VarietyFisher.lean` (namespace `VarietyFisher`, imports `ClassicalActionWave`).
- `axioms.lean`: `#print axioms` for every declaration.
- `mutations/`: six false variants (`m1` to `m6`, each must fail) and `control.lean` (must compile).
- `admissions.json`: F-EL and F-RING, both OPEN.
- `report.md`: not written by this coder (the tooling refused the file); the report was returned
  in the hand-off message instead.

Compile (scratch directory T holding a copy of the ClassicalActionWave olean):

    LEAN_PATH=$T lean -o $T/VarietyFisher.olean lean4/VarietyFisher.lean
    LEAN_PATH=$T lean evidence/least_action/variety_fisher/axioms.lean
