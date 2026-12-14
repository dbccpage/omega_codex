# Fixture: the Triangle problem (logic — incompatible commitments)

**Domain:** logic — incompatible commitments hidden in locally valid arguments.
**Engine entry:** `omega_epistemic --problem triangle` → `engine::run_triangle`.
**Provider:** offline replay (script: `relax.which → relax-c23`, `commit.x1 → 1`).

## Three commitments

Three consultants each assert one XOR constraint over a shared vocabulary
{x1, x2, x3}:

- A1: `x1 XOR x2 = 1` (the two framings differ)
- A2: `x2 XOR x3 = 1` (the second and third readings differ)
- A3: `x3 XOR x1 = 1` (the third framing and the first differ)

Any **pair** of commitments is jointly satisfiable. All three together are
inconsistent: the left-hand sides XOR to 0 (each variable appears twice)
while the right-hand sides XOR to 1. This is the historical three-window
frustrated parity obstruction (ANA-003/ANA-004 claim `AC-03-01`) and the
LGGR local-green/global-red pattern (`AC-05-01`).

## Epistemic representation

- Contexts `c12`, `c23`, `c13` (pairs of variables, dim 4) and the global
  context `c123` (dim 8).
- Diagonal mixture over the support states of each argument
  (weights 1/3 each, support states 4 each; probabilities 1/12 per state).
- Coherent lift |psi> = (|s1> + |s2> + |s3>)/sqrt(6) with |s_i> the uniform
  superposition over support i (real amplitudes only — no invented phases).
- Protected queries: the three XOR observables (diagonal 0/1 projectors).

## Engine behavior (receipted)

1. Obstruction analysis: SAT core, F2 certificate [0,1,2] (XOR to 0 = 1),
   sheaf: no global section with local sections present.
2. Renormalization: forgetting x2 is REFUSED for XOR(x1,x2) and XOR(x2,x3)
   (relevance witnesses (0,0,0) vs (0,1,0)); XOR(x1,x3) preserved exactly.
3. Next question: "which constraint should be relaxed?" — the only question
   whose answers raise the live-branch count from 0 to 2.
4. After `relax-c23`: two live assignments (1,0,0) and (0,1,1); after
   `x1 = 1`: the unique verified assignment (1,0,0), with the counterfactual
   branch retained as an unresolved alternative.
