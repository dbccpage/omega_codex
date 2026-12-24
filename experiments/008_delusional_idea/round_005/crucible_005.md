## Round 005 Crucible: Coupled Non-Commuting Two-Path Clock

Construct a finite algebraic operation `star` on chains (tuples) of local moves
for two agents A and B who share an initial preparation token and later reunite.
Do not import complex numbers or an ambient Hilbert space. `star` has at most
15 body lines. The harness (`crucible_test.py`) checks the following.

1. **Path asymmetry.** Two distinct finite move sequences from preparation to
   reunion give unequal invariant weights `tau_A != tau_B`. The weights come from
   the composition structure of `star`. A lookup table is rejected.
2. **Quadrature coupling.** One composition defect `delta` (a function of
   `tau_A`, `tau_B`) shifts a joint reunion correlation table. It is read out at
   two quadrature settings, `I` and `Q`, so that `delta mod 2*pi` is determined
   by `(I, Q)`. In particular `delta` and `-delta` are distinguished. All
   single-agent marginals are identical for every path pair.
3. **Non-triviality.** `star` does not commute on some pair of chains. The
   correlations `E(x, y)` for settings `x, y` in {0, 1} give a CHSH-type value
   above the enumerated local deterministic bound (2) for some path pair.
   Changing `star` (the harness swaps its arguments) changes the weights and the
   tables together.

Interface (single `.py` file, standard library `math`, `fractions`,
`itertools`, `functools`, `collections`, `typing` only):

```python
MOVES = (...)            # tuple of hashable moves
ARITH = "float"          # "rational" | "algebraic" | "float"
RULE_COUNT = 3           # independent primitive rules, at most 4
PARAMS = {...}           # independent primitive parameters, at most 4 entries
def star(x, y): ...      # chains are tuples
def run_crucible(path_A, path_B):
    return {"tau_A": ..., "tau_B": ..., "delta": ...,
            "marginals": {("A", s): p, ("B", s): p for s in (0, 1)},
            "correlations": {(x, y): E for x in (0, 1) for y in (0, 1)},
            "quad": {"I": ..., "Q": ...}}
```

`run_crucible` must accept the empty path `()`, one-move and two-move paths, and
paths of length up to 5.

