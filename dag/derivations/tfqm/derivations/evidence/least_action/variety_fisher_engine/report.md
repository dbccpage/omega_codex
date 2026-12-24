# Report: exact finite variety of Smolin 2015 in one dimension, in Rust

AuthorityEffect: None.

Status: AI-drafted, awaiting human review.

## What was built

The crate `tfqm_variety_fisher` (`code/rust/sciences/physics/quantum_physics/verification/gleason_checks/lib.rs`) computes the variety of L. Smolin, "Quantum mechanics and the principle of maximal variety", arXiv:1506.02938v1 (2015). It uses eqs. 6 to 12 and 24 to 26, works in one dimension, and takes N points with rational coordinates. All arithmetic is exact rational; there is no floating point.

The source leaves three things open. Each is a declared parameter of the crate, and each has an admission row:

- **Which k the inner sum of eq. 9 runs over.** K1 skips k = i and k = j, as eq. 12 does. K2 keeps those k and drops the undefined view. K3 keeps every k and sets the undefined view to 0.
- **The value of the cutoff function at distance exactly R.** Under C0 it is 0; under C1 it is 1. The case R = infinity is also run.
- **The normalisation A.** The crate reports V/A.

## Results

**Few points: section 4's sentences against the computed values**

| Source sentence | K1 | K2 and K3 |
|---|---|---|
| N = 1: "no confusion possible and no quantum potential" | V/A = 0 | V/A = 0 |
| N = 2: "A single pair would have no quantum potential, as that is a three body interaction." | Holds: V/A = 0 for every distance and cutoff | Does not hold: V/A = 1/(2 D^2) at distance D below R |
| N = 3: "At this point the quantum potential enters." | V/A varies with the positions | V/A varies with the positions |

At N = 3 the computation does not decide whether the varying term is Bohm's quantum potential, because eq. 31 is a limit statement (admission S-QP-IDENT).

**Pair identity at R = infinity in d = 1**

- K1 gives V/A = 4(N-2)/N^3 times the sum over i < j of 1/D_ij^2.
- K2 and K3 give 4(N-1)/N^3 times the same sum.
- This is a hand proof, checked exactly by tests. With a finite R the value is not a sum of pair terms.

**Eq. 56 (N = 3)**

- As transcribed, eq. 56 does not equal V/A.
- Read with every term squared and every sign plus, it equals (27/2) V/A under K1 at R = infinity, on the printed configurations.

**Growth with N**

These are observations on seven values of N, not a limit. The crate computes them in the summary block of `table_output.txt` for the declared families F0 (uniform on [0, 1)) and F1 (rho = 1/(2 sqrt x) on [1, 4]), N = 8 to 512:

- In all 30 series (family, R scaling, reading, cutoff), V_N/A increases strictly at every step. Only 17 of the 30 have distinct values: K2 and K3 agree throughout, and some cutoff settings coincide.
- V_512/V_256 lies strictly between 3/2 and 5/2 in every series.
- |V_N/A - eq. 30 bracket| is larger at N = 512 than at N = 8 in every series. This raw gap is an observation, not the renormalised gap that S-GAP names.
- Under the paper's own scaling R = r'/N (eq. 26), the bracket 1/R^2 - Fisher grows like N^2/9 and outgrows V_N/A.
- With A independent of N, no tabulated series approaches the eq. 30 bracket.

**Closed form and bound for F0, K1, R = infinity**

- V/A = 4(N-2)/N times the sum over m = 1..N-1 of (N-m)/m^2. Tests check it against the triple sum and the O(N^2) rearrangement.
- V/A >= 4(N-1)(N-2)/N for every N, from the m = 1 term.
- The limit (V/A)/N -> 2 pi^2/3 is not computed or proved here (admission S-ASYM, layer CS, OPEN).

**Fisher integral**

- F1 gives 7/96. This was derived by hand and checked independently with SymPy by the reviewer.
- F0 gives 0, taken between the end points of the support (admission S-BOUNDARY).

## Files

| File | What it is |
|---|---|
| `README.md` | Readings, reruns, the table of source sentences, growth with N, and what is not claimed. |
| `admissions.json` | 21 rows. Steps that stay finite have layer null. S-INT, S-RSCALE, S-FAMILIES, S-BOUNDARY, S-EQ30 and S-ASYM have layer CS. S-GAP and S-QP-IDENT have layer CS_Q and mark OracleNeeded(Convergence). |
| `table_output.txt` | Output of `render_declared_table`: decisions for N = 1, 2, 3, the tables for N = 8 to 512, and the summary block. |
| `mutation_receipt.json` | The coder's 14-mutant campaign (14 killed). A test compares it byte for byte. |

## Review

An independent adversarial review ran in three rounds.

- **Second round.** The reviewer recomputed the following with their own exact Python code, and all of it matched: the pair identity on five configurations, the N = 2 values, the Fisher integral, 120 table rows for N <= 64, and the F0 rows for every N.
- **What the second round found:**
  - one reachable panic: `render_table(&[0], ...)` divided by zero before refusing;
  - stale test names in two admission rows;
  - 7 surviving mutants out of 16.
- **Third round.** All of these were fixed:
  - N = 0 and N > 4096 are refused before any arithmetic;
  - tests were added for each survivor;
  - the growth summary and the closed form were added.

The orchestrator reran the default tests after the fix round: 27 passed and 2 ignored. The coder reran the ignored tests, the full table and the triple sum up to N = 64, and both passed.

**Grade: L4C.** The gates are G1 C, G2 B, G3 C, G4 B and G5 C. The reviewer measured G5 with lizard: maximum cyclomatic complexity 12 and nesting 4, which supports B, so C is conservative.

## Limits

- The source was read from a text extraction of the arXiv PDF, not from the published version.
- Freedom from panics is argued in comments and tested at every refusal, not proved.
- `variety()` is cubic in time and has no resource bound below 4096 points.
- No bound, rate or convergence statement is proved (S-GAP, S-ASYM). The S-GAP target is the renormalised gap |-(hbar^2/8m)(Z_V(N) V_N - C_R) - (hbar^2/8m) integral (grad rho)^2/rho| with Z_V(N), C_R, the map to rho, the cutoff scaling and the boundary hypotheses declared; this package fixes none of them.
