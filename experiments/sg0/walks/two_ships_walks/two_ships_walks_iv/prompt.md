# Walk prompt — Lemma 2.2: direct local proof of the half-density transport law for a general constraint frame change

**Status:** PROMPT ONLY — not run, no result claimed.
**AuthorityEffect: None.**
**Base:** main `d2b79bee6770311cbf397415fc5fae841e42bee3` (2027-01-01).
**Home:** `experiments/sg0/walks/two_ships_walks/two_ships_walks_iv/`
**Origin:** PR #1990 adversarial RGB review, finding R-13 (transport law proved
only for diagonal rescalings), as narrowed by the OpenResearch primary-source
audit "Attempt 1" (2027-01-01): the repaired law with `|det Λ|` has a reference
for configuration-dependent `Λ(q)` in Ferraro–Henneaux–Puchin, *On the
quantization of reducible gauge systems*, J. Math. Phys. 34 (1993)
2757–2778, Props. 5 & 7 — but that proof assumes a smooth quotient `Q/G`.
This walk proves the local intertwining identity **directly**, with no
quotient-manifold assumption, in this estate's own terms.

---

## The prompt (give this to the walk's agent, verbatim below the line)

You are completing exactly one lemma. Do not expand scope, do not start
another lemma, and do not promote the result beyond its stated hypotheses.

### Setting

Let `Q` be a smooth manifold (work in one coordinate chart; everything is
local), and let `v_1, …, v_m` be smooth vector fields on `Q` satisfying

    [v_a, v_b] = Σ_c f_ab^c v_c

for smooth structure functions `f_ab^c = −f_ba^c`. Define the trace
`t_a := Σ_c f_ac^c` and let `div` be the divergence with respect to a fixed
local volume form on `Q`. The (symmetric / half-density corrected) constraint
operators are

    D_a := v_a + (1/2)(div v_a + t_a),

acting on functions `ψ` (local half-densities, trivialized by the fixed
volume form).

Let `Λ : Q → GL(m, ℝ)` be an arbitrary smooth invertible matrix of functions
— **not** assumed diagonal, **not** assumed constant — and define the new
frame

    v'_a := Σ_b Λ_a^b v_b,     C' = Λ C.

### Lemma 2.2 (to prove)

With `f'`, `t'` the structure functions and trace of the primed frame,

    div(v'_a) + t'_a  =  Σ_b Λ_a^b (div v_b + t_b)  +  v'_a( ln |det Λ| )

identically, and consequently the intertwining identity holds:

    D'_a ( |det Λ|^{−1/2} ψ )  =  |det Λ|^{−1/2} Σ_b Λ_a^b ( D_b ψ )

for every smooth `ψ`. I.e. multiplication by `|det Λ|^{−1/2}` intertwines the
two presentations of the constraint operators.

### Required steps (each one checked, none skipped silently)

1. **Frame-change brackets.** Compute `[v'_a, v'_b]` from the definition and
   extract `f'_ab^c` explicitly in terms of `Λ`, `Λ^{−1}`, `f`, and first
   derivatives of `Λ`. Contract to get `t'_a`. The terms where a derivative
   falls on `Λ` are the ones the old diagonal-only sketch never computed —
   display them, do not absorb them into notation.
2. **Divergence of the primed frame.** Compute `div(v'_a)` in the same terms.
3. **Jacobi's formula.** Prove or cite-with-statement the identity
   `v'_a( ln |det Λ| ) = Σ_{b,c} (Λ^{−1})_c^b · v'_a( Λ_b^c )`, including why
   the absolute value (not `det Λ` itself) is the correct real object:
   exhibit the failure for a frame change with `det Λ < 0` (e.g. the
   transposition matrix, `det = −1`), where `(det Λ)^{−1/2}` is not a real
   half-density factor.
4. **Assembly.** Combine 1–3 to obtain the Lemma's first identity, showing
   the cancellation of the derivative-of-`Λ` terms explicitly. Then derive
   the intertwining identity by the product rule.
5. **Diagonal regression.** Specialize to `Λ = diag(1, 1 + xy)` on
   `1 + xy > 0` and confirm the result reproduces the previously checked
   example (the `presentation_check.py` 2-constraint system
   `C₁ = p_x`, `C₂ = (1 + xy) p_y` and its `(1 + xy)^{−1/2}` factor).

### Controls (the evidence must be able to fail)

- **Off-diagonal exact check.** Implement the identity symbolically (sympy,
  exact rational/symbolic arithmetic, no floats) for at least one
  coordinate-dependent, genuinely off-diagonal frame change, e.g.
  `Λ = [[1 + xy, x], [0, 1 + x²]]` on a domain where `det Λ > 0`, and one
  with `det Λ < 0`. Verify both identities of the Lemma as symbolic
  identities in the chart coordinates, for generic `ψ` represented by
  independent symbolic functions — not for one chosen `ψ`.
- **Mutation 1 (sign/abs).** Replace `|det Λ|^{−1/2}` by `(det Λ)^{−1/2}`
  in the checker: the `det Λ < 0` case must fail or be flagged undefined.
  Record which assertion catches it.
- **Mutation 2 (dropped cross term).** Delete one derivative-of-`Λ`
  cross term from step 1's `f'`: the symbolic check must fail. Record
  which assertion catches it. Restore both mutations after recording.
- A surviving mutation is a finding about the check, not about the Lemma;
  report it as such and strengthen the check before claiming the Lemma
  is checked.

### Fences — what this walk does NOT establish

- **Not** the case of phase-space-dependent `Λ(q, p)` in a general star
  product (that is Lemma 2.3, a separate open item: for noncommuting
  entries `det Λ` is not defined in the deformed algebra). Do not claim it.
- **Not** an all-orders-in-ħ statement for an abstract star product. This
  Lemma is about the differential-operator (Schrödinger / half-density)
  presentation, matching Ferraro–Henneaux–Puchin (1993).
- **Not** a global statement: no quotient `Q/G`, no patching across charts,
  no statement about the space of states. Local, one chart.
- Hájíček–Kuchař is **not** a source for this law (corrected attribution,
  Attempt 1). Cite FHP 1993 for the `Λ(q)` Schrödinger case; this walk's
  contribution is the quotient-free direct local proof, nothing more.

### Deliverables (in this folder)

1. `derivation.md` — the full proof, steps 1–5, with every hypothesis used
   marked at the step that uses it.
2. `transport_check.py` — the symbolic checker with both controls and both
   mutations implemented as switches, exact arithmetic only, printing a
   per-check PASS/FAIL count.
3. `receipt.md` — base revision, commands run, interpreter and sympy
   versions, exit statuses, check counts, mutation outcomes, and the
   fences above restated as the receipt's scope.
4. A proposed one-row ledger correction for ANA-200 R-13 / the transport
   row: replace "general frame-change law not derived" with the Lemma's
   exact statement and scope (`Λ(q)`, local, Schrödinger presentation,
   `|det Λ|`), leaving `Λ(q, p)` / general star product marked OPEN
   (Lemma 2.3). Proposal only — do not edit the ANA-200 ledger in this walk.

### Done criteria

The walk is done when: the derivation is complete with no step discharged
by "similarly" or "one checks"; both symbolic controls pass; both
mutations are caught by a named assertion; the diagonal regression
reproduces the known example; and the receipt's claims match exactly what
was run. If a step cannot be completed, the receipt records the exact
step and the missing ingredient — a fenced partial result is a valid
outcome, an overstated one is not.
