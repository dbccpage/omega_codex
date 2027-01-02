/-
  ANA-301 — Multidimensional obstruction invariants for polynomial potentials (2D).

  Exact-rational formalization of the finite polynomial core of the
  multidimensional obstruction computation (Research Walk 001):

  * a bivariate polynomial is a list of monomials `(i, j, c)` meaning `c * x^i * y^j`;
  * formal partial derivatives act on the monomial list;
  * the second obstruction numerator is `eval (Δ² V)` (so `O₂ = that / (40 * m)`);
  * the fourth obstruction numerator is
        `4032 * m^2 * O₄ = 24 * I24b + 6 * I33a + 17 * I33b`
    on the biharmonic class `Δ² V = 0`, where
        `I24b = ⟨D²V, D²(ΔV)⟩`, `I33a = |D³V|²`, `I33b = |∇(ΔV)|²`.

  Everything is over `Rat`; no floating point anywhere. Lean core only:
  no `sorry`, no extra axioms (audit with `#print axioms`).

  What this file does NOT do: it does not formalize the analytic derivation
  of the obstruction coefficients from the classical flow, the Goursat /
  Hermitian-form classification in 2D, or the sixth-order obstruction.
  Those remain paper-level or SymPy-checked claims in the claim ledger.
-/

namespace ANA301.MultidimObstruction

/-- A monomial `(i, j, c)` stands for `c * x^i * y^j`. -/
abbrev Mono := Nat × Nat × Rat

/-- A bivariate polynomial as a list of monomials. -/
abbrev Poly2 := List Mono

/-- Evaluate one monomial at `(x, y)`. -/
def evalMono (m : Mono) (x y : Rat) : Rat := m.2.2 * x ^ m.1 * y ^ m.2.1

/-- Evaluate a polynomial at `(x, y)`. -/
def eval (p : Poly2) (x y : Rat) : Rat := (p.map fun m => evalMono m x y).sum

/-- Formal partial derivative in `x`, on the monomial list.
    A monomial with `i = 0` gets coefficient `0`, so no filtering is needed. -/
def derivX (p : Poly2) : Poly2 :=
  p.map fun m => (m.1 - 1, m.2.1, m.2.2 * (m.1 : Rat))

/-- Formal partial derivative in `y`, on the monomial list. -/
def derivY (p : Poly2) : Poly2 :=
  p.map fun m => (m.1, m.2.1 - 1, m.2.2 * (m.2.1 : Rat))

/-- Laplacian `Δ = ∂x² + ∂y²` as concatenation of monomial lists. -/
def lap (p : Poly2) : Poly2 := derivX (derivX p) ++ derivY (derivY p)

/-- Evaluation respects concatenation of monomial lists. -/
theorem eval_append (p q : Poly2) (x y : Rat) :
    eval (p ++ q) x y = eval p x y + eval q x y := by
  simp [eval, List.map_append, List.sum_append]

/-- `eval (Δ p) = ∂x²p + ∂y²p` evaluated. -/
theorem eval_lap (p : Poly2) (x y : Rat) :
    eval (lap p) x y = eval (derivX (derivX p)) x y + eval (derivY (derivY p)) x y :=
  eval_append _ _ x y

/-- The `(i, j)` second derivative evaluated at `(x, y)`, `i j ∈ {0, 1}` (`0 = x`, `1 = y`). -/
def d2 (p : Poly2) (i j : Fin 2) (x y : Rat) : Rat :=
  let px := if i = 0 then derivX p else derivY p
  eval (if j = 0 then derivX px else derivY px) x y

/-- A third derivative evaluated at `(x, y)`, indices in `{0, 1}`. -/
def d3 (p : Poly2) (i j k : Fin 2) (x y : Rat) : Rat :=
  let px := if i = 0 then derivX p else derivY p
  let pxy := if j = 0 then derivX px else derivY px
  eval (if k = 0 then derivX pxy else derivY pxy) x y

/-- First derivative of `Δ p` evaluated, index in `{0, 1}`. -/
def dLap (p : Poly2) (i : Fin 2) (x y : Rat) : Rat :=
  eval (if i = 0 then derivX (lap p) else derivY (lap p)) x y

/-- `I24b = ⟨D²V, D²(ΔV)⟩` at `(x, y)`. -/
def I24b (p : Poly2) (x y : Rat) : Rat :=
  d2 p 0 0 x y * d2 (lap p) 0 0 x y + d2 p 0 1 x y * d2 (lap p) 0 1 x y
    + d2 p 1 0 x y * d2 (lap p) 1 0 x y + d2 p 1 1 x y * d2 (lap p) 1 1 x y

/-- `I33a = |D³V|²` at `(x, y)` (all eight third derivatives). -/
def I33a (p : Poly2) (x y : Rat) : Rat :=
  d3 p 0 0 0 x y ^ 2 + d3 p 0 0 1 x y ^ 2 + d3 p 0 1 0 x y ^ 2 + d3 p 0 1 1 x y ^ 2
    + d3 p 1 0 0 x y ^ 2 + d3 p 1 0 1 x y ^ 2 + d3 p 1 1 0 x y ^ 2 + d3 p 1 1 1 x y ^ 2

/-- `I33b = |∇(ΔV)|²` at `(x, y)`. -/
def I33b (p : Poly2) (x y : Rat) : Rat :=
  dLap p 0 x y ^ 2 + dLap p 1 x y ^ 2

/-- The biharmonic obstruction numerator: on `Δ² V = 0`,
    `O4num V = 4032 * m^2 * O₄(V)` for every `m ≠ 0`. -/
def O4num (p : Poly2) (x y : Rat) : Rat :=
  24 * I24b p x y + 6 * I33a p x y + 17 * I33b p x y

/-- The first-obstruction numerator: `O₂(V) = O2num V / (40 * m)`. -/
def O2num (p : Poly2) (x y : Rat) : Rat := eval (lap (lap p)) x y

/-! ## Coefficient identities (exact rational arithmetic) -/

/-- One-dimensional reduction: for a cubic in one variable the two
    independent contractions collapse, `1/672 + 17/4032 = 23/4032`,
    recovering ANA-301 eq. (9), `23 (V''')² / (4032 m²)`. -/
theorem coeff_one_dim_reduction : (1 : Rat) / 672 + 17 / 4032 = 23 / 4032 := by grind

/-- Central-ray shift: the Hamilton–Jacobi route gives `+1/420` for the
    `(∇V · ∇Δ²V)` contraction at the fixed endpoint; evaluating on the moving
    central ray subtracts `1/120`, giving the flow value `-1/168`. -/
theorem coeff_central_ray_shift : (1 : Rat) / 420 - 1 / 120 = -1 / 168 := by grind

/-- The four general `O₄` contraction coefficients (times `m²`), as derived by
    both the Hamilton–Jacobi and the variational-flow routes:
    `(-1/168, +1/168, +1/672, +17/4032)` for
    `(∇V·∇Δ²V, ⟨D²V, D²ΔV⟩, |D³V|², |∇ΔV|²)`, and `0` for `(ΔV)(Δ²V)`.
    Recorded here as exact rationals; the analytic derivation is paper-level. -/
theorem coeff_O4_table :
    (-1 : Rat) / 168 + 1 / 168 + 1 / 672 + 17 / 4032 = 23 / 4032 := by grind

/-! ## Test potentials -/

/-- A. General quadratic `a x² + b xy + c y² + d x + e y + f`. -/
def quad (a b c d e f : Rat) : Poly2 :=
  [(2, 0, a), (1, 1, b), (0, 2, c), (1, 0, d), (0, 1, e), (0, 0, f)]

/-- B. Separable cubic `x³ + y³`. -/
def cubicSep : Poly2 := [(3, 0, 1), (0, 3, 1)]

/-- C. Mixed cubic `x² y`. -/
def cubicMixed : Poly2 := [(2, 1, 1)]

/-- D. Harmonic cubic `x³ - 3 x y²`. -/
def cubicHarm : Poly2 := [(3, 0, 1), (1, 2, -3)]

/-- E. Harmonic quartic `x⁴ - 6 x² y² + y⁴`. -/
def quarticHarm : Poly2 := [(4, 0, 1), (2, 2, -6), (0, 4, 1)]

/-- F. Biharmonic quartic `x⁴ - y⁴`. -/
def quarticBi : Poly2 := [(4, 0, 1), (0, 4, -1)]

/-- G2. Indefiniteness witness family `x⁴ - y⁴ - a (x² - y²)`, `a` a parameter. -/
def g2 (a : Rat) : Poly2 := [(4, 0, 1), (0, 4, -1), (2, 0, -a), (0, 2, a)]

/-! ## First obstruction: all test potentials are biharmonic -/

theorem O2num_quad (a b c d e f x y : Rat) : O2num (quad a b c d e f) x y = 0 := by
  simp [O2num, lap, derivX, derivY, eval, evalMono, quad]; grind

theorem O2num_cubicSep (x y : Rat) : O2num cubicSep x y = 0 := by
  simp [O2num, lap, derivX, derivY, eval, evalMono, cubicSep]; grind

theorem O2num_cubicMixed (x y : Rat) : O2num cubicMixed x y = 0 := by
  simp [O2num, lap, derivX, derivY, eval, evalMono, cubicMixed]; grind

theorem O2num_cubicHarm (x y : Rat) : O2num cubicHarm x y = 0 := by
  simp [O2num, lap, derivX, derivY, eval, evalMono, cubicHarm]; grind

theorem O2num_quarticHarm (x y : Rat) : O2num quarticHarm x y = 0 := by
  simp [O2num, lap, derivX, derivY, eval, evalMono, quarticHarm]; grind

theorem O2num_quarticBi (x y : Rat) : O2num quarticBi x y = 0 := by
  simp [O2num, lap, derivX, derivY, eval, evalMono, quarticBi]; grind

theorem O2num_g2 (a x y : Rat) : O2num (g2 a) x y = 0 := by
  simp [O2num, lap, derivX, derivY, eval, evalMono, g2]; grind

/-! ## Harmonic instances: `ΔV = 0`, so `I24b = I33b = 0` and `O4num = 6 * I33a` -/

theorem lap_cubicHarm (x y : Rat) : eval (lap cubicHarm) x y = 0 := by
  simp [lap, derivX, derivY, eval, evalMono, cubicHarm]; grind

theorem lap_quarticHarm (x y : Rat) : eval (lap quarticHarm) x y = 0 := by
  simp [lap, derivX, derivY, eval, evalMono, quarticHarm]; grind

theorem O4num_cubicHarm (x y : Rat) : O4num cubicHarm x y = 6 * I33a cubicHarm x y := by
  simp [O4num, I24b, I33b, d2, dLap, lap, derivX, derivY, eval, evalMono, cubicHarm]; grind

theorem O4num_quarticHarm_form (x y : Rat) :
    O4num quarticHarm x y = 6 * I33a quarticHarm x y := by
  simp [O4num, I24b, I33b, d2, dLap, lap, derivX, derivY, eval, evalMono, quarticHarm]; grind

/-! ## Fourth obstruction values (numerators; divide by `4032 m²` for `O₄`) -/

/-- A. Every quadratic has vanishing fourth obstruction. -/
theorem O4num_quad (a b c d e f x y : Rat) : O4num (quad a b c d e f) x y = 0 := by
  simp [O4num, I24b, I33a, I33b, d2, d3, dLap, lap, derivX, derivY, eval, evalMono, quad]; grind

/-- B. `x³ + y³`: `O₄ = 23 / (56 m²)` at every source. -/
theorem O4num_cubicSep (x y : Rat) : O4num cubicSep x y = 1656 := by
  simp [O4num, I24b, I33a, I33b, d2, d3, dLap, lap, derivX, derivY, eval, evalMono, cubicSep]; grind

/-- C. `x² y`: `O₄ = 5 / (144 m²)` at every source. -/
theorem O4num_cubicMixed (x y : Rat) : O4num cubicMixed x y = 140 := by
  simp [O4num, I24b, I33a, I33b, d2, d3, dLap, lap, derivX, derivY, eval, evalMono, cubicMixed]; grind

/-- D. Harmonic cubic: `O₄ = 3 / (14 m²)` at every source. -/
theorem O4num_cubicHarm_val (x y : Rat) : O4num cubicHarm x y = 864 := by
  simp [O4num, I24b, I33a, I33b, d2, d3, dLap, lap, derivX, derivY, eval, evalMono, cubicHarm]; grind

/-- E. Harmonic quartic: `O₄ = 24 (x² + y²) / (7 m²)`. -/
theorem O4num_quarticHarm (x y : Rat) : O4num quarticHarm x y = 13824 * (x ^ 2 + y ^ 2) := by
  simp [O4num, I24b, I33a, I33b, d2, d3, dLap, lap, derivX, derivY, eval, evalMono, quarticHarm]; grind

/-- F. `x⁴ - y⁴`: `O₄ = 5 (x² + y²) / m²`. -/
theorem O4num_quarticBi (x y : Rat) : O4num quarticBi x y = 20160 * (x ^ 2 + y ^ 2) := by
  simp [O4num, I24b, I33a, I33b, d2, d3, dLap, lap, derivX, derivY, eval, evalMono, quarticBi]; grind

/-- G2. `O₄ = (35 (x² + y²) - 4 a) / (7 m²)` for the whole family. -/
theorem O4num_g2 (a x y : Rat) : O4num (g2 a) x y = 20160 * (x ^ 2 + y ^ 2) - 2304 * a := by
  simp [O4num, I24b, I33a, I33b, d2, d3, dLap, lap, derivX, derivY, eval, evalMono, g2]; grind

/-- G2 indefiniteness, negative side: at `a = 35/4` the numerator is
    strictly negative at the origin (`O₄ = -5 / m²` there). -/
theorem O4num_g2_neg : O4num (g2 (35 / 4)) 0 0 < 0 := by
  rw [O4num_g2]; grind

/-- G2 indefiniteness, positive side: at `a = 35/4` the numerator is
    strictly positive at `(2, 0)` (`O₄ = 15 / m²` there). Together with the
    negative value at the origin and the zero set `x² + y² = 1`, this is the
    exact finite witness that `O₄` is indefinite on biharmonic polynomials. -/
theorem O4num_g2_pos : O4num (g2 (35 / 4)) 2 0 > 0 := by
  rw [O4num_g2]; grind

/-- G2 zero circle: at `a = 35/4`, `O₄ = 0` at `(1, 0)`, on `x² + y² = 1`. -/
theorem O4num_g2_zero : O4num (g2 (35 / 4)) 1 0 = 0 := by
  rw [O4num_g2]; grind

end ANA301.MultidimObstruction
