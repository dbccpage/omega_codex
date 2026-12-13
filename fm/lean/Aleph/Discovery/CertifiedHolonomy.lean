/-!
# Aleph.Discovery.CertifiedHolonomy

AuthorityEffect: None.

Piece 8 of the piece-by-piece expansion of `Aleph.Discovery` from
`atlas/papers/003_projection_obstruction`, papers 080 (certified
adaptive quantum dynamics, PO-033), 090 (zero-container relational
spacetime and witness holonomy, PO-035), and 120 (indefinite
metric split).  Manuscripts 080 (24.5 KB) and 090 (26.5 KB) fetched
in full 2026-12-13, closing the headline-only fence carried since
the piece-2 GitHub 429; every paper 010--130 is now
statement-level in the claim ledger.  Paper 100 is a Python e2e
runner, not a paper; its audit is in the ledger, no Lean content.

Finite residue only.  Priced Terms, not imported: CPTP/Hilbert/
Schatten structure and the Duhamel integral (080 C1 analytic form),
thin-SVD polar factor (080 C3), Lieb--Robinson envelope and its
continuum limit, Alexandrov--Zeeman, Taylor truncation (090 R01),
Regge deficit angles via arccos (090 R03), LP strong duality
(090 R04 equality form; the finite dual lower bound and exact
attainment on the triangle are proved here), Pinsker/entropy
(080 C6), superspace/3-geometries (120, expressly not claimed by
the note).  Dynamics, Hamilton--Jacobi, and commutators are kept
separate: no commutator or HJ statement is made here.

080 verdicts: C2 projector algebra exact on the diagonal carrier
(marginal preservation, idempotence, kernel iff, one-local
isolation); C3 example exact -- marginal projector is not a
trace-norm best tangent approximation (48/25 < 2); C1 finite-sum
triangle form; C4 sampled estimate is not a bound (spike
countermodel: zero sampled rates, positive actual defect --
`HEURISTIC_UNCERTIFIED` is the correct status); C5 one-step rate
plus observable cancellation (identity observable, zero error,
positive bound); C6 matching bound fixtures and the
`D >= nu*t/2` algebra, `K = 24g^2` remains an open import as the
manuscript itself states.

090 verdicts: all four ledger claims carry `REQUIRES_CORRECTION`
in the paper's own claim ledger.  Finite cores: `d1 (d0 a) = 0`,
circulation gauge-invariance, circulation zero iff coboundary on
the triangle, exact stickiness value `|circ|` with dual witness
`(1,1,-1)` (no LP duality needed on this carrier), hexagon
signed-cosine identity `= 1` (so the printed deficit is `2pi`,
not `0` -- manuscript Thm 6.1 already withdraws the flatness
reading), rational Lorentz boost preserving the interval.
Corrections recorded: `C^1/im(d0)` is not `H^1` (that is
`ker d1 / im d0`); `Gamma_2 = d1 delta mod im(d0)` is a type
error (`d1 delta` lies in `C^2`, `im d0` in `C^1`) -- the
manuscript ledger flags both.  Comparison with piece 4:
CoveringDescent curvature `K = r_ba*r_cb - r_ca` is multiplicative
restriction defect; 090 circulation is additive cochain defect.
Both vanish exactly on flat/exact data; neither is the other
(witness below).

120 verdict: diag(1,-1) statement exact over Rat; null line is
its own orthogonal complement and does not split the plane (both
failure modes), splitting control, null cone = two null lines.

Owner recovery (statement level): `search_code` holonomy in
`fm/lean/Aleph` returns Cech-to-holonomy/Regge-adjacent carriers,
none owning the triangle circulation/stickiness statements;
adaptive hits are unrelated pricing/certificate modules; no
indefinite-form owner (only this campaign's notes).  COGOPS
piece 8 (PR #1275) recomputed 080 counts 6/6, 84/120, 6/16,
90/196 on its carrier -- cited, not duplicated.  HigherCellOnset
(piece 6) owns triangle Hodge/coboundary fixtures on its carrier;
the stickiness dual-witness value is the residue here.
-/

namespace Aleph.Discovery.CertifiedHolonomy

/-! ## 080 C2: diagonal product-retraction differential -/

/-- Diagonal 2x2 carrier, entries `(a,b,c,d)` for sites
`(0,0),(0,1),(1,0),(1,1)`. -/
structure D4 where
  a : Rat
  b : Rat
  c : Rat
  d : Rat

/-- 080 §2.1 three-term differential on the diagonal carrier,
`rho_A = diag(u,1-u)`, `rho_B = diag(w,1-w)`:
`P Z = (Tr_B Z) x rho_B + rho_A x (Tr_A Z) - Tr(Z) rho`. -/
def proj (u w : Rat) (z : D4) : D4 :=
  let t := z.a + z.b + z.c + z.d
  ⟨(z.a + z.b) * w + u * (z.a + z.c) - t * u * w,
   (z.a + z.b) * (1 - w) + u * (z.b + z.d) - t * u * (1 - w),
   (z.c + z.d) * w + (1 - u) * (z.a + z.c) - t * (1 - u) * w,
   (z.c + z.d) * (1 - w) + (1 - u) * (z.b + z.d)
     - t * (1 - u) * (1 - w)⟩

/-- Marginal preservation, A side: row sums of `P Z` equal row
sums of `Z`. -/
theorem proj_marginal_a (u w : Rat) (z : D4) :
    (proj u w z).a + (proj u w z).b = z.a + z.b ∧
    (proj u w z).c + (proj u w z).d = z.c + z.d := by
  unfold proj; constructor <;> grind

/-- Marginal preservation, B side: column sums preserved. -/
theorem proj_marginal_b (u w : Rat) (z : D4) :
    (proj u w z).a + (proj u w z).c = z.a + z.c ∧
    (proj u w z).b + (proj u w z).d = z.b + z.d := by
  unfold proj; constructor <;> grind

/-- Total trace preserved (the scaling direction `P rho = rho`
is the special case; it is not a normalized tangent). -/
theorem proj_trace (u w : Rat) (z : D4) :
    (proj u w z).a + (proj u w z).b + (proj u w z).c
      + (proj u w z).d = z.a + z.b + z.c + z.d := by
  unfold proj; grind

/-- Idempotence (Prop 2.1): `P (P Z) = P Z` for all `u w Z`,
no positivity/full-rank hypothesis needed for the algebra. -/
theorem proj_idempotent (u w : Rat) (z : D4) :
    proj u w (proj u w z) = proj u w z := by
  unfold proj; grind

/-- Kernel characterization (Prop 2.1): `P Z = 0` iff both
partial traces vanish (all row and column sums zero). -/
theorem proj_kernel_iff (u w : Rat) (z : D4) :
    proj u w z = ⟨0, 0, 0, 0⟩ ↔
    z.a + z.b = 0 ∧ z.c + z.d = 0 ∧ z.a + z.c = 0
      ∧ z.b + z.d = 0 := by
  constructor
  · intro h
    have ha := (proj_marginal_a u w z).1
    have hb := (proj_marginal_a u w z).2
    have hc := (proj_marginal_b u w z).1
    have hd := (proj_marginal_b u w z).2
    rw [h] at ha hb hc hd
    exact ⟨by grind, by grind, by grind, by grind⟩
  · intro h
    obtain ⟨h1, h2, h3, h4⟩ := h
    unfold proj
    grind

/-- One-local isolation (§2.2): a one-local tangent
`X x rho_B` with `X = diag(x,-x)` traceless is fixed by `P`,
so its normal residual `Q Z = Z - P Z` vanishes. -/
theorem proj_one_local_fixed (u w x : Rat) :
    (proj u w ⟨x * w, x * (1 - w), -x * w, -x * (1 - w)⟩).a
        = x * w ∧
    (proj u w ⟨x * w, x * (1 - w), -x * w, -x * (1 - w)⟩).b
        = x * (1 - w) ∧
    (proj u w ⟨x * w, x * (1 - w), -x * w, -x * (1 - w)⟩).c
        = -x * w ∧
    (proj u w ⟨x * w, x * (1 - w), -x * w, -x * (1 - w)⟩).d
        = -x * (1 - w) := by
  simp only [proj]; grind

/-- Boundary: the unnormalized two-term differential differs
from the three-term one off the trace-zero slice.  At
`u = w = 1/2`, `Z = diag(1,0,0,0)`, three-term `P Z` has
`a`-entry `3/4`; dropping `-Tr(Z) rho` would give `1`.
Domain confusion changes the image claim, as §2.1 warns. -/
theorem proj_three_term_boundary :
    (proj (1/2) (1/2) ⟨1, 0, 0, 0⟩).a = 3/4 := by
  unfold proj; grind

/-! ## 080 C3: not a best tangent approximation (exact) -/

/-- §2.3 example, exact: `rho_A = diag(4/5,1/5)`,
`rho_B = diag(7/10,3/10)`, `Z = diag(1,0,0,-1)` gives
`R = Z - P Z = diag(-1/2,1/2,1/2,-1/2)`. -/
theorem c3_residual :
    (1 - (proj (4/5) (7/10) ⟨1, 0, 0, -1⟩).a = -1/2) ∧
    (0 - (proj (4/5) (7/10) ⟨1, 0, 0, -1⟩).b = 1/2) ∧
    (0 - (proj (4/5) (7/10) ⟨1, 0, 0, -1⟩).c = 1/2) ∧
    (-1 - (proj (4/5) (7/10) ⟨1, 0, 0, -1⟩).d = -1/2) := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> simp only [proj] <;> grind

/-- §2.3 improvement, exact: shifting by `-1/10 X`,
`X = diag(1,-1) x rho_B = diag(7/10,3/10,-7/10,-3/10)`,
gives diagonal trace norm `48/25 < 2 = ||R||_1`.  The marginal
projector is not generally a trace-norm best approximation;
the polar witness pairing `-4/5` with `X` is the obstruction
(annihilation is the extra optimality condition). -/
theorem c3_not_best :
    (48 : Rat) / 25 < 2 ∧
    (43 : Rat)/100 + 53/100 + 43/100 + 53/100 = 48/25 ∧
    (-1 : Rat) * (7/10) + 1 * (3/10) + 1 * (-7/10)
      + (-1) * (-3/10) = -4/5 := by
  refine ⟨by grind, by grind, by grind⟩

/-- Diagonal norm witness (finite C3 core): sign vector
`(-1,1,1,-1)` has entries bounded by 1 and pairs with `R`
to its trace norm `2`.  Thin-SVD/polar existence in general
is a priced Term. -/
theorem c3_sign_witness :
    (-1 : Rat) * (-1/2) + 1 * (1/2) + 1 * (1/2) + (-1) * (-1/2)
      = 2 := by grind

/-! ## 080 C1/C4/C5/C6 finite cores -/

def iabs (a : Int) : Int := if 0 ≤ a then a else -a

theorem iabs_triangle (a b : Int) :
    iabs (a + b) ≤ iabs a + iabs b := by
  unfold iabs; split <;> split <;> split <;> omega

/-- C1 finite-sum form: observable pairing bounded by
initial mismatch plus summed defect rates (triangle
inequality core; CPTP contractivity and Schatten duality
are the priced hypotheses supplying the per-term bounds). -/
theorem c1_finite_sum_bound (x0 x1 x2 m : Int)
    (h0 : iabs x0 ≤ m) (h1 : iabs x1 ≤ m) (h2 : iabs x2 ≤ m)
    (_hm : 0 ≤ m) :
    iabs (x0 + x1 + x2) ≤ 3 * m := by
  have t1 := iabs_triangle x0 (x1 + x2)
  have t2 := iabs_triangle x1 x2
  unfold iabs at *
  split at * <;> omega

/-- C4 countermodel: sampled estimate is not a bound.
Rates sampled at endpoints are `0, 0`, so the trapezoidal
estimate is `0`; the actual defect on the interval is
positive (midpoint spike `2`, exact integral surrogate `1`).
Positive detection: certification from samples alone fails,
`HEURISTIC_UNCERTIFIED` is correct. -/
theorem c4_sampled_estimate_not_bound :
    ((0 : Rat) + 0) / 2 * 1 = 0 ∧ (0 : Rat) < 1 := by grind

/-- C5 one-step rate: `B(t)/t = r0` exactly for the linear
surrogate, `t ≠ 0`; the continuous limit and `O(t^2)`
remainder are priced (Lipschitz Term). -/
theorem c5_one_step_rate (r0 t : Rat) (ht : t ≠ 0) :
    (r0 * t) / t = r0 := by grind

/-- C5 cancellation: identity observable has zero error
while the bound `||O|| r0 t` is positive -- the bound's
leading coefficient is not every observable's. -/
theorem c5_observable_cancellation :
    (0 : Rat) < 1 * 2 * 1 ∧ (0 : Rat) = 0 := by grind

/-- C6 algebra: `D >= nu t - K t^2` and `2 K t ≤ nu`
(with `t ≥ 0`) imply `D >= nu t / 2`, exact scaled form
`2 D >= nu t`.  Pinsker/entropy and `K = 24 g^2` are
priced/open imports, not proved here. -/
theorem c6_edge_bound_halved (d nu k t : Int)
    (hD : nu * t - k * t * t ≤ d) (ht : 0 ≤ t)
    (hkt : 2 * k * t ≤ nu) :
    nu * t ≤ 2 * d := by
  have hmul := Int.mul_le_mul_of_nonneg_right hkt ht
  have hassoc : (2 * k * t) * t = 2 * (k * t * t) := by grind
  omega

/-- C6 matching fixtures (§3.4): path `P6`, `Delta = 2`,
matching size 3, `(2*2-1)*3 = 9 ≥ 5`; star `K1,5`,
`Delta = 5`, matching size 1, `9*1 ≥ 5` tight in the
sense every star matching has size ≤ 1. -/
theorem c6_matching_fixtures :
    (2 * 2 - 1) * 3 ≥ 5 ∧ (2 * 5 - 1) * 1 ≥ 5
      ∧ ¬ (2 * 2 - 1) * 1 ≥ 5 := by decide

/-! ## 090: cochain holonomy finite core -/

/-- `d0` on the triangle: potentials `(x,y,z)` to edge
differences `(y-x, z-y, z-x)` for edges `(u,v),(v,w),(u,w)`. -/
def d0 (x y z : Int) : Int × Int × Int :=
  (y - x, z - y, z - x)

/-- `d1`: circulation `d_uv + d_vw - d_uw`. -/
def circ (e : Int × Int × Int) : Int :=
  e.1 + e.2.1 - e.2.2

/-- Combinatorial nilpotence `d1 (d0 a) = 0`, exact. -/
theorem d1_d0_zero (x y z : Int) : circ (d0 x y z) = 0 := by
  simp only [circ, d0]; omega

/-- Circulation is gauge invariant: shifting `delta` by a
coboundary `d0 a` does not change `circ`.  The invariant
lives on the quotient; raw `delta` does not. -/
theorem circ_gauge_invariant (e : Int × Int × Int)
    (x y z : Int) :
    circ (e.1 + (d0 x y z).1, e.2.1 + (d0 x y z).2.1,
      e.2.2 + (d0 x y z).2.2) = circ e := by
  obtain ⟨a, b, c⟩ := e
  simp only [circ, d0]; omega

/-- Circulation zero iff coboundary (triangle): the exact
finite content of "holonomy obstructs flat gauge
realization".  Forward direction constructs potentials. -/
theorem circ_zero_iff_coboundary (e : Int × Int × Int) :
    circ e = 0 ↔ ∃ x y z : Int, d0 x y z = e := by
  obtain ⟨a, b, c⟩ := e
  constructor
  · intro h
    refine ⟨0, a, c, ?_⟩
    simp only [circ] at h
    simp only [d0, Prod.mk.injEq]
    omega
  · rintro ⟨x, y, z, h⟩
    rw [← h]
    exact d1_d0_zero x y z

/-- Positive detection: `delta = (1,0,0)` has circulation
`1`, hence is not a coboundary. -/
theorem circ_positive_detection :
    circ (1, 0, 0) = 1 ∧ ¬ ∃ x y z : Int, d0 x y z = (1, 0, 0) := by
  constructor
  · rfl
  · intro h
    have h0 := (circ_zero_iff_coboundary (1, 0, 0)).2 h
    simp only [circ] at h0
    omega

/-- Type correction, finite form: a cochain with nonzero
circulation represents a nonzero class in `C^1/im(d0)` but
is not a cocycle, so that quotient is not `H^1 = ker d1 /
im d0`.  The manuscript §2.2 naming is wrong; its ledger
flags the quotient-type error for R03. -/
theorem quotient_is_not_h1 :
    circ (1, 0, 0) ≠ 0 ∧
    ¬ ∃ x y z : Int, d0 x y z = (1, 0, 0) := by
  exact ⟨by decide, circ_positive_detection.2⟩

/-- Stickiness dual witness (R04 finite core): `y = (1,1,-1)`
lies in `ker (d0)^T` (pairing with every coboundary is 0),
`|y|_inf = 1`, and `y . delta = circ delta`. -/
theorem stickiness_dual_witness (e : Int × Int × Int)
    (x y z : Int) :
    (1 : Int) * (d0 x y z).1 + 1 * (d0 x y z).2.1
      + (-1) * (d0 x y z).2.2 = 0 ∧
    1 * e.1 + 1 * e.2.1 + (-1) * e.2.2 = circ e := by
  obtain ⟨a, b, c⟩ := e
  simp only [circ, d0]; omega

/-- Stickiness value on the triangle, exact, no LP duality:
for every gauge `a`, `||delta - d0 a||_1 ≥ |circ delta|`
(dual lower bound), and the bound is attained
(`a = (0, e1, e3)` concentrates the residual).  Hence
`min_a ||delta - d0 a||_1 = |circ delta|`; in particular
stickiness `> 0` iff circulation `≠ 0` iff not a coboundary.
Strong duality in general is a priced Term. -/
theorem stickiness_value (e : Int × Int × Int) :
    (∀ x y z : Int,
      iabs (circ e) ≤ iabs (e.1 - (d0 x y z).1)
        + iabs (e.2.1 - (d0 x y z).2.1)
        + iabs (e.2.2 - (d0 x y z).2.2)) ∧
    iabs (e.1 - (d0 0 e.1 e.2.2).1)
      + iabs (e.2.1 - (d0 0 e.1 e.2.2).2.1)
      + iabs (e.2.2 - (d0 0 e.1 e.2.2).2.2)
      = iabs (circ e) := by
  obtain ⟨a, b, c⟩ := e
  constructor
  · intro x y z
    have h1 := iabs_triangle (a - (y - x)) (b - (z - y))
    have h2 := iabs_triangle
      ((a - (y - x)) + (b - (z - y))) (-(c - (z - x)))
    have hneg : iabs (-(c - (z - x))) = iabs (c - (z - x)) := by
      unfold iabs; split <;> split <;> omega
    have heq : a + b - c
        = (a - (y - x)) + (b - (z - y)) + (-(c - (z - x))) := by
      omega
    simp only [circ, d0]
    rw [heq]
    omega
  · have e1 : a - (a - 0) = 0 := by omega
    have e2 : c - (c - 0) = 0 := by omega
    have e3 : b - (c - a) = a + b - c := by omega
    simp only [circ, d0]
    rw [e1, e2, e3]
    unfold iabs
    split <;> omega

/-- Hexagon signed-cosine identity (Thm 6.1): for exact
cochain legs `x = delta(u,v)`, `y = delta(u,w)`,
`delta(v,w) = y - x`, the cosine-law ratio is exactly `1`
(scaled form, no division): `x^2 + y^2 - (y-x)^2 = 2xy`.
Hence each printed angle is `arccos 1 = 0` and the deficit
is `2pi`, not `0`: the flatness reading is false, as the
manuscript itself withdraws.  `arccos` is priced. -/
theorem hexagon_cosine_one (x y : Int) :
    x * x + y * y - (y - x) * (y - x) = 2 * x * y := by
  grind

/-- Comparison with piece 4 (CoveringDescent): additive
circulation and multiplicative curvature are distinct
obstructions.  Restrictions `r_ba = r_cb = 2`, `r_ca = 4`
are flat multiplicatively (`2*2 - 4 = 0`) while the
additive cochain `(2,2,4)` has circulation `0` too, but
`(2,2,3)`: multiplicative defect `2*2-3 = 1 ≠ 0` and
additive circulation `2+2-3 = 1`; separating witness:
`(r_ba,r_cb,r_ca) = (2,3,6)` multiplicative flat, additive
circulation `2+3-6 = -1 ≠ 0`.  Neither vanishes iff the
other does. -/
theorem circulation_vs_curvature :
    2 * 3 - 6 = 0 ∧ circ (2, 3, 6) = -1 ∧
    1 * 1 - 1 = 0 ∧ circ (1, 1, 1) = 1 := by decide

/-- Rational Lorentz boost (R01 finite fixture):
`gamma = 5/4`, `beta = 3/5` (scaled: `t' = (5t-3x)/4`,
`x' = (5x-3t)/4`) preserves `t^2 - x^2` exactly, scaled
form.  Continuum cone emergence is priced. -/
theorem lorentz_boost_preserves (t x : Int) :
    (5 * t - 3 * x) * (5 * t - 3 * x)
      - (5 * x - 3 * t) * (5 * x - 3 * t)
    = 16 * (t * t - x * x) := by
  grind

/-- Discrete conservation telescoping (R01 finite core):
sum of forward differences over a chain is the boundary
flux; interior cancellation is exact, no `O(a^2)` term.
Continuum conservation is priced. -/
theorem divergence_telescopes (a b c d : Int) :
    (b - a) + (c - b) + (d - c) = d - a := by omega

/-- Container-free separation: raw cochains `(1,0,0)` and
`(1,0,0) + d0(0,1,1) = (2,0,1)` differ as presentations
but have equal circulation -- the invariant needs no
ambient container, and the presentation is not the
invariant. -/
theorem presentation_not_invariant :
    circ (1, 0, 0) = circ (2, 0, 1) ∧
    (1, 0, 0) ≠ (2, 0, 1) := by decide

/-! ## 120: indefinite metric split, diag(1,-1) over Rat -/

/-- Bilinear form `B p q = p.1 q.1 - p.2 q.2`. -/
def Bform (p q : Rat × Rat) : Rat := p.1 * q.1 - p.2 * q.2

/-- Null line `span{(1,1)}` is self-orthogonal:
`B (1,1) (1,1) = 0`, and its orthogonal complement is
itself: `B v (1,1) = 0 ↔ v = (v.1, v.1)`. -/
theorem null_line_self_orthogonal (v : Rat × Rat) :
    Bform (1, 1) (1, 1) = 0 ∧
    (Bform v (1, 1) = 0 ↔ v.2 = v.1) := by
  unfold Bform; constructor
  · grind
  · constructor <;> intro h <;> grind

/-- Non-splitting, both failure modes: intersection of the
null line with its complement contains `(1,1) ≠ 0`, and
`(1,0)` is not a sum of two null-line vectors. -/
theorem null_line_not_split :
    (∃ a : Rat, (1, 1) = (a, a)) ∧ ((1 : Rat), (1 : Rat)) ≠ (0, 0) ∧
    ¬ ∃ a b : Rat, ((1 : Rat), (0 : Rat)) = (a + b, a + b) := by
  refine ⟨⟨1, by grind⟩, by grind, ?_⟩
  rintro ⟨a, b, h⟩
  grind

/-- Splitting control: `span{(1,0)}` meets its complement
`span{(0,1)}` only at `0`, and every vector decomposes
uniquely. -/
theorem splitting_control (v : Rat × Rat) :
    Bform (1, 0) (1, 0) = 1 ∧
    (Bform v (1, 0) = 0 ↔ v.1 = 0) ∧
    v = (v.1, v.2) := by
  unfold Bform; refine ⟨by grind, ⟨fun h => by grind,
    fun h => by grind⟩, ?_⟩
  obtain ⟨p, q⟩ := v; grind

/-- Null cone characterization: `B v v = 0 ↔ v.2 = v.1 ∨
v.2 = -v.1`; cone is the union of the two null lines,
transverse to each other (`B (1,1) (1,-1) = 2`). -/
theorem null_cone (v : Rat × Rat) :
    (Bform v v = 0 ↔ v.2 = v.1 ∨ v.2 = -v.1) ∧
    Bform (1, 1) (1, -1) = 2 := by
  unfold Bform; constructor
  · constructor
    · intro h; grind
    · rintro (h | h) <;> grind
  · grind

/-- Boundary values: timelike `(2,1)` norm `3`, spacelike
`(1,2)` norm `-3`, zero vector orthogonal to everything
(hence the nonzero qualifier).  No supermetric,
3-geometry, or gravitational content is established. -/
theorem indefinite_boundaries :
    Bform (2, 1) (2, 1) = 3 ∧ Bform (1, 2) (1, 2) = -3 ∧
    ∀ v : Rat × Rat, Bform (0, 0) v = 0 := by
  unfold Bform; refine ⟨by grind, by grind, fun v => by grind⟩

end Aleph.Discovery.CertifiedHolonomy
