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
Their zero sets are incomparable on the triple carrier (witnesses below).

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

def d4Sub (x y : D4) : D4 :=
  ⟨x.a-y.a, x.b-y.b, x.c-y.c, x.d-y.d⟩
def d4Trace (x : D4) : Rat := x.a+x.b+x.c+x.d
def d4Abs (x : Rat) : Rat := if 0 ≤ x then x else -x
def d4L1 (x : D4) : Rat :=
  d4Abs x.a + d4Abs x.b + d4Abs x.c + d4Abs x.d
def d4Pair (x y : D4) : Rat :=
  x.a*y.a + x.b*y.b + x.c*y.c + x.d*y.d

def c3Z : D4 := ⟨1, 0, 0, -1⟩
def c3X : D4 := ⟨7/10, 3/10, -7/10, -3/10⟩
def c3Sign : D4 := ⟨-1, 1, 1, -1⟩
def c3Competitor : D4 := ⟨143/100, -53/100, -43/100, -47/100⟩


/-- §2.3 example, exact: `rho_A = diag(4/5,1/5)`,
`rho_B = diag(7/10,3/10)`, `Z = diag(1,0,0,-1)` gives
`R = Z - P Z = diag(-1/2,1/2,1/2,-1/2)`. -/
theorem c3_residual :
    (1 - (proj (4/5) (7/10) ⟨1, 0, 0, -1⟩).a = -1/2) ∧
    (0 - (proj (4/5) (7/10) ⟨1, 0, 0, -1⟩).b = 1/2) ∧
    (0 - (proj (4/5) (7/10) ⟨1, 0, 0, -1⟩).c = 1/2) ∧
    (-1 - (proj (4/5) (7/10) ⟨1, 0, 0, -1⟩).d = -1/2) := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> simp only [proj] <;> grind

/-- A trace-zero projector fixed point with strictly smaller diagonal
L1 residual; sign pairing with the one-local direction is explicit.
No general polar theorem is asserted. -/
theorem c3_not_best :
    proj (4/5) (7/10) c3Competitor = c3Competitor ∧
    d4Trace c3Competitor = 0 ∧
    d4L1 (d4Sub c3Z c3Competitor) = 48/25 ∧
    d4L1 (d4Sub c3Z (proj (4/5) (7/10) c3Z)) = 2 ∧
    d4L1 (d4Sub c3Z c3Competitor) <
      d4L1 (d4Sub c3Z (proj (4/5) (7/10) c3Z)) ∧
    d4Pair c3Sign c3X = -4/5 := by
  have hR : d4Sub c3Z (proj (4/5) (7/10) c3Z) =
      ⟨-1/2, 1/2, 1/2, -1/2⟩ := by
    simp only [d4Sub, c3Z, D4.mk.injEq]
    exact c3_residual
  have hT : d4Sub c3Z c3Competitor =
      ⟨-43/100, 53/100, 43/100, -53/100⟩ := by
    simp only [d4Sub, c3Z, c3Competitor, D4.mk.injEq] <;> first | decide | grind
  have hnew : d4L1 (d4Sub c3Z c3Competitor) = 48/25 := by
    rw [hT]
    simp only [d4L1, d4Abs] <;> first | decide | grind
  have hold : d4L1 (d4Sub c3Z (proj (4/5) (7/10) c3Z)) = 2 := by
    rw [hR]
    simp only [d4L1, d4Abs] <;> first | decide | grind
  refine ⟨?_, ?_, hnew, hold, ?_, ?_⟩
  · simp only [c3Competitor, proj, D4.mk.injEq] <;> first | decide | grind
  · simp only [d4Trace, c3Competitor] <;> first | decide | grind
  · rw [hnew, hold]
    first | decide | grind
  · simp only [d4Pair, c3Sign, c3X] <;> first | decide | grind

/-- The sign vector pairs with the actual projected residual to
its L1 norm. General polar existence remains priced. -/
theorem c3_sign_witness :
    d4Pair c3Sign (d4Sub c3Z (proj (4/5) (7/10) c3Z)) = 2 ∧
    d4Pair c3Sign (d4Sub c3Z (proj (4/5) (7/10) c3Z)) =
      d4L1 (d4Sub c3Z (proj (4/5) (7/10) c3Z)) := by
  have hR : d4Sub c3Z (proj (4/5) (7/10) c3Z) =
      ⟨-1/2, 1/2, 1/2, -1/2⟩ := by
    simp only [d4Sub, c3Z, D4.mk.injEq]
    exact c3_residual
  rw [hR]
  simp only [d4Pair, d4L1, d4Abs, c3Sign] <;> first | decide | grind

/-- Identity-observable pairing (PO-R1-03): every traceless
diagonal residual pairs to zero with the identity observable,
while the C3 residual is a nonzero traceless witness with
positive diagonal L1 norm.  This is the diagonal carrier only;
the general operator pairing remains a priced Term. -/
theorem identity_pairing_traceless (r : D4)
    (htr : d4Trace r = 0) :
    d4Pair ⟨1, 1, 1, 1⟩ r = 0 ∧
    d4Trace (d4Sub c3Z (proj (4/5) (7/10) c3Z)) = 0 ∧
    d4Pair ⟨1, 1, 1, 1⟩
      (d4Sub c3Z (proj (4/5) (7/10) c3Z)) = 0 ∧
    (0 : Rat) < d4L1 (d4Sub c3Z (proj (4/5) (7/10) c3Z)) := by
  have hR : d4Sub c3Z (proj (4/5) (7/10) c3Z) =
      ⟨-1/2, 1/2, 1/2, -1/2⟩ := by
    simp only [d4Sub, c3Z, D4.mk.injEq]
    exact c3_residual
  refine ⟨?_, ?_, ?_, ?_⟩
  · unfold d4Pair d4Trace at *
    grind
  · rw [hR]
    simp only [d4Trace] <;> grind
  · rw [hR]
    simp only [d4Pair] <;> grind
  · rw [hR]
    simp only [d4L1, d4Abs] <;> grind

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

/-- Rates at times 0, 1/2, 1. The integral is the sum of the two
trapezoids for the declared piecewise-linear interpolation. -/
abbrev Rate3 := Rat × Rat × Rat
def rateEndpoints (r : Rate3) : Rat × Rat := (r.1, r.2.2)
def coarseEstimate (r : Rate3) : Rat := (r.1 + r.2.2) / 2
def fineIntegral (r : Rate3) : Rat := (r.1 + 2*r.2.1 + r.2.2) / 4
def c4Spike : Rate3 := (0, 2, 0)
def c4Zero : Rate3 := (0, 0, 0)

/-- Equal endpoint samples, different exact interpolation integrals.
The coarse endpoint estimate is not an upper bound. No continuum
error enclosure is asserted. -/
theorem c4_sampled_estimate_not_bound :
    rateEndpoints c4Spike = rateEndpoints c4Zero ∧
    coarseEstimate c4Spike = 0 ∧ fineIntegral c4Spike = 1 ∧
    fineIntegral c4Zero = 0 ∧
    coarseEstimate c4Spike < fineIntegral c4Spike := by
  simp only [rateEndpoints, coarseEstimate, fineIntegral, c4Spike, c4Zero] <;>
    first | decide | grind

/-- C5 one-step rate: `B(t)/t = r0` exactly for the linear
surrogate, `t ≠ 0`; the continuous limit and `O(t^2)`
remainder are priced (Lipschitz Term). -/
theorem c5_one_step_rate (r0 t : Rat) (ht : t ≠ 0) :
    (r0 * t) / t = r0 := by grind

def c5Error : D4 := d4Sub ⟨1, 0, 0, 0⟩ ⟨0, 1, 0, 0⟩

/-- A difference of two unit-trace diagonal data has zero identity
pairing and strictly positive L1 error. This is cancellation, not
a general short-time asymptotic or CPTP bound. -/
theorem c5_observable_cancellation :
    d4Trace c5Error = 0 ∧
    d4Pair ⟨1, 1, 1, 1⟩ c5Error = 0 ∧
    d4L1 c5Error = 2 ∧ 0 < d4L1 c5Error := by
  simp only [d4Trace, d4Pair, d4L1, d4Abs, c5Error, d4Sub] <;>
    first | decide | grind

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
`delta(v,w) = y - x`, for nonzero legs the cosine-law ratio is exactly `1`
(the theorem is a scaled polynomial identity, no division): `x^2 + y^2 - (y-x)^2 = 2xy`.
Hence each printed angle is `arccos 1 = 0` and the deficit
is `2pi`, not `0`: the flatness reading is false, as the
manuscript itself withdraws.  `arccos` is priced. -/
theorem hexagon_cosine_one (x y : Int) :
    x * x + y * y - (y - x) * (y - x) = 2 * x * y := by
  grind

/-- Additive and multiplicative defects have incomparable zero sets. -/
def multiplicativeDefect (e : Int × Int × Int) : Int :=
  e.1 * e.2.1 - e.2.2

theorem circulation_vs_curvature :
    multiplicativeDefect (2, 3, 6) = 0 ∧ circ (2, 3, 6) = -1 ∧
    circ (1, 1, 2) = 0 ∧ multiplicativeDefect (1, 1, 2) = -1 := by decide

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

def planeAdd (v w : Rat × Rat) : Rat × Rat :=
  (v.1 + w.1, v.2 + w.2)

/-- Zero intersection and unique sum of vectors in the two coordinate
lines, with the second line the orthogonal complement of the first. -/
theorem splitting_control (v : Rat × Rat) :
    Bform (1, 0) (1, 0) = 1 ∧
    (Bform v (1, 0) = 0 ↔ v.1 = 0) ∧
    (∀ a : Rat, Bform (a, 0) (1, 0) = 0 → (a, (0 : Rat)) = (0, 0)) ∧
    ∃ a b : Rat, v = planeAdd (a, 0) (0, b) ∧
      ∀ a' b' : Rat, v = planeAdd (a', 0) (0, b') → a' = a ∧ b' = b := by
  obtain ⟨p, q⟩ := v
  refine ⟨?_, ?_, ?_, p, q, ?_, ?_⟩
  · unfold Bform; grind
  · unfold Bform; constructor <;> intro h <;> grind
  · intro a ha
    have ha0 : a = 0 := by unfold Bform at ha; grind
    rw [ha0]
  · simp [planeAdd, Rat.add_zero, Rat.zero_add]
  · intro a b h
    have ha := congrArg Prod.fst h
    have hb := congrArg Prod.snd h
    simp only [planeAdd, Rat.add_zero, Rat.zero_add] at ha hb
    exact ⟨ha.symm, hb.symm⟩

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
