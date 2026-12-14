/-!
# Aleph.Discovery.CoveringDescent

AuthorityEffect: None.

Piece 4 of the piece-by-piece expansion of `Aleph.Discovery` from
`atlas/papers/003_projection_obstruction`, paper 060
(covering-edge descent to functorial presheaves, PO-001),
manuscript fetched in full 2026-12-13 (`covering_edge_descent.md`,
83 KB) plus its 27-claim ledger.

Manuscript statements formalized here (finite scalar residue;
Banach/contractivity/norm structure is a priced Term, not
imported): Def 3.1 curvature `K = r_ba * r_cb - r_ca`; Thm 3.2
`d1 (d0 s) = K (s c)`; Cor 3.3 flat locus; Lemma 2.2 diamond
path-independence and its converse failure against a declared
long edge; scalar diamond witness; Thm 3.4 finite `d2 K`
boundary; Thm 3.6 operator cocycle `delta2 K = 0`; Thm 3.7
generic `H^2` obstruction (`delta2 (delta1 T)` formula and the
residual-6 example); Thm 4.4 additive normal form expansion and
cover-pair specialization `K = -A_ca`; Thm 4.4a gauge
conjugation of curvature and flat-orbit criterion (scalar form);
cokernel of `[2]`: integer obstruction retained, rational
solution exists (coefficient change is a Term); weighted-maximum
triangle repair bound `M >= 1/2` attained, with the weighted
least-squares point scoring `2/3` (exact rational form);
flat-complex descent: a defect cochain is a coboundary iff its
`d1` vanishes, under flatness -- and the non-flat failure mode
is exactly Thm 3.7, so no generic quotient is asserted.

Owner recovery (statement level, before writing):
- No Aleph module owns poset restriction curvature / cokernel:
  `search_code` for cokernel in `fm/lean/Aleph` returns only this
  campaign's ledger/notes; curvature hits are unrelated
  (Regge/Jordan/Cech-to-holonomy carriers).
- `Aleph.«0.4.4.0.14.Cochain»` / `0.4.1.0.0.IntegerCochains` own
  triangle coboundary fixtures (`d1 (d0 v) = 0` on a fixed
  3-edge carrier), not restriction-system curvature: there
  `d1 d0 = 0` holds because the carrier is flat by construction;
  here `d1 d0 = K` measures non-flatness. Distinct statements.
- `Aleph.Discovery.FiberDescent` owns Thm 3.5's factorization
  content (`factors_iff_fiberConstant`); payload/curvature
  boundary is withdrawn to that owner, not duplicated.
- Pfp `Gluing` (PR #1276) owns selected-row pairwise gluing and
  restriction triple flatness `K = 0` as obstruction on its
  carrier; comparison: pairwise agreement suffices for selected
  rows, while restriction descent needs the triple condition
  (flatness) -- the two verdicts are compatible, different
  carriers, neither duplicates the other.
- `Aleph.QuotientDistance` owns the two-edge diagonal quotient
  distance fixture; Thm 4.3 LP duality is priced as an external
  Term (finite LP duality), only its weak-duality certificate
  check is finite-core and is recorded in the ledger, not
  rebuilt here.

Scalar carrier: `Int` for the algebraic identities (exact, no
floats; `omega` closes linear goals after distributivity
rewrites), `Rat` only where the manuscript's statement is
rational (cokernel coefficient change, weighted repair).
-/

namespace Aleph.Discovery.CoveringDescent

theorem sq_nonneg_int (a : Int) : 0 ≤ a * a := by
  rcases Int.le_total 0 a with h | h
  · exact Int.mul_nonneg h h
  · have h' : 0 ≤ -a := by omega
    have := Int.mul_nonneg h' h'
    rwa [Int.neg_mul_neg] at this

/-- Def 3.1, scalar form: composition curvature on a triple
`a <= b <= c` with restrictions `r_ba`, `r_cb`, `r_ca`. -/
def curvature (rba rcb rca : Int) : Int := rba * rcb - rca

/-- Flatness of the triple: curvature vanishes. -/
def Flat (rba rcb rca : Int) : Prop := curvature rba rcb rca = 0

theorem flat_iff (rba rcb rca : Int) :
    Flat rba rcb rca ↔ rba * rcb = rca := by
  unfold Flat curvature; omega

/-- Scalar diamond witness (060 §2.2): with `r_cb = alpha`,
`r_ba = beta`, `r_ca = mu`, defect on `v` is `(beta*alpha-mu)*v`. -/
theorem scalar_diamond_curvature (alpha beta mu v : Int) :
    curvature beta alpha mu * v = (beta * alpha - mu) * v := rfl

theorem scalar_diamond_flat_iff (alpha beta mu : Int) :
    Flat beta alpha mu ↔ beta * alpha = mu := flat_iff beta alpha mu

/-- Lemma 2.2, scalar form: if both diamond paths equal the
declared long edge, they agree with each other. -/
theorem diamond_path_independence (p1 p2 rca : Int)
    (h1 : p1 = rca) (h2 : p2 = rca) : p1 = p2 := h1.trans h2.symm

/-- Converse failure (positive detection): path agreement alone
does not imply flatness against an independently declared long
edge. Paths agree at 2, long edge declared 0, curvature 2. -/
theorem diamond_agreement_not_flat :
    ∃ p1 p2 rca : Int, p1 = p2 ∧ curvature p1 1 rca ≠ 0 :=
  ⟨2, 2, 0, rfl, by decide⟩

/-- Diamond obstruction to cover-preserving flat extension
(060 §4.4, scaled by 12: path products 1/4 and 1/6): no single
extension value equals both path products 3 and 2. -/
theorem diamond_no_flat_extension :
    ¬ ∃ e : Int, e = 3 ∧ e = 2 := by
  rintro ⟨e, h1, h2⟩; omega

/-- Thm 3.2: `d1 (d0 s) = K (s c)` on a triple, scalar form.
`d0` residuals: `r_cb*sc - sb`, `r_ca*sc - sa`, `r_ba*sb - sa`;
`d1 g = r_ba * g_bc - g_ac + g_ab`. -/
theorem d1_d0_eq_curvature (rba rcb rca sa sb sc : Int) :
    rba * (rcb * sc - sb) - (rca * sc - sa) + (rba * sb - sa)
      = curvature rba rcb rca * sc := by
  unfold curvature
  rw [Int.mul_sub, Int.sub_mul, ← Int.mul_assoc]
  omega

/-- Cor 3.3: flat iff `d1 (d0 s) = 0` for every section. -/
theorem flat_iff_d1_d0_zero (rba rcb rca : Int) :
    Flat rba rcb rca ↔
      ∀ sa sb sc : Int,
        rba * (rcb * sc - sb) - (rca * sc - sa) + (rba * sb - sa) = 0 := by
  constructor
  · intro h sa sb sc
    rw [d1_d0_eq_curvature]
    unfold Flat at h; rw [h]; exact Int.zero_mul sc
  · intro h
    have := h 0 0 1
    rw [d1_d0_eq_curvature] at this
    unfold Flat
    simpa using this

/-- A section is compatible (descends) on the triple iff its
`d0` residuals vanish; then the long-edge residual is forced. -/
theorem compatible_long_edge (rba rcb rca sa sb sc : Int)
    (hbc : rcb * sc = sb) (hab : rba * sb = sa) :
    rba * rcb * sc = sa := by
  rw [Int.mul_assoc, hbc]; exact hab

/-- Compatible section on a non-flat triple forces the top
value into the curvature kernel: `K * sc = 0`. Positive
detection: with `K = 6`, `sc = 1` is impossible. -/
theorem compatible_forces_curvature_kernel
    (rba rcb rca sa sb sc : Int)
    (hbc : rcb * sc = sb) (hab : rba * sb = sa)
    (hac : rca * sc = sa) :
    curvature rba rcb rca * sc = 0 := by
  have h := compatible_long_edge rba rcb rca sa sb sc hbc hab
  unfold curvature
  rw [Int.sub_mul, h, hac]; omega

theorem compatible_top_value_refused :
    ¬ ∃ sa sb : Int, 3 * 1 = sb ∧ 2 * sb = sa ∧ 0 * 1 = sa := by
  rintro ⟨sa, sb, h1, h2, h3⟩; omega

/-- Flat-complex descent (cokernel obstruction, finite form):
under flatness, a defect cochain `g = (g_bc, g_ac, g_ab)` is a
coboundary `d0 s` iff `d1 g = 0`. Residual class zero iff
descent -- only on the flat complex. -/
theorem flat_coboundary_iff (rba rcb rca gbc gac gab : Int)
    (hflat : Flat rba rcb rca) :
    (∃ sa sb sc : Int,
      gbc = rcb * sc - sb ∧ gac = rca * sc - sa ∧ gab = rba * sb - sa)
    ↔ rba * gbc - gac + gab = 0 := by
  constructor
  · rintro ⟨sa, sb, sc, rfl, rfl, rfl⟩
    rw [d1_d0_eq_curvature]
    unfold Flat at hflat; rw [hflat]; exact Int.zero_mul sc
  · intro h
    refine ⟨-(gab + rba * gbc), -gbc, 0, ?_, ?_, ?_⟩
    · simp
    · simp; omega
    · rw [Int.mul_neg]; omega

/-- Thm 3.4: finite `d2 K` boundary on a quadruple, scalar
form: `(d2 K(s))(a,b,c,d) = K_cba (r_dc s_d) - K_cba (s_c)`. -/
theorem d2_curvature_boundary
    (rba rcb rca rdc rdb rda sc sd : Int) :
    rba * (curvature rcb rdc rdb * sd)
      - curvature rca rdc rda * sd
      + curvature rba rdb rda * sd
      - curvature rba rcb rca * sc
    = curvature rba rcb rca * (rdc * sd)
      - curvature rba rcb rca * sc := by
  unfold curvature
  rw [Int.sub_mul, Int.sub_mul, Int.sub_mul, Int.sub_mul,
    Int.sub_mul, Int.mul_sub]
  have e1 : rba * (rcb * rdc * sd) = rba * rcb * (rdc * sd) := by ac_rfl
  have e2 : rba * (rdb * sd) = rba * rdb * sd := by ac_rfl
  have e3 : rca * (rdc * sd) = rca * rdc * sd := by ac_rfl
  omega

theorem d2_curvature_zero_of_flat
    (rba rcb rca rdc rdb rda sc sd : Int)
    (hflat : Flat rba rcb rca) (hcompat : rdc * sd = sc) :
    curvature rba rcb rca * (rdc * sd)
      - curvature rba rcb rca * sc = 0 := by
  rw [hcompat]; omega

/-- Operator coboundary `delta1` on a triple (scalar). -/
def delta1 (rba rcb tcb tca tba : Int) : Int :=
  rba * tcb - tca + tba * rcb

/-- Operator coboundary `delta2` on a quadruple (scalar),
applied to components `h_dcb, h_dca, h_dba, h_cba`. -/
def delta2 (rba rdc hdcb hdca hdba hcba : Int) : Int :=
  rba * hdcb - hdca + hdba - hcba * rdc

/-- Thm 3.6: unconditional operator cocycle identity
`delta2 K = 0`, no flatness or compatibility hypothesis. -/
theorem delta2_curvature_zero
    (rba rcb rca rdc rdb rda : Int) :
    delta2 rba rdc
      (curvature rcb rdc rdb)
      (curvature rca rdc rda)
      (curvature rba rdb rda)
      (curvature rba rcb rca) = 0 := by
  unfold delta2 curvature
  rw [Int.mul_sub, Int.sub_mul]
  have e1 : rba * (rcb * rdc) = rba * rcb * rdc := by ac_rfl
  omega

/-- Thm 3.7 formula: `delta2 (delta1 T) =
K_cba * T_dc - T_ba * K_dcb`. The maps do not form a complex
on a non-flat system. -/
theorem delta2_delta1_eq
    (rba rcb rca rdc rdb rda tdc tdb tda tcb tca tba : Int) :
    delta2 rba rdc
      (delta1 rcb rdc tdc tdb tcb)
      (delta1 rca rdc tdc tda tca)
      (delta1 rba rdb tdb tda tba)
      (delta1 rba rcb tcb tca tba)
    = curvature rba rcb rca * tdc
      - tba * curvature rcb rdc rdb := by
  unfold delta2 delta1 curvature
  rw [Int.mul_add, Int.mul_sub, Int.sub_mul, Int.add_mul,
    Int.sub_mul, Int.mul_sub]
  have e1 : rba * (rcb * tdc) = rba * rcb * tdc := by ac_rfl
  have e2 : rba * (tcb * rdc) = rba * tcb * rdc := by ac_rfl
  have e3 : tba * (rcb * rdc) = tba * rcb * rdc := by ac_rfl
  omega

/-- Thm 3.7 residual-6 example: `r_ba=2, r_cb=3, r_ca=0`,
`T_dc=1`, other relevant `T` zero gives residual 6, so
`im delta1` is not contained in `ker delta2`; no generic
`H^2` quotient. Positive detection. -/
theorem delta2_delta1_residual_six :
    delta2 2 0
      (delta1 3 0 1 0 0)
      (delta1 2 0 0 0 0)
      (delta1 2 0 0 0 0)
      (delta1 2 3 0 0 0) = 6 := by decide

/-- On a flat system the obstruction term vanishes:
`delta2 (delta1 T) = - T_ba * K_dcb`, and with both triples
flat the complex condition holds. -/
theorem delta2_delta1_zero_of_flat
    (rba rcb rca rdc rdb rda tdc tdb tda tcb tca tba : Int)
    (h1 : Flat rba rcb rca) (h2 : Flat rcb rdc rdb) :
    delta2 rba rdc
      (delta1 rcb rdc tdc tdb tcb)
      (delta1 rca rdc tdc tda tca)
      (delta1 rba rdb tdb tda tba)
      (delta1 rba rcb tcb tca tba) = 0 := by
  rw [delta2_delta1_eq rba rcb rca rdc rdb rda tdc tdb tda tcb tca tba]
  unfold Flat at h1 h2; rw [h1, h2]; simp

/-- Thm 4.4 normal-form expansion: with `r = rhat + A` and
`rhat` flat on the triple, curvature retains both mixed terms:
`K = rhat_ba * A_cb + A_ba * rhat_cb + A_ba * A_cb - A_ca`. -/
theorem normal_form_curvature
    (hba hcb hca aba acb aca : Int) (hflat : hba * hcb = hca) :
    curvature (hba + aba) (hcb + acb) (hca + aca)
      = hba * acb + aba * hcb + aba * acb - aca := by
  unfold curvature
  rw [Int.add_mul, Int.mul_add, Int.mul_add]
  omega

/-- Cover-pair specialization: corrections vanish on covers,
so `K = -A_ca`. -/
theorem normal_form_cover_pair
    (hba hcb hca aca : Int) (hflat : hba * hcb = hca) :
    curvature hba hcb (hca + aca) = -aca := by
  unfold curvature; omega

/-- Mixed terms are essential (060 §4.4 longer chain, scaled):
flat background `hba=1, hcb=1, hca=1`, corrections
`aba=1, acb=1, aca=0` give `K=3`, while `-A_ca = 0`. -/
theorem normal_form_mixed_terms_essential :
    curvature (1 + 1) (1 + 1) (1 + 0) = 3 ∧ -(0 : Int) ≠ 3 := by
  decide

/-- Thm 4.4a gauge conjugation, scalar form: vertexwise gauge
`r'_ba = g_a r_ba h_b` etc. conjugates curvature,
`K' = g_a K h_c`, given `h_b * g_b = 1`. -/
theorem gauge_curvature_conjugation
    (ga gb gc hb hc rba rcb rca : Int) (h : hb * gb = 1) :
    curvature (ga * rba * hb) (gb * rcb * hc) (ga * rca * hc)
      = ga * curvature rba rcb rca * hc := by
  unfold curvature
  rw [Int.mul_sub, Int.sub_mul]
  have key : ga * rba * hb * (gb * rcb * hc)
      = ga * (rba * rcb) * hc := by
    calc ga * rba * hb * (gb * rcb * hc)
        = ga * rba * (hb * gb) * rcb * hc := by ac_rfl
      _ = ga * (rba * rcb) * hc := by rw [h]; ac_rfl
  rw [key]

/-- Gauge orbit meets the flat locus iff already flat
(scalar form, invertible endpoint factors supplied):
`K' = 0` with `g_a, h_c` cancellable implies `K = 0`. -/
theorem gauge_flat_iff
    (ga hc k : Int) (hga : ga ≠ 0) (hhc : hc ≠ 0) :
    ga * k * hc = 0 ↔ k = 0 := by
  constructor
  · intro h
    rcases Int.mul_eq_zero.mp h with h' | h'
    · rcases Int.mul_eq_zero.mp h' with h'' | h''
      · exact absurd h'' hga
      · exact h''
    · exact absurd h' hhc
  · intro h; rw [h]; simp

/-- Cokernel of `[2]`, integer side: `2x = 1` has no integer
solution; the class of 1 has order two (`2 * 1` is in the
image, `1` is not). -/
theorem cokernel_two_int_obstruction : ¬ ∃ x : Int, 2 * x = 1 := by
  rintro ⟨x, hx⟩; omega

theorem cokernel_two_class_order_two :
    (∃ x : Int, 2 * x = 2 * 1) ∧ ¬ ∃ x : Int, 2 * x = 1 :=
  ⟨⟨1, rfl⟩, cokernel_two_int_obstruction⟩

/-- Cokernel of `[2]`, rational side: `2x = 1` is solvable,
uniquely. Coefficient change kills the obstruction; a report
that it vanished must retain that change (Term). -/
theorem cokernel_two_rat_solvable :
    ∃ x : Rat, 2 * x = 1 ∧ ∀ y : Rat, 2 * y = 1 → y = x := by
  refine ⟨1 / 2, ?_, ?_⟩
  · rw [Rat.mul_comm]; exact Rat.div_mul_cancel (show (2 : Rat) ≠ 0 from by simp)
  · intro y hy
    have : y = 1 / 2 := by
      rw [← hy, Rat.mul_comm 2 y, Rat.mul_div_cancel]
      exact show (2 : Rat) ≠ 0 from by simp
    exact this

/-- Weighted-maximum triangle repair (060 §4.4), exact
integer-scaled form (scale 2: residuals `x=2x'`, etc., bound
`m = 2M`): `x + y + z = 2` with `x <= m`, `2y <= m`,
`2z <= m` forces `1 <= m`, i.e. `M >= 1/2`. -/
theorem weighted_max_lower_bound (x y z m : Int)
    (hsum : x + y + z = 2) (hx : x ≤ m)
    (hy : 2 * y ≤ m) (hz : 2 * z ≤ m) : 1 ≤ m := by omega

/-- Attainment at scale 4: residual `(2,1,1)/4 =
(1/2,1/4,1/4)`, weighted score `max(2,2,2)/4 = 1/2`. -/
theorem weighted_max_attained :
    2 + 1 + 1 = 4 ∧ (2 : Int) ≤ 2 ∧ 2 * 1 ≤ 2 ∧ 2 * 1 ≤ 2 := by
  decide

/-- Weighted least-squares point is not a weighted-maximum
solver: at scale 6 the LS residual `(4,1,1)/6 =
(2/3,1/6,1/6)` has weighted score `max(4,2,2)/6 = 2/3`,
strictly above the optimum `1/2` (score numerator 4 > 3 at
scale 6). Positive detection. -/
theorem weighted_ls_not_max_solver :
    4 + 1 + 1 = 6 ∧ (4 : Int) > 3 ∧ 2 * 1 ≤ 4 ∧ 2 * 1 ≤ 4 := by
  decide

/-- Least-squares optimality of `(4,1,1)` at scale 6 for the
weighted objective `x^2 + 4y^2 + 4z^2` (squared weights
`(1,2,2)`) on `x+y+z=6`: objective `>= 24`, equality at
`(4,1,1)`. SOS certificate: objective - 24 =
`(x-4)^2 + 4(y-1)^2 + 4(z-1)^2 + 8(x+y+z-6)`. -/
theorem weighted_ls_optimal (x y z : Int) (hsum : x + y + z = 6) :
    24 ≤ x * x + 4 * (y * y) + 4 * (z * z) := by
  have h1 : 0 ≤ (x - 4) * (x - 4) := sq_nonneg_int _
  have h2 : 0 ≤ (y - 1) * (y - 1) := sq_nonneg_int _
  have h3 : 0 ≤ (z - 1) * (z - 1) := sq_nonneg_int _
  have e1 : (x - 4) * (x - 4) = x * x - 8 * x + 16 := by
    rw [Int.sub_mul, Int.mul_sub, Int.mul_sub]; omega
  have e2 : (y - 1) * (y - 1) = y * y - 2 * y + 1 := by
    rw [Int.sub_mul, Int.mul_sub, Int.mul_sub]; omega
  have e3 : (z - 1) * (z - 1) = z * z - 2 * z + 1 := by
    rw [Int.sub_mul, Int.mul_sub, Int.mul_sub]; omega
  omega

/-- Explicit data: one integer triangle, transport coefficients
`(r_ba, r_cb, r_ca) = (1, 1, 0)`. Scalar curvature is 1. A separate
zero `Nat` cost is not that integer. Gluing of locally exact edge
data is the distinct statement `Diagnostics.local_exact_not_global`. -/
private theorem scalar_curvature_not_zero_cost :
    curvature 1 1 0 = 1 ∧ (0 : Nat) ≠ 1 := by
  refine ⟨?_, by decide⟩
  unfold curvature
  decide

#print axioms scalar_curvature_not_zero_cost

end Aleph.Discovery.CoveringDescent
