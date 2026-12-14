import Aleph.«0.4.1.11.3.GaugeCountermodels»
import Aleph.«0.4.1.11.0.MaximalGaugeEndpoint»
import Aleph.«0.4.1.12.1.PlanarRotationGauge»

/-!
# Aleph.Discovery.MCompatibleGauge

AuthorityEffect: None.

Piece 7 of the expansion of `Aleph.Discovery` from
`atlas/papers/003_projection_obstruction`: paper 030
(M-compatible gauge classification, PO-007/GS-001) and paper
040 (SO(k)-invariant gauge classification, PO-008/GS-002).
Both manuscripts fetched in full 2026-12-13
(`m_compatible_gauge_classification.md` 74 KB,
`so_k_invariant_gauge_classification.md` 39 KB).

Carrier discipline: exact `Int` gauges, scaled-integer
rotation fixtures (Pythagorean triples).  No `Real`, no
`sqrt`, no continuum `SO(k)`, Haar measure, Hahn-Banach or
convex-body/Minkowski correspondence is imported: those are
priced Terms.  What is kernel-checked here is the finite
residue: which monoid hypotheses do which work, by
countermodel, and where the finite carrier changes the
manuscript's iff statements.

Owner recovery (statement level, fetched 2026-12-13):
- `Aleph.MaximalGaugeEndpoint` (0.4.1.11.0) owns direction
  independence under a supplied norming hypothesis,
  proportionality from a unit split, single-orbit uniform
  weight, and the no-unit-split witness.  030 Lemma 4.1 /
  Cor 2 / Thm 4.2 / Prop 7.1 finite cores are withdrawn to
  it; only bridges and necessity witnesses are built here.
- `Aleph.PlanarRotationGauge` (0.4.1.12.1) owns sphere
  constancy under a transitive relation, proportionality
  from unit transitivity, and integer SO(2) transport /
  circle constancy.  040 Thm 3.1's radial step is withdrawn
  to it; the residue here is the scaled rational-rotation
  separation and the k = 1 boundary.
- `Aleph.SignedCoordinateGauge` (0.4.1.6.0) owns the
  signed-coordinate scalar classification; 030 Thm 3.2's
  invariance characterization is the residue below.
- Piece 5 `GaugeCountermodels` owns CE1-CE5, the swap
  identity, and CPTP-monotonicity scale-invariance
  (`monotone_scale`); reused, not rebuilt.

030 statements: M-compatible = faithful + absolutely
homogeneous + subadditive + `j (T x) <= ||T|| j x` for
`T in M` (operator norm for the declared ambient norm).
Endpoint Thm 4.2 / Prop 7.1 (not Thm 2.2, which is the
gauge/convex-body correspondence).  Corrections marked in
the ledger: the (P3) parenthetical claiming CPTP
contractivity "strictly selects" Schatten-1 contradicts
Example 3.6 of the same manuscript; the finite core below
agrees with 3.6.  Thm 3.3's iff needs real division
`a_i = x_i / y_i`; over integer diagonal contractions the
converse fails (countermodel below).

040 statements: Thm 3.1 (k >= 2) SO(k)-invariance forces
`j = c ||.||_2`; Thm 3.2 weighted mixed norm under declared
edgewise sum.  The manuscript itself prices the inner
product as imported with SO(k).  C25-C27 (holonomy
inequality, extreme-weight stability, McLachlan extension)
are WITHDRAWN in the claim ledger, excised v2.0.0, absent
from the current manuscript: verified, not formalized.
-/

namespace Aleph.Discovery.MCompatibleGauge

open Aleph.Discovery.GaugeCountermodels

/-! ## 030: compatibility predicate and order reversal -/

/-- Finite M-compatibility: gauge `j` on a carrier `V`,
monoid action `apply`, declared operator bound `opNorm`.
Faithfulness/homogeneity/subadditivity are separate
hypotheses in the manuscript; this is condition 4 alone. -/
def Compat {V M : Type} (apply : M → V → V) (opNorm : M → Int)
    (j : V → Int) : Prop :=
  ∀ (T : M) (x : V), j (apply T x) ≤ opNorm T * j x

/-- Corollary 1 (order reversal), finite form: enlarging
the monoid shrinks the compatible class.  Weak reduction;
strictness is the next witness. -/
theorem order_reversal {V M : Type} {apply : M → V → V}
    {opNorm : M → Int} {M₁ M₂ : M → Prop}
    (hsub : ∀ T, M₁ T → M₂ T) {j : V → Int}
    (h : ∀ T, M₂ T → ∀ x, j (apply T x) ≤ opNorm T * j x) :
    ∀ T, M₁ T → ∀ x, j (apply T x) ≤ opNorm T * j x :=
  fun T hT => h T (hsub T hT)

/-- Pointwise inequality for the identity action with bound one.
This statement supplies no monoid structure or gauge laws. -/
theorem trivial_admits_all (j : Int × Int → Int) (x : Int × Int) :
    j x ≤ 1 * j x := by omega

/-- Strictness of order reversal: the weighted gauge
`|a| + 2|b|` is trivial-monoid compatible but the swap
(bound 1, signed-permutation monoid) raises it:
`j (0,1) = 2 > 1 = j (1,0)`.  Enlarging `{id}` to signed
permutations strictly shrinks the class. -/
theorem weighted_not_swap_compat :
    ¬ (weightedGauge 0 1 ≤ 1 * weightedGauge 1 0) := by decide

/-! ## 030 Thm 3.2: signed permutations -/

/-- Unconditionality at k = 2: gauge depends only on
coordinate absolute values. -/
def Uncond (ν : Gauge2) : Prop :=
  ∀ a b, ν a b = ν (iabs a) (iabs b)

/-- Generator compatibility for the signed-permutation
group at bound 1: swap and both coordinate reflections do
not raise the gauge. -/
def SignedPermCompat (ν : Gauge2) : Prop :=
  (∀ a b, ν b a ≤ ν a b) ∧ (∀ a b, ν (-a) b ≤ ν a b)
    ∧ (∀ a b, ν a (-b) ≤ ν a b)

/-- Theorem 3.2 finite core (k = 2): signed-permutation
compatibility iff symmetric + unconditional.  The ambient
norm being signed-permutation-invariant (generators have
operator norm 1) is the priced hypothesis; here bound 1 is
declared. -/
theorem signedPerm_iff (ν : Gauge2) :
    SignedPermCompat ν ↔ Sym ν ∧ Uncond ν := by
  constructor
  · rintro ⟨hswap, hrefl1, hrefl2⟩
    have hsym : Sym ν := fun a b =>
      Int.le_antisymm (hswap b a) (hswap a b)
    have hsign1 : ∀ a b, ν (-a) b = ν a b := by
      intro a b
      apply Int.le_antisymm (hrefl1 a b)
      have h := hrefl1 (-a) b
      rwa [Int.neg_neg] at h
    have hsign2 : ∀ a b, ν a (-b) = ν a b := by
      intro a b
      apply Int.le_antisymm (hrefl2 a b)
      have h := hrefl2 a (-b)
      rwa [Int.neg_neg] at h
    refine ⟨hsym, fun a b => ?_⟩
    have step1 : ν a b = ν (iabs a) b := by
      rcases Int.le_total 0 a with ha | ha
      · rw [iabs_of_nonneg ha]
      · rw [iabs_of_nonpos ha, hsign1 a b]
    have step2 : ν (iabs a) b = ν (iabs a) (iabs b) := by
      rcases Int.le_total 0 b with hb | hb
      · rw [iabs_of_nonneg hb]
      · rw [iabs_of_nonpos hb, hsign2 (iabs a) b]
    rw [step1, step2]
  · rintro ⟨hsym, huncond⟩
    refine ⟨fun a b => by rw [hsym b a]; omega, fun a b => ?_,
      fun a b => ?_⟩
    · rw [huncond (-a) b, huncond a b, iabs_neg]; omega
    · rw [huncond a (-b), huncond a b, iabs_neg]; omega

/-- Separation: signed-permutation compatibility does not
select a gauge.  Max gauge and scalar `l1` are both
symmetric unconditional (hence compatible) and distinct:
`max (1,1) = 1 ≠ 2 = |1| + |1|`.  This is the finite form
of 030 §3.2 admitting all symmetric unconditional bodies,
and of 040's remark that signed-permutation symmetry alone
does not select `l2`. -/
theorem signedPerm_not_select :
    SignedPermCompat maxGauge
      ∧ SignedPermCompat (fun a b => iabs a + iabs b)
      ∧ maxGauge 1 1 ≠ iabs 1 + iabs 1 := by
  refine ⟨?_, ?_, by decide⟩
  · rw [signedPerm_iff]
    refine ⟨maxGauge_sym, fun a b => ?_⟩
    unfold maxGauge
    rw [iabs_of_nonneg (iabs_nonneg a),
      iabs_of_nonneg (iabs_nonneg b)]
  · rw [signedPerm_iff]
    refine ⟨fun a b => Int.add_comm _ _, fun a b => ?_⟩
    show iabs a + iabs b = iabs (iabs a) + iabs (iabs b)
    rw [iabs_of_nonneg (iabs_nonneg a),
      iabs_of_nonneg (iabs_nonneg b)]

/-! ## 030 Thm 3.3/3.4: diagonal contractions, finite boundary -/

/-- Coordinatewise monotonicity (Thm 3.3 conclusion side). -/
def CoordMono (ν : Gauge2) : Prop :=
  ∀ a b c d, iabs a ≤ iabs c → iabs b ≤ iabs d → ν a b ≤ ν c d

/-- Integer diagonal-contraction compatibility at bound 1:
scalars `s t` with `|s|, |t| ≤ 1` (so `s, t ∈ {-1,0,1}`)
do not raise the gauge. -/
def DiagCompat (ν : Gauge2) : Prop :=
  ∀ s t a b, iabs s ≤ 1 → iabs t ≤ 1 → ν (s * a) (t * b) ≤ ν a b

/-- Theorem 3.3, forward direction finite form:
coordinatewise monotone gauges are diagonal-contraction
compatible. -/
theorem diagCompat_of_mono {ν : Gauge2} (h : CoordMono ν) :
    DiagCompat ν := by
  intro s t a b hs ht
  apply h
  · rw [iabs_mul]
    calc iabs s * iabs a ≤ 1 * iabs a :=
          Int.mul_le_mul_of_nonneg_right hs (iabs_nonneg a)
      _ = iabs a := Int.one_mul _
  · rw [iabs_mul]
    calc iabs t * iabs b ≤ 1 * iabs b :=
          Int.mul_le_mul_of_nonneg_right ht (iabs_nonneg b)
      _ = iabs b := Int.one_mul _

/-- Boundary countermodel gauge for Thm 3.3 converse over
integers: depends only on the first coordinate, value 12
at `|a| = 2`, else `|a|`. -/
def spikeGauge : Gauge2 :=
  fun a _ => if iabs a = 2 then 12 else iabs a

/-- The spike gauge is integer-diagonal compatible:
integer contractions only apply `s ∈ {-1, 0, 1}`, which
preserve or zero `|a|`. -/
theorem spike_diagCompat : DiagCompat spikeGauge := by
  intro s t a b hs _ht
  unfold spikeGauge
  have hs' : s = -1 ∨ s = 0 ∨ s = 1 := by
    unfold iabs at hs
    split at hs <;> omega
  rcases hs' with rfl | rfl | rfl
  · rw [Int.neg_mul, Int.one_mul, iabs_neg]; omega
  · simp only [Int.zero_mul]
    unfold iabs
    split <;> omega
  · rw [Int.one_mul]; omega

/-- But the spike gauge is not coordinatewise monotone:
`|2| ≤ |3|` yet `12 = ν 2 0 > ν 3 0 = 3`.  So Thm 3.3's
iff fails over integer diagonal contractions; the
manuscript proof divides (`a_i = x_i / y_i`), and real
scalars are a load-bearing priced Term, not decoration.
Same for Thm 3.4's cone form at integer scalars. -/
theorem spike_not_mono : ¬ CoordMono spikeGauge := by
  intro h
  have := h 2 0 3 0 (by decide) (by decide)
  have h2 : spikeGauge 2 0 = 12 := rfl
  have h3 : spikeGauge 3 0 = 3 := rfl
  rw [h2, h3] at this
  omega

/-! ## 030 Thm 4.2 / Prop 7.1: endpoint bridges + necessity -/

/-- Lemma 4.1 / Corollary 2 finite core is owned by
`Aleph.MaximalGaugeEndpoint.direction_independence`:
compatibility plus a supplied norming transport (the
Hahn-Banach output, priced) forces direction independence
on the unit sphere.  Bridge, not a rebuild. -/
theorem direction_independence_bridge {V Endo : Type}
    (norm j : V → Nat) (apply : Endo → V → V)
    (opNorm : Endo → Nat)
    (h_compat : ∀ (T : Endo) (x : V),
      j (apply T x) ≤ opNorm T * j x)
    (h_norming : ∀ u v : V, norm u = 1 → norm v = 1 →
      ∃ T : Endo, opNorm T ≤ 1 ∧ apply T u = v) :
    ∀ u v : V, norm u = 1 → norm v = 1 → j u = j v :=
  Aleph.MaximalGaugeEndpoint.direction_independence
    norm j apply opNorm h_compat h_norming

/-- Single-orbit uniform weight is owned by
`Aleph.MaximalGaugeEndpoint.uniform_weight_of_orbit`.
Bridge, not a rebuild. -/
theorem orbit_weight_bridge {Edge : Type}
    (SameOrbit : Edge → Edge → Prop) (w : Edge → Nat)
    (e0 : Edge) (orbit : ∀ e, SameOrbit e e0)
    (invariance : ∀ e₁ e₂, SameOrbit e₁ e₂ → w e₁ = w e₂) :
    ∀ e, w e = w e0 :=
  Aleph.MaximalGaugeEndpoint.uniform_weight_of_orbit
    SameOrbit w e0 orbit invariance

/-- Proposition 7.1 finite form (two edges, 1-dimensional
stalks): per-edge gauges `w₁|a|`, `w₂|b|` with positive
weights (faithfulness P2) and single-orbit weight equality
(P4) collapse to the scalar sum `α (|a| + |b|)`.  Without
P4 the weighted form is the endpoint (piece 5
`weightedGauge_not_scalarL1`). -/
theorem prop71_two_edge {w : Bool → Int} (hw : ∀ e, 0 < w e)
    (horbit : ∀ e₁ e₂, w e₁ = w e₂) (a b : Int) :
    w false * iabs a + w true * iabs b
      = w false * (iabs a + iabs b) ∧ 0 < w false := by
  have hInt : w true = w false := horbit true false
  refine ⟨by rw [hInt, Int.mul_add], hw false⟩

/-- Necessity of (P1) edge additivity (S9b row 1), finite
form: max aggregation is faithful, homogeneous,
subadditive, symmetric — but not edge-additive
(`maxGauge_not_sepAdd`, piece 5).  Dropping P1 admits
`l∞`-type aggregation. -/
theorem p1_necessity :
    Homog maxGauge ∧ Subadd maxGauge ∧ Sym maxGauge
      ∧ ¬ SepAdd maxGauge :=
  ⟨maxGauge_homog, maxGauge_subadd, maxGauge_sym,
    maxGauge_not_sepAdd⟩

/-- Necessity of (P2) faithfulness (S9b row 2): the zero
gauge is edge-additive, homogeneous, subadditive and
compatible with every monoid, but not faithful. -/
theorem p2_necessity :
    SepAdd (fun _ _ => 0) ∧ Homog (fun _ _ => 0)
      ∧ Subadd (fun _ _ => 0)
      ∧ ¬ (∀ a b, (0 : Int) = 0 ↔ a = 0 ∧ b = 0) := by
  refine ⟨fun a b => rfl, fun c a b => by
      rw [Int.mul_zero],
    fun a b c d => by show (0:Int) ≤ 0 + 0; omega, ?_⟩
  intro h
  have := (h 1 0).mp rfl
  omega

/-- Necessity of (P3) maximal symmetry (S9b row 3): the
anisotropic weighted gauge is edge-additive, homogeneous,
subadditive, faithful on the diagonal test — but the
bound-1 swap transport raises it, so it is not
maximal-symmetry compatible. -/
theorem p3_necessity :
    SepAdd weightedGauge ∧ Homog weightedGauge
      ∧ Subadd weightedGauge
      ∧ ¬ (weightedGauge 0 1 ≤ 1 * weightedGauge 1 0) :=
  ⟨weightedGauge_sepAdd, weightedGauge_homog,
    weightedGauge_subadd, weighted_not_swap_compat⟩

/-- Necessity of (P4) edge uniformity (S9b row 4): the
weighted sum satisfies P1-P3 finite forms but is not a
scalar multiple of the unweighted sum (piece 5).  Maximal
local symmetry alone does not fix cross-edge weights. -/
theorem p4_necessity :
    SepAdd weightedGauge ∧ ¬ ScalarL1 weightedGauge :=
  ⟨weightedGauge_sepAdd, weightedGauge_not_scalarL1⟩

/-- Correction witness for the (P3) parenthetical: CPTP
contractivity does not strictly select a gauge.  Finite
core (piece 5 `monotone_scale`): monotonicity under a
declared contraction is scale-invariant, and two distinct
gauges are both monotone under halving.  This agrees with
030 Example 3.6 and contradicts the §1.3 parenthetical;
the CPTP class itself is a priced Term. -/
theorem cptp_monotone_not_select_finite :
    MonotoneUnder iabs (fun x => x / 2)
      ∧ MonotoneUnder (fun x => 2 * iabs x) (fun x => x / 2)
      ∧ (2 * iabs 1 ≠ iabs 1) :=
  ⟨halving_monotone, doubled_gauge_distinct_monotone.1,
    doubled_gauge_distinct_monotone.2⟩

/-! ## 040 Thm 3.1: scaled rational rotations, k = 1 boundary -/

/-- Squared Euclidean gauge (exact; `sqrt` is a Term). -/
def sqGauge (a b : Int) : Int := a * a + b * b

/-- Pythagorean rotation fixture: the scaled rotation
`[[3,-4],[4,3]]` (5 times the rational rotation with
cos = 3/5, sin = 4/5) scales the squared gauge by exactly
25.  Rational rotations are dense in SO(2) — density and
continuity are priced Terms; this identity is exact. -/
theorem pyth_rotation_sq (x y : Int) :
    sqGauge (3 * x - 4 * y) (4 * x + 3 * y) = 25 * sqGauge x y := by
  unfold sqGauge
  grind

/-- The coordinate `l1` gauge is not invariant under the
same rotation, even in scaled form: at `(5,0)` the rotated
point is `(15,20)`, `l1` value 35 ≠ 25 = 5 · 5.  Positive
detection: rotation invariance separates `l2` from `l1`
exactly, no sqrt needed. -/
theorem l1_not_rotation_invariant :
    iabs (3 * 5 - 4 * 0) + iabs (4 * 5 + 3 * 0)
      ≠ 5 * (iabs 5 + iabs 0) := by decide

/-- Max gauge likewise fails scaled rotation invariance:
`max (15,20) = 20 ≠ 25`.  Signed-permutation symmetry
(max gauge) is strictly weaker than rotation invariance. -/
theorem max_not_rotation_invariant :
    maxGauge (3 * 5 - 4 * 0) (4 * 5 + 3 * 0)
      ≠ 5 * maxGauge 5 0 := by decide

/-- Thm 3.1 radial step is owned by
`Aleph.PlanarRotationGauge`: an invariant gauge is constant
on the integer circle.  Bridge, not a rebuild.  General-k
sphere transitivity and the Euclidean norm itself are
priced Terms (040's own import register I1-I3). -/
theorem circle_const_bridge (j : Int × Int → Nat)
    (h_inv : ∀ (R : Aleph.PlanarRotationGauge.SO2Int)
      (x : Int × Int),
      j (R.mulVec x) = j x)
    (u v : Int × Int)
    (hu : Aleph.PlanarRotationGauge.onIntCircle u)
    (hv : Aleph.PlanarRotationGauge.onIntCircle v) :
    j u = j v :=
  Aleph.PlanarRotationGauge.so2_circle_const j h_inv u v hu hv

/-- k = 1 boundary: SO(1) = {1}, so invariance is vacuous
and does not select a gauge — `|x|` and `2|x|` are both
faithful homogeneous and identity-invariant, and distinct.
The manuscript's k = 1 conclusion (proportional to `|.|`)
comes from homogeneity alone (piece 5 `homog_k1`), not
from transitivity: the sphere {±1} is not one SO(1) orbit,
yet `j 1 = j (-1)` is forced by homogeneity at c = -1. -/
theorem k1_invariance_vacuous :
    (∀ x : Int, iabs x = iabs x)
      ∧ (∀ x : Int, 2 * iabs x = 2 * iabs x)
      ∧ (∀ c x : Int, iabs (c * x) = iabs c * iabs x)
      ∧ (∀ c x : Int, 2 * iabs (c * x) = iabs c * (2 * iabs x))
      ∧ (2 * iabs 1 ≠ iabs 1) := by
  refine ⟨fun _ => rfl, fun _ => rfl, fun c x => iabs_mul c x,
    fun c x => by rw [iabs_mul]; grind, by decide⟩

/-- Selection mechanism comparison (040 vs 050
PL-000BN-1): distinct mechanisms, proved.  Rotation
invariance is a *shape* constraint — it refutes `l1` and
max gauges outright (above) while admitting every scalar
multiple of the squared gauge (scaled form).  Monotonicity
is scale-invariant and refutes nothing by shape: it admits
distinct gauges of different shapes whenever it admits one
(piece 5 `monotone_scale`).  Neither fixes normalization;
only rotation invariance fixes shape. -/
theorem selection_mechanisms_distinct :
    (∀ x y, sqGauge (3 * x - 4 * y) (4 * x + 3 * y)
        = 25 * sqGauge x y)
      ∧ (∀ c x y, (c * sqGauge (3 * x - 4 * y) (4 * x + 3 * y)
          = 25 * (c * sqGauge x y)))
      ∧ iabs (3 * 5 - 4 * 0) + iabs (4 * 5 + 3 * 0)
          ≠ 5 * (iabs 5 + iabs 0) := by
  refine ⟨pyth_rotation_sq, fun c x y => by
    rw [pyth_rotation_sq]; grind, l1_not_rotation_invariant⟩

/-- Thm 3.2 finite form (two edges): declared edgewise sum
of local gauges `c₁·sq`, `c₂·sq` is the weighted mixed
form; orbit-equal weights collapse to scalar; unequal
weights do not (witness at unit defects).  The outer sum
is declared, not derived from rotation symmetry — the
manuscript's own remark, here as exact algebra. -/
theorem thm32_two_edge (c₁ c₂ : Int) (h : c₁ = c₂)
    (a b c d : Int) :
    c₁ * sqGauge a b + c₂ * sqGauge c d
      = c₁ * (sqGauge a b + sqGauge c d) := by
  rw [← h]; grind

theorem thm32_unequal_weights_not_scalar :
    ¬ ∃ c : Int, ∀ a b d e : Int,
      1 * sqGauge a b + 2 * sqGauge d e
        = c * (sqGauge a b + sqGauge d e) := by
  rintro ⟨c, hc⟩
  have h1 := hc 1 0 0 0
  have h2 := hc 0 0 1 0
  unfold sqGauge at h1 h2
  omega

/-- Degenerate stalk boundary: on the zero stalk every
gauge value is forced by homogeneity, and faithfulness is
vacuous; maximal symmetry selects nothing because there is
nothing to select.  Zero vector: every homogeneous gauge
vanishes at 0. -/
theorem zero_vector_gauge {ν : Gauge2} (h : Homog ν) :
    ν 0 0 = 0 := by
  have := h 0 1 1
  simp only [Int.zero_mul] at this
  rw [show iabs 0 = 0 from rfl, Int.zero_mul] at this
  exact this

end Aleph.Discovery.MCompatibleGauge
