import Aleph.«0.4.1.11.0.MaximalGaugeEndpoint»

/-!
# Unit transport and the integer circle

Source: `atlas/papers/003_projection_obstruction/040_so_k_invariant_gauge_classification`,
Theorem 3.1 and `gs002_l003_02_s_ok_local_gauge`. The paper uses a real
normed space and `SO(2)` on `ℝ × ℝ`. This module splits that argument into
two Init readings.

`sphere_const_of_unit_transitive` says a gauge invariant under a relation is
constant on any set the relation joins. `gauge_of_unit_transitive` adds the
radial split from `Aleph.MaximalGaugeEndpoint` and concludes proportionality.
Neither statement constructs `SO(k)`.

`SO2Int` is the integer matrix `[[a, -b], [b, a]]` with `a² + b² = 1`.
The determinant and transport identities are the same polynomial identities
as in the paper, stated on `Int`. On the integer circle they produce a matrix
sending any unit pair to any other, so an invariant gauge is constant there.

AuthorityEffect: None.

Terms: the unit predicate, the relation, and the integer matrix entries are
supplied. The square identities hold on `Int`.
-/

namespace Aleph.PlanarRotationGauge

open Aleph.MaximalGaugeEndpoint

theorem sphere_const_of_unit_transitive
    {V : Type}
    (j : V → Nat)
    (unit : V → Prop)
    (Related : V → V → Prop)
    (unit_transitive : ∀ u v, unit u → unit v → Related u v)
    (invariant : ∀ u v, Related u v → j u = j v) :
    ∀ u v, unit u → unit v → j u = j v :=
  fun u v hu hv => invariant u v (unit_transitive u v hu hv)

theorem gauge_of_unit_transitive
    {V : Type}
    (norm j : V → Nat)
    (scale : Nat → V → V)
    (unit : V → Prop)
    (Related : V → V → Prop)
    (u0 : V)
    (hu0 : norm u0 = 1)
    (hunit : ∀ u, norm u = 1 ↔ unit u)
    (unit_transitive : ∀ u v, unit u → unit v → Related u v)
    (invariant : ∀ u v, Related u v → j u = j v)
    (hhom : ∀ a u, j (scale a u) = a * j u)
    (hsplit : ∀ x, ∃ ux, x = scale (norm x) ux ∧ (norm x = 0 ∨ norm ux = 1)) :
    ∀ x, j x = j u0 * norm x := by
  have hconst : ∀ u, norm u = 1 → j u = j u0 := by
    intro u hu
    exact sphere_const_of_unit_transitive j unit Related unit_transitive invariant
      u u0 (hunit u |>.mp hu) (hunit u0 |>.mp hu0)
  exact gauge_proportional_of_split norm j scale u0 hu0 hconst hhom hsplit

structure SO2Int where
  a : Int
  b : Int
  det : a * a + b * b = 1

def SO2Int.mulVec (R : SO2Int) (x : Int × Int) : Int × Int :=
  (R.a * x.1 - R.b * x.2, R.b * x.1 + R.a * x.2)

def onIntCircle (x : Int × Int) : Prop :=
  x.1 * x.1 + x.2 * x.2 = 1

theorem det_identity (u v : Int × Int) :
    (u.1 * v.1 + u.2 * v.2) * (u.1 * v.1 + u.2 * v.2) +
        (u.1 * v.2 - u.2 * v.1) * (u.1 * v.2 - u.2 * v.1) =
      (u.1 * u.1 + u.2 * u.2) * (v.1 * v.1 + v.2 * v.2) := by
  grind

theorem transport_first (u v : Int × Int) :
    (u.1 * v.1 + u.2 * v.2) * u.1 - (u.1 * v.2 - u.2 * v.1) * u.2 =
      (u.1 * u.1 + u.2 * u.2) * v.1 := by
  grind

theorem transport_second (u v : Int × Int) :
    (u.1 * v.2 - u.2 * v.1) * u.1 + (u.1 * v.1 + u.2 * v.2) * u.2 =
      (u.1 * u.1 + u.2 * u.2) * v.2 := by
  grind

theorem rotation_preserves_square (a b x y : Int) :
    (a * x - b * y) * (a * x - b * y) + (b * x + a * y) * (b * x + a * y) =
      (a * a + b * b) * (x * x + y * y) := by
  grind

theorem so2_preserves_square (R : SO2Int) (x : Int × Int) :
    let y := R.mulVec x
    y.1 * y.1 + y.2 * y.2 = x.1 * x.1 + x.2 * x.2 := by
  have h := rotation_preserves_square R.a R.b x.1 x.2
  rw [R.det] at h
  simpa [SO2Int.mulVec, Int.one_mul] using h

def SO2Related (u v : Int × Int) : Prop :=
  ∃ R : SO2Int, R.mulVec u = v

theorem so2_transitive_on_circle (u v : Int × Int)
    (hu : onIntCircle u) (hv : onIntCircle v) :
    ∃ R : SO2Int, R.mulVec u = v := by
  let a := u.1 * v.1 + u.2 * v.2
  let b := u.1 * v.2 - u.2 * v.1
  have hdet : a * a + b * b = 1 := by
    have hid := det_identity u v
    unfold onIntCircle at hu hv
    rw [hid, hu, hv, Int.mul_one]
  refine ⟨⟨a, b, hdet⟩, ?_⟩
  apply Prod.ext
  · have h1 := transport_first u v
    unfold onIntCircle at hu
    rw [hu, Int.one_mul] at h1
    simpa [SO2Int.mulVec, a, b] using h1
  · have h2 := transport_second u v
    unfold onIntCircle at hu
    rw [hu, Int.one_mul] at h2
    simpa [SO2Int.mulVec, a, b] using h2

theorem so2_unit_transitive (u v : Int × Int)
    (hu : onIntCircle u) (hv : onIntCircle v) :
    SO2Related u v :=
  so2_transitive_on_circle u v hu hv

theorem so2_circle_const (j : Int × Int → Nat)
    (h_inv : ∀ (R : SO2Int) (x : Int × Int), j (R.mulVec x) = j x)
    (u v : Int × Int) (hu : onIntCircle u) (hv : onIntCircle v) :
    j u = j v := by
  rcases so2_transitive_on_circle u v hu hv with ⟨R, hR⟩
  rw [← hR, h_inv]


/-! ## Wave 2 (paper 040): finite rotation subgroup does not select

AuthorityEffect: None.  Invariance under the finite quarter-turn group
`C₄ ⊂ SO(2)` (and under a reflection) is shared by the `ℓ¹` and `ℓ∞`
gauges, which are not scalar multiples.  A finite collection of
rotations therefore does not imply the `SO(k)` classification
(040 Theorem 3.1); transitivity on the circle (`so2_circle_const`,
for the integer circle) or the continuum group is load-bearing.
No `Real`, `sqrt`, or Lie-group structure is imported. -/

/-- Quarter-turn rotation. -/
def quarterTurn (p : Int × Int) : Int × Int := (-p.2, p.1)

def l1Gauge2 (p : Int × Int) : Nat := p.1.natAbs + p.2.natAbs

def maxGauge2 (p : Int × Int) : Nat := max p.1.natAbs p.2.natAbs

theorem l1Gauge2_quarterTurn_invariant (p : Int × Int) :
    l1Gauge2 (quarterTurn p) = l1Gauge2 p := by
  simp [quarterTurn, l1Gauge2, Int.natAbs_neg, Nat.add_comm]

theorem maxGauge2_quarterTurn_invariant (p : Int × Int) :
    maxGauge2 (quarterTurn p) = maxGauge2 p := by
  simp [quarterTurn, maxGauge2, Int.natAbs_neg, Nat.max_comm]

theorem l1Gauge2_reflection_invariant (p : Int × Int) :
    l1Gauge2 (p.2, p.1) = l1Gauge2 p := by
  simp [l1Gauge2, Nat.add_comm]

theorem maxGauge2_reflection_invariant (p : Int × Int) :
    maxGauge2 (p.2, p.1) = maxGauge2 p := by
  simp [maxGauge2, Nat.max_comm]

/-- Finite-subgroup invariance does not select a shape: both gauges
above are quarter-turn invariant, agree on the axis unit, and are
not scalar multiples of each other. -/
theorem quarterTurn_invariance_not_select :
    (∀ p, l1Gauge2 (quarterTurn p) = l1Gauge2 p) ∧
    (∀ p, maxGauge2 (quarterTurn p) = maxGauge2 p) ∧
    l1Gauge2 (1, 0) = maxGauge2 (1, 0) ∧
    ¬ ∃ c : Nat, ∀ p, maxGauge2 p = c * l1Gauge2 p := by
  refine ⟨l1Gauge2_quarterTurn_invariant, maxGauge2_quarterTurn_invariant,
    rfl, ?_⟩
  rintro ⟨c, hc⟩
  have h1 := hc (1, 0)
  have h2 := hc (1, 1)
  simp [l1Gauge2, maxGauge2] at h1 h2
  omega

#print axioms quarterTurn_invariance_not_select
#print axioms l1Gauge2_quarterTurn_invariant
#print axioms maxGauge2_quarterTurn_invariant

#print axioms sphere_const_of_unit_transitive
#print axioms gauge_of_unit_transitive
#print axioms so2_transitive_on_circle
#print axioms so2_preserves_square
#print axioms so2_circle_const

end Aleph.PlanarRotationGauge
