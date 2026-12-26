import Aleph.«0.4.1.3.0.CoordinateWiseGauge»
import Aleph.«0.4.1.6.0.SignedCoordinateGauge»
import Aleph.«0.4.1.7.1.OrbitWeights»
import Aleph.«0.4.1.11.0.MaximalGaugeEndpoint»
import Aleph.«0.4.1.11.3.GaugeCountermodels»
import Aleph.«0.4.1.11.4.MCompatibleGauge»
import Aleph.«0.4.1.12.0.TriangleSeparation»
import Aleph.«0.4.1.12.1.PlanarRotationGauge»
import Aleph.«0.4.1.12.2.CycleQuotient»
import Aleph.«0.4.1.12.4.ClosureDualBound»
import Aleph.«0.4.1.12.5.AnchoredCycle»
import Aleph.«0.4.1.13.0.CoveringDescent»

/-!
# Proved gauge and covering rows shipped as Discovery theorems

Each statement is the existing finite proof. There is no second
derivation. Real `SO(k)`, Hahn-Banach, and Haar stay outside.
-/

universe u v

namespace Aleph.Discovery

open GaugeCountermodels
open MCompatibleGauge
open CoveringDescent

/-- 020 C1. H2–H5 force edgewise ℓ¹, graph invariance forces the
orbit-weighted total, and edge-transitivity forces the unweighted total. -/
theorem po020_c1 :
    (∀ {ν : Gauge2}, Sym ν → SepAdd ν → Homog ν → ScalarL1 ν) ∧
      (∀ {V : Type u} {E : Type v} {src tgt : E → V} (edges : List E)
          (mass weight : E → Nat)
          (invariant :
            ∀ e f, Aleph.OrbitWeights.edgeRelated src tgt e f → weight e = weight f),
          Aleph.CoordinateWiseGauge.sumList (edges.map (fun e => weight e * mass e)) =
            Aleph.CoordinateWiseGauge.sumList
              (edges.map (fun e =>
                Aleph.OrbitWeights.orbitWeight weight invariant (Quot.mk _ e) * mass e))) ∧
        (∀ {V : Type u} {E : Type v} {src tgt : E → V} (edges : List E)
            (mass weight : E → Nat)
            (invariant :
              ∀ e f, Aleph.OrbitWeights.edgeRelated src tgt e f → weight e = weight f)
            (base : E) (transitive : ∀ e, Aleph.OrbitWeights.edgeRelated src tgt base e),
            Aleph.CoordinateWiseGauge.sumList (edges.map (fun e => weight e * mass e)) =
              weight base * Aleph.CoordinateWiseGauge.sumList (edges.map mass)) :=
  ⟨fun {_} h2 h3 h5 => thm1_k2 h2 h3 h5,
   fun {_ _ _ _} edges mass weight invariant =>
     Aleph.OrbitWeights.orbit_weighted_total edges mass weight invariant,
   fun {_ _ _ _} edges mass weight invariant base transitive =>
     Aleph.OrbitWeights.transitivity_forces_uniform_total
       edges mass weight invariant base transitive⟩

/-- 020 C8. A coordinatewise integer ℓ¹ gauge is the weighted absolute sum. -/
theorem po020_c8 {n : Nat} (A : Aleph.SignedCoordinateGauge.CoordIntL1 n)
    (x : Fin n → Int) :
    A.ν x = Aleph.SignedCoordinateGauge.coordWeighted (fun i => A.ν (Aleph.SignedCoordinateGauge.basis i)) x :=
  Aleph.SignedCoordinateGauge.coord_int_l1_weighted A x

/-- 020 C9. Orbit weights add to the weighted edge total. -/
theorem po020_c9 {V : Type u} {E : Type v} {src tgt : E → V}
    (edges : List E) (mass weight : E → Nat)
    (invariant : ∀ e f, Aleph.OrbitWeights.edgeRelated src tgt e f → weight e = weight f) :
    Aleph.CoordinateWiseGauge.sumList (edges.map (fun e => weight e * mass e)) =
      Aleph.CoordinateWiseGauge.sumList
        (edges.map (fun e =>
          Aleph.OrbitWeights.orbitWeight weight invariant (Quot.mk _ e) * mass e)) :=
  Aleph.OrbitWeights.orbit_weighted_total edges mass weight invariant

/-- 020 C10. Edge transitivity forces one uniform weighted total. -/
theorem po020_c10 {V : Type u} {E : Type v} {src tgt : E → V}
    (edges : List E) (mass weight : E → Nat)
    (invariant : ∀ e f, Aleph.OrbitWeights.edgeRelated src tgt e f → weight e = weight f)
    (base : E) (transitive : ∀ e, Aleph.OrbitWeights.edgeRelated src tgt base e) :
    Aleph.CoordinateWiseGauge.sumList (edges.map (fun e => weight e * mass e)) =
      weight base * Aleph.CoordinateWiseGauge.sumList (edges.map mass) :=
  Aleph.OrbitWeights.transitivity_forces_uniform_total edges mass weight invariant base transitive

/-- 020 C14. A fixed weight profile factors through the per-edge diagnostic:
the total is the sum of the weighted edge readings, so equal readings agree. -/
theorem po020_c14 (w d1 d2 : List Nat) (h : d1 = d2) :
    Aleph.CoordinateWiseGauge.sumList (List.zipWith (· * ·) w d1) =
        Aleph.CoordinateWiseGauge.dotLists w d1 ∧
      Aleph.CoordinateWiseGauge.dotLists w d1 =
        Aleph.CoordinateWiseGauge.dotLists w d2 := by
  exact ⟨rfl, Aleph.CoordinateWiseGauge.fixed_profile_factors w d1 d2 h⟩

/-- 020 C16. The ℓ¹ and squared ℓ² gauges share the zero kernel and still disagree at `(1, 1)`. -/
theorem po020_c16 (x y : Int) :
    (x.natAbs + y.natAbs = 0 ↔ x = 0 ∧ y = 0) ∧
      (Aleph.SignedCoordinateGauge.l2sq x y = 0 ↔ x = 0 ∧ y = 0) ∧
      Aleph.SignedCoordinateGauge.l2sq 1 1 ≠ ((1 : Int).natAbs + (1 : Int).natAbs) ^ 2 := by
  refine ⟨?_, ?_, Aleph.SignedCoordinateGauge.equal_zero_kernel_different_geometry⟩
  · simp [Int.natAbs_eq_zero]
  · rw [← Aleph.SignedCoordinateGauge.l1_and_l2sq_same_zero]
    simp [Int.natAbs_eq_zero]

/-- 030 claim 5. Enlarging the monoid shrinks the compatible class. -/
theorem po030_5 {V M : Type} {apply : M → V → V} {opNorm : M → Int} {M₁ M₂ : M → Prop}
    (hsub : ∀ T, M₁ T → M₂ T) {j : V → Int}
    (h : ∀ T, M₂ T → ∀ x, j (apply T x) ≤ opNorm T * j x) :
    ∀ T, M₁ T → ∀ x, j (apply T x) ≤ opNorm T * j x :=
  order_reversal hsub h

/-- 030 claim 6. A split contraction makes the gauge proportional to the norm. -/
theorem po030_6 {V : Type} (norm j : V → Nat) (scale : Nat → V → V) (u0 : V)
    (hu0 : norm u0 = 1) (hconst : ∀ u, norm u = 1 → j u = j u0)
    (hhom : ∀ a u, j (scale a u) = a * j u)
    (hsplit : ∀ x, ∃ ux, x = scale (norm x) ux ∧ (norm x = 0 ∨ norm ux = 1)) :
    ∀ x, j x = j u0 * norm x :=
  Aleph.MaximalGaugeEndpoint.gauge_proportional_of_split norm j scale u0 hu0 hconst hhom hsplit

/-- 030 claim 8 and 040 C5. Unit transitivity forces the gauge on the reached units. -/
theorem po_gauge_of_unit_transitive {V : Type} (norm j : V → Nat) (scale : Nat → V → V)
    (unit : V → Prop) (Related : V → V → Prop) (u0 : V) (hu0 : norm u0 = 1)
    (hunit : ∀ u, norm u = 1 ↔ unit u)
    (unit_transitive : ∀ u v, unit u → unit v → Related u v)
    (invariant : ∀ u v, Related u v → j u = j v)
    (hhom : ∀ a u, j (scale a u) = a * j u)
    (hsplit : ∀ x, ∃ ux, x = scale (norm x) ux ∧ (norm x = 0 ∨ norm ux = 1)) :
    ∀ x, j x = j u0 * norm x :=
  Aleph.PlanarRotationGauge.gauge_of_unit_transitive norm j scale unit Related u0 hu0
    hunit unit_transitive invariant hhom hsplit

/-- 030 claim 9. The integer circle relation forces a constant gauge value. -/
theorem po030_9 (j : Int × Int → Nat)
    (h_inv : ∀ (R : Aleph.PlanarRotationGauge.SO2Int) (x : Int × Int),
      j (R.mulVec x) = j x)
    (u v : Int × Int) (hu : Aleph.PlanarRotationGauge.onIntCircle u)
    (hv : Aleph.PlanarRotationGauge.onIntCircle v) :
    j u = j v :=
  circle_const_bridge j h_inv u v hu hv

/-- 030 claim 10. Signed-permutation gauges are exactly the symmetric unconditional ones. -/
theorem po030_10 (ν : Gauge2) : SignedPermCompat ν ↔ Sym ν ∧ Uncond ν :=
  signedPerm_iff ν

/-- 030 claim 11. Coordinate monotonicity implies diagonal compatibility. -/
theorem po030_11 {ν : Gauge2} (h : CoordMono ν) : DiagCompat ν :=
  diagCompat_of_mono h

/-- 030 claim 15. The identity action with bound one admits every vector. -/
theorem po030_15 (j : Int × Int → Int) (x : Int × Int) : j x ≤ 1 * j x :=
  trivial_admits_all j x

/-- 030 claim 16. Direction independence is the two-sided unit comparison. -/
theorem po030_16 {V Endo : Type} (norm j : V → Nat) (apply : Endo → V → V)
    (opNorm : Endo → Nat)
    (h_compat : ∀ (T : Endo) (x : V), j (apply T x) ≤ opNorm T * j x)
    (h_norming : ∀ u v : V, norm u = 1 → norm v = 1 →
      ∃ T : Endo, opNorm T ≤ 1 ∧ apply T u = v) :
    ∀ u v : V, norm u = 1 → norm v = 1 → j u = j v :=
  Aleph.MaximalGaugeEndpoint.direction_independence norm j apply opNorm h_compat h_norming

/-- 030 claim 20. One positive orbit weight collapses the two-edge absolute sum. -/
theorem po030_20 {w : Bool → Int} (hw : ∀ e, 0 < w e) (horbit : ∀ e₁ e₂, w e₁ = w e₂)
    (a b : Int) :
    w false * iabs a + w true * iabs b = w false * (iabs a + iabs b) ∧ 0 < w false :=
  prop71_two_edge hw horbit a b

/-- 040 C1 and C9. An integer circle joined by SO(2) carries a constant gauge. -/
theorem po_so2_circle_const (j : Int × Int → Nat)
    (h_inv : ∀ (R : Aleph.PlanarRotationGauge.SO2Int) (x : Int × Int),
      j (R.mulVec x) = j x)
    (u v : Int × Int) (hu : Aleph.PlanarRotationGauge.onIntCircle u)
    (hv : Aleph.PlanarRotationGauge.onIntCircle v) :
    j u = j v :=
  Aleph.PlanarRotationGauge.so2_circle_const j h_inv u v hu hv

/-- 040 C13. Equal circulation is the anchored coset relation. -/
theorem po040_c13 {n : Nat} (η θ : Fin (n + 1) → Int) :
    Aleph.CycleQuotient.finSum θ = Aleph.CycleQuotient.finSum η ↔
      ∃ tail : Fin n → Int, θ = fun e => η e + Aleph.AnchoredCycle.anchored tail e :=
  Aleph.AnchoredCycle.same_circulation_iff_anchored_coset η θ

/-- 040 C14. One-edge circulation is the normalized cycle quotient. -/
theorem po040_c14 {n : Nat} (e0 : Fin n) (S : Int) :
    (∀ η : Fin n → Int, Aleph.CycleQuotient.finSum η = S →
        S.natAbs ≤ Aleph.CycleQuotient.l1Cost η) ∧
      Aleph.CycleQuotient.finSum (Aleph.CycleQuotient.singleEdge e0 S) = S ∧
        Aleph.CycleQuotient.l1Cost (Aleph.CycleQuotient.singleEdge e0 S) = S.natAbs :=
  Aleph.CycleQuotient.normalized_cycle_quotient e0 S

/-- 040 C15. One-edge weighted circulation is the weighted cycle quotient. -/
theorem po040_c15 {n : Nat} (w : Fin n → Nat) (eMin : Fin n) (S : Int)
    (hmin : ∀ e, w eMin ≤ w e) :
    (∀ η : Fin n → Int, Aleph.CycleQuotient.finSum η = S →
        w eMin * S.natAbs ≤ Aleph.CycleQuotient.weightedCost w η) ∧
      Aleph.CycleQuotient.finSum (Aleph.CycleQuotient.singleEdge eMin S) = S ∧
        Aleph.CycleQuotient.weightedCost w (Aleph.CycleQuotient.singleEdge eMin S) =
          w eMin * S.natAbs :=
  Aleph.CycleQuotient.weighted_cycle_quotient w eMin S hmin

/-- 040 C16. The normalized triangle observer costs separate. -/
theorem po040_c16 :
    Aleph.TriangleSeparation.coordinateSeparableTriangleCost ^ 2 ≠
      Aleph.TriangleSeparation.euclideanTriangleSquaredCost :=
  Aleph.TriangleSeparation.normalized_triangle_observer_separation

theorem sumList_replicate_one :
    ∀ k, Aleph.CoordinateWiseGauge.sumList (List.replicate k (1 : Nat)) = k := by
  intro k
  induction k with
  | zero => simp [List.replicate, Aleph.CoordinateWiseGauge.sumList]
  | succ k ih =>
    simp [List.replicate_succ, Aleph.CoordinateWiseGauge.sumList, ih, Nat.add_comm]

theorem map_sq_ones (k : Nat) :
    ((List.replicate k (1 : Nat)).map (fun n => n * n)) = List.replicate k 1 := by
  induction k with
  | zero => simp
  | succ k ih =>
    simp [List.replicate_succ, ih]

/-- 040 C17. The normalized triangle separates the two observer classes,
weights scale that separation, and the diagonal ones-vector scales by dimension. -/
theorem po040_c17 (k aMin : Nat) (hk : 1 ≤ k) :
    Aleph.TriangleSeparation.coordinateSeparableTriangleCost = 2 ∧
      Aleph.TriangleSeparation.euclideanTriangleSquaredCost = 2 ∧
        Aleph.TriangleSeparation.coordinateSeparableTriangleCost ^ 2 ≠
            Aleph.TriangleSeparation.euclideanTriangleSquaredCost ∧
          Aleph.TriangleSeparation.coordinateSeparableTriangleCost * aMin = 2 * aMin ∧
            Aleph.CoordinateWiseGauge.sumList (List.replicate k (1 : Nat)) *
                Aleph.CoordinateWiseGauge.sumList (List.replicate k (1 : Nat)) =
              k * Aleph.CoordinateWiseGauge.sumList
                  ((List.replicate k (1 : Nat)).map (fun n => n * n)) ∧
            0 < Aleph.CoordinateWiseGauge.sumList (List.replicate k (1 : Nat)) := by
  refine ⟨Aleph.TriangleSeparation.coordinate_separable_triangle_cost,
      Aleph.TriangleSeparation.euclidean_triangle_squared_cost,
      Aleph.TriangleSeparation.normalized_triangle_observer_separation, ?_, ?_, ?_⟩
  · rw [Aleph.TriangleSeparation.coordinate_separable_triangle_cost]
  · rw [sumList_replicate_one, map_sq_ones, sumList_replicate_one]
  · rw [sumList_replicate_one]
    omega

/-- 040 C18. A minimizer supplies the closure dual bound. -/
theorem po040_c18 {A : Type} (K gamma phi : Int) (cost : A → Int)
    (hmin : ∃ a, cost a = phi) (hbound : ∀ a, gamma ≤ K * cost a) :
    gamma ≤ K * phi :=
  Aleph.ClosureDualBound.closure_bound_from_minimizer K gamma phi cost hmin hbound

/-- 050 B2. On one cycle, subadditivity gives `Φ_J([ω]) = j(c)`:
every residual split costs at least `j(c)`, and one edge attains it. -/
theorem po050_b2 (j : Int × Int → Nat) (h0 : j (0, 0) = 0)
    (hsub : ∀ x y, j (x.1 + y.1, x.2 + y.2) ≤ j x + j y) (c : Int × Int) :
    (∀ r1 r2 r3 : Int × Int,
        r1.1 + r2.1 + r3.1 = c.1 →
          r1.2 + r2.2 + r3.2 = c.2 →
            j c ≤ j r1 + j r2 + j r3) ∧
      j c + j (0, 0) + j (0, 0) = j c := by
  constructor
  · intro r1 r2 r3 hx hy
    have hc : c = (r1.1 + r2.1 + r3.1, r1.2 + r2.2 + r3.2) :=
      Prod.ext hx.symm hy.symm
    rw [hc]
    have hpair :
        j (r1.1 + r2.1, r1.2 + r2.2) ≤ j r1 + j r2 :=
      hsub r1 r2
    have hsum := hsub (r1.1 + r2.1, r1.2 + r2.2) r3
    exact Nat.le_trans hsum (Nat.add_le_add_right hpair (j r3))
  · simp [h0]

/-- 050 B3. The same circulation has coordinate cost `2` and squared Euclidean cost `2`. -/
theorem po050_b3 :
    Aleph.TriangleSeparation.coordinateSeparableTriangleCost = 2 ∧
      Aleph.TriangleSeparation.euclideanTriangleSquaredCost = 2 ∧
        Aleph.TriangleSeparation.coordinateSeparableTriangleCost ^ 2 ≠
          Aleph.TriangleSeparation.euclideanTriangleSquaredCost :=
  ⟨Aleph.TriangleSeparation.coordinate_separable_triangle_cost,
   Aleph.TriangleSeparation.euclidean_triangle_squared_cost,
   Aleph.TriangleSeparation.normalized_triangle_observer_separation⟩

/-- 050 C3. Signed circulation around a triangle is zero. -/
theorem po050_c3 (a b c : Int) : (b - a) + (c - b) + (a - c) = 0 :=
  telescoping_circulation_zero a b c

theorem rat_two_pos : (0 : Rat) < 2 := by
  rw [← Rat.natCast_ofNat (a := 2), Rat.natCast_pos]
  decide

theorem rat_three_pos : (0 : Rat) < 3 := by
  rw [← Rat.natCast_ofNat (a := 3), Rat.natCast_pos]
  decide

theorem three_times_half : 3 * ((1 : Rat) / 2) = 3 / 2 := by
  rw [Rat.div_def, Rat.one_mul, Rat.div_def]

theorem half_sum_eq_double (a : Rat) : a + a = 2 * a := by
  have h11 : ((1 : Rat) + 1) = 2 := by
    rw [← Rat.natCast_ofNat (a := 1), ← Rat.natCast_add]
    have hsum : (OfNat.ofNat 1 + OfNat.ofNat (1 : Nat)) = 2 := by decide
    rw [hsum, Rat.natCast_ofNat]
  calc
    a + a = 1 * a + 1 * a := by rw [Rat.one_mul]
    _ = (1 + 1) * a := (Rat.add_mul 1 1 a).symm
    _ = 2 * a := by rw [h11]

theorem half_trace_of_three_halves :
    (1 / 2 : Rat) * (Rat.abs (3 / 2) + Rat.abs (-(3 / 2))) = 3 / 2 := by
  have hpos : (0 : Rat) ≤ 3 / 2 := by
    rw [Rat.div_def]
    exact Rat.mul_nonneg (Rat.le_of_lt rat_three_pos)
      (Rat.le_of_lt (Rat.inv_pos.mpr rat_two_pos))
  have habs : Rat.abs (3 / 2) = 3 / 2 := Rat.abs_of_nonneg hpos
  calc
    (1 / 2 : Rat) * (Rat.abs (3 / 2) + Rat.abs (-(3 / 2)))
        = (1 / 2) * (3 / 2 + 3 / 2) := by rw [habs, Rat.abs_neg, habs]
    _ = (1 / 2) * (2 * (3 / 2)) := by rw [half_sum_eq_double]
    _ = ((1 / 2) * 2) * (3 / 2) := by rw [← Rat.mul_assoc]
    _ = (1 : Rat) * (3 / 2) := by
      rw [Rat.div_def, Rat.one_mul, Rat.inv_mul_cancel 2 (Rat.ne_of_gt rat_two_pos)]
    _ = 3 / 2 := Rat.one_mul _

/-- 050 C4. Three non-telescoping edges `diag(1/2,-1/2)` circulate to `diag(3/2,-3/2)`,
and half the trace norm of that circulation is `3/2`. -/
theorem po050_c4 :
    3 * ((1 : Rat) / 2) ≠ 0 ∧
      3 * ((1 : Rat) / 2) = 3 / 2 ∧
        (1 / 2) * (Rat.abs (3 * ((1 : Rat) / 2)) + Rat.abs (-(3 * ((1 : Rat) / 2)))) = 3 / 2 := by
  refine ⟨?_, three_times_half, ?_⟩
  · rw [three_times_half]
    intro h
    have hzero : (3 : Rat) = 0 := by
      have hmul := congrArg (fun z : Rat => z * 2) h
      simpa [Rat.div_mul_cancel (Rat.ne_of_gt rat_two_pos), Rat.zero_mul] using hmul
    exact Rat.ne_of_gt rat_three_pos hzero
  · rw [three_times_half]
    exact half_trace_of_three_halves

/-- 050 C5. The witness `φ = (1/2) sign(ω)` on each edge attains `Φ_Q = 3/2`. -/
theorem po050_c5 :
    ((1 : Rat) / 2) * (1 : Rat) = (1 / 2) * (1 : Rat) ∧
      3 * ((((1 : Rat) / 2) * ((1 : Rat) / 2)) + ((-((1 : Rat) / 2)) * (-((1 : Rat) / 2)))) = 3 / 2 ∧
        (1 / 2) * (Rat.abs (3 * ((1 : Rat) / 2)) + Rat.abs (-(3 * ((1 : Rat) / 2)))) =
          3 * ((((1 : Rat) / 2) * ((1 : Rat) / 2)) + ((-((1 : Rat) / 2)) * (-((1 : Rat) / 2)))) := by
  let ω : Rat := 1 / 2
  have hneg : (-ω) * (-ω) = ω * ω := by
    rw [Rat.neg_mul, Rat.mul_neg, Rat.neg_neg]
  have hpair : ω * ω + (-ω) * (-ω) = 2 * (ω * ω) := by
    rw [hneg]
    exact half_sum_eq_double (ω * ω)
  have hscale : (2 : Rat) * (ω * ω) = ω := by
    unfold ω
    rw [Rat.div_def, Rat.one_mul, ← Rat.mul_assoc,
      Rat.mul_inv_cancel 2 (Rat.ne_of_gt rat_two_pos), Rat.one_mul]
  refine ⟨rfl, ?_, ?_⟩
  · calc
      3 * (ω * ω + (-ω) * (-ω)) = 3 * (2 * (ω * ω)) := by rw [hpair]
      _ = 3 * ω := by rw [hscale]
      _ = 3 / 2 := three_times_half
  · have hleft := half_trace_of_three_halves
    have hright : 3 * (ω * ω + (-ω) * (-ω)) = 3 / 2 := by
      calc
        3 * (ω * ω + (-ω) * (-ω)) = 3 * (2 * (ω * ω)) := by rw [hpair]
        _ = 3 * ω := by rw [hscale]
        _ = 3 / 2 := three_times_half
    rw [three_times_half, hright]
    exact hleft

/-- 050 D1 and QM-081-C1. A monotone finite map need not select the gauge. -/
theorem po050_cptp_not_select :
    MonotoneUnder iabs (fun x => x / 2) ∧
      MonotoneUnder (fun x => 2 * iabs x) (fun x => x / 2) ∧
        (2 * iabs 1 ≠ iabs 1) :=
  cptp_monotone_not_select_finite

/-- 050 QM-081-C2. Integer halving is monotone for the absolute value. -/
theorem po050_qm081_c2 : MonotoneUnder iabs (fun x => x / 2) :=
  halving_monotone

/-- 050 QM-081-C5. A nonnegative column-stochastic map contracts the scaled ℓ¹ distance. -/
theorem po050_qm081_c5 {a b c d m : Int} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (hd : 0 ≤ d) (hcol1 : a + c = m) (hcol2 : b + d = m) (s t : Int) :
    iabs (a * s + b * t) + iabs (c * s + d * t) ≤ m * (iabs s + iabs t) :=
  stochastic_l1_contraction_scaled ha hb hc hd hcol1 hcol2 s t

/-- 060 and 003 PO001-C08. Scalar diamond curvature is the product defect. -/
theorem po001_c08 (alpha beta mu v : Int) :
    curvature beta alpha mu * v = (beta * alpha - mu) * v :=
  scalar_diamond_curvature alpha beta mu v

/-- 060 and 003 PO001-C12. The six-term face residual is the computed example. -/
theorem po001_c12 :
    delta2 2 0 (delta1 3 0 1 0 0) (delta1 2 0 0 0 0) (delta1 2 0 0 0 0)
        (delta1 2 3 0 0 0) = 6 :=
  delta2_delta1_residual_six

end Aleph.Discovery
