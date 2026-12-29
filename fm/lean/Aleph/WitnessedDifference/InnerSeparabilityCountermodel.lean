import WitnessedDifference.UnitCalibration
import WitnessedDifference.TwoMoves
import Aleph.«1.2.0.0.13.ObservationIdentity»

/-!
# InnerSeparabilityCountermodel: Coupled positive-definite mixing readout and pairwise L1 TwoMoves countermodel (DER-14600)

Layer: formal distinction and algebraic countermodel on integer pairs. Nothing here is an
operational measurement claim or a statement about physical probability.

Context (Rung 4, Stage 6 Problem 1, retiring `OWE-10304`, `OWE-15`, and `OWE-14` as
`NEEDED DER-14600`):
1. **Part A (`OWE-10304`, `inner_separability_terms`):**
   - `qCoupled (m, n) = m^2 - m n + 2 n^2` and `rCoupled (a, b) = qCoupled a + qCoupled b`
     satisfy zero normalization, strict positive definiteness (`qCoupled z = 0 ↔ z = (0, 0)`),
     inner scale-2 mixing (`MixLaw qCoupled 2 1`), outer slot-disjoint additivity, outer sector
     swap, outer scale-2 mixing (`Keeps qCoupled qCoupled 2 1`), unit-atom normalization
     (`qCoupled (1, 0) = 1`), and `CoprimeCount qCoupled`, while refuting `Split qCoupled`
     (`qCoupled (1, 1) = 2 ≠ 3`) and differing from every scalar multiple `w * E`.
   - Bridge to `DER-13001` (`OmegaCodex.Reasoning.ObservationIdentity.witnessCount`):
     `witnessCount` is duplicate-idempotent (`witnessCount s p (r :: r :: rs) = witnessCount s p (r :: rs)`
     and `witnessCount s p (rs ++ rs) = witnessCount s p rs`), whereas `MixLaw q 2 1` forces
     `q (padd z z) = 4 * q z`, making count-once doubling `q (padd z z) = q z` incompatible with
     `MixLaw q 2 1` on any nonzero readout. By contrast, inner slot-disjoint additivity
     `SlotDisjointAdd q` is equivalent to `q (0, 0) = 0 ∧ Split q`.
2. **Part B (`OWE-15`, `capacity_conservation_terms`, and `OWE-14`, `reciprocity_terms`):**
   - `l1PairComparison : TwoMoves.Comparison` on `Int × Int` with `cost (a, b) = |a| + |b|`
     satisfies all 18 `TwoMoves.Comparison` structure fields, while refuting both
     `CapacityConservation` (at `(1, 0)` and `(0, 1)`, `8 ≠ 4`) and `Reciprocity`
     (`u = (1, 0)` is probe-independent of `v = (1, -1)` for all `p, q` with `0 < q`, whereas at
     `p = -1, q = 1`, `N(v - u) = 1 < 4 = N(v)`).

Terms used: `S0_lean_core_host`.
-/

set_option autoImplicit false

namespace WitnessedDifference.InnerSeparabilityCountermodel

open WitnessedDifference.MixingClassification
open WitnessedDifference.InnerSeparability
open WitnessedDifference.UnitCalibration
open WitnessedDifference.TwoMoves
open OmegaCodex.Reasoning.ObservationIdentity

/-! ## Part A: `qCoupled` and `rCoupled` (`OWE-10304`) plus `DER-13001` bridge -/

/-- Coupled binary quadratic form `m^2 - m n + 2 n^2` on `P = Int × Int`. -/
def qCoupled (z : P) : Int :=
  z.1 * z.1 - z.1 * z.2 + 2 * z.2 * z.2

/-- Two-sector additive readout built from `qCoupled`. -/
def rCoupled (s : P × P) : Int :=
  qCoupled s.1 + qCoupled s.2

theorem qCoupled_zero : qCoupled (0, 0) = 0 := rfl

theorem rCoupled_zero : rCoupled ((0, 0), (0, 0)) = 0 := rfl

/-- Square completion `4 * qCoupled (m, n) = (2 m - n)^2 + 7 n^2`. -/
theorem four_mul_qCoupled_sq_sum (m n : Int) :
    4 * qCoupled (m, n) = (2 * m - n) * (2 * m - n) + 7 * (n * n) := by
  unfold qCoupled
  have h7 : (7 : Int) = 4 + 2 + 1 := rfl
  rw [h7]
  int_ring

private theorem sq_nonneg_local (x : Int) : 0 ≤ x * x := by
  by_cases hx : 0 ≤ x
  · exact Int.mul_nonneg hx hx
  · have hnx : 0 ≤ -x := by omega
    have heq : x * x = (-x) * (-x) := by int_ring
    rw [heq]
    exact Int.mul_nonneg hnx hnx

theorem qCoupled_nonneg (z : P) : 0 ≤ qCoupled z := by
  rcases z with ⟨m, n⟩
  have h4 := four_mul_qCoupled_sq_sum m n
  have hs1 := sq_nonneg_local (2 * m - n)
  have hs2 := sq_nonneg_local n
  omega

/-- Strict positive definiteness of `qCoupled`: `qCoupled z = 0` iff `z = (0, 0)`. -/
theorem qCoupled_eq_zero_iff (z : P) : qCoupled z = 0 ↔ z = (0, 0) := by
  rcases z with ⟨m, n⟩
  constructor
  · intro hz
    have h4 := four_mul_qCoupled_sq_sum m n
    rw [hz] at h4
    have hs1 := sq_nonneg_local (2 * m - n)
    have hs2 := sq_nonneg_local n
    have hn2 : n * n = 0 := by omega
    have hn : n = 0 := by
      rcases Int.mul_eq_zero.mp hn2 with h0 | h0 <;> exact h0
    subst hn
    have hm2 : (2 * m - 0) * (2 * m - 0) = 0 := by omega
    have hm0 : 2 * m - 0 = 0 := by
      rcases Int.mul_eq_zero.mp hm2 with h0 | h0 <;> exact h0
    have hm : m = 0 := by omega
    subst hm
    rfl
  · intro hz
    cases hz
    rfl

/-- `qCoupled` keeps inner mixing `M(m, n) = (m + n, m - n)` at scale `2`. -/
theorem qCoupled_inner_mix : MixLaw qCoupled 2 1 := by
  intro m n
  unfold qCoupled
  int_ring

/-- Outer slot-disjoint additivity of `rCoupled`. -/
theorem rCoupled_outer_disjoint_add (a b : P) :
    rCoupled (a, b) = rCoupled (a, (0, 0)) + rCoupled ((0, 0), b) := by
  unfold rCoupled
  dsimp only
  rw [qCoupled_zero]
  omega

/-- Outer sector-swap symmetry of `rCoupled`. -/
theorem rCoupled_outer_swap (a b : P) :
    rCoupled (b, a) = rCoupled (a, b) := by
  unfold rCoupled
  dsimp only
  omega

/-- Outer two-sector mixing weight keeping `Keeps qCoupled qCoupled 2 1`. -/
theorem qCoupled_outer_keeps : Keeps qCoupled qCoupled 2 1 := by
  intro a b
  unfold KeepsAt qCoupled padd psub
  dsimp only
  int_ring

/-- `rCoupled` scales by `2` under outer two-sector mixing `(a, b) ↦ (a + b, a - b)`. -/
theorem rCoupled_outer_mix (a b : P) :
    rCoupled (padd a b, psub a b) = 2 * rCoupled (a, b) := by
  have hk := qCoupled_outer_keeps a b
  unfold KeepsAt at hk
  unfold rCoupled
  dsimp only
  omega

theorem qCoupled_unit_atom : qCoupled (1, 0) = 1 := rfl

theorem qCoupled_coprimeCount : CoprimeCount qCoupled := by
  refine ⟨qCoupled_nonneg, fun d hd => ?_⟩
  have h10 := hd (1, 0)
  rw [qCoupled_unit_atom] at h10
  exact h10

/-- `qCoupled` fails inner separability (`Split`): `qCoupled (1, 1) = 2 ≠ 3 = 1 + 2`. -/
theorem not_split_qCoupled : ¬ Split qCoupled := by
  intro hs
  have h11 := hs 1 1
  have v11 : qCoupled (1, 1) = 2 := rfl
  have v10 : qCoupled (1, 0) = 1 := rfl
  have v01 : qCoupled (0, 1) = 2 := rfl
  rw [v11, v10, v01] at h11
  omega

/-- `qCoupled` is no scalar multiple of the isotropic square `E(m, n) = m^2 + n^2`. -/
theorem qCoupled_not_isotropic_square :
    ¬ ∃ w : Int, ∀ z : P, qCoupled z = w * E z := by
  rintro ⟨w, hw⟩
  have h10 := hw (1, 0)
  have h01 := hw (0, 1)
  have e10 : E (1, 0) = 1 := rfl
  have e01 : E (0, 1) = 1 := rfl
  have c10 : qCoupled (1, 0) = 1 := rfl
  have c01 : qCoupled (0, 1) = 2 := rfl
  rw [e10, c10] at h10
  rw [e01, c01] at h01
  omega

/-- Combined `OWE-10304` countermodel summary for `qCoupled` and `rCoupled`. -/
theorem owe10304_coupled_countermodel :
    qCoupled (0, 0) = 0 ∧
    (∀ z : P, 0 ≤ qCoupled z) ∧
    (∀ z : P, qCoupled z = 0 ↔ z = (0, 0)) ∧
    MixLaw qCoupled 2 1 ∧
    Keeps qCoupled qCoupled 2 1 ∧
    CoprimeCount qCoupled ∧
    ¬ Split qCoupled ∧
    ¬ (∃ w : Int, ∀ z : P, qCoupled z = w * E z) :=
  ⟨qCoupled_zero, qCoupled_nonneg, qCoupled_eq_zero_iff, qCoupled_inner_mix,
   qCoupled_outer_keeps, qCoupled_coprimeCount, not_split_qCoupled, qCoupled_not_isotropic_square⟩

/-- `DER-13001` count-once duplicate idempotence on head repetition `r :: r :: rs`. -/
theorem witnessCount_dup_idem (s p : Nat) (r : Report) (rs : List Report) :
    witnessCount s p (r :: r :: rs) = witnessCount s p (r :: rs) :=
  duplicate_invariant s p r (r :: rs) List.mem_cons_self

private theorem dd_append_superset :
    ∀ (xs ys : List Nat), (∀ x, x ∈ xs → x ∈ ys) → dd (xs ++ ys) = dd ys
  | [], _, _ => rfl
  | x :: xs, ys, hsub => by
      have hx : x ∈ xs ++ ys :=
        List.mem_append.mpr (Or.inr (hsub x List.mem_cons_self))
      show dd (x :: (xs ++ ys)) = dd ys
      rw [dd_cons_mem x (xs ++ ys) hx]
      exact dd_append_superset xs ys (fun y hy => hsub y (List.mem_cons_of_mem x hy))

/-- `DER-13001` count-once self-concatenation idempotence `rs ++ rs`. -/
theorem witnessCount_append_self (s p : Nat) (rs : List Report) :
    witnessCount s p (rs ++ rs) = witnessCount s p rs := by
  unfold witnessCount origins
  rw [List.filterMap_append, dd_append_superset _ _ (fun _ h => h)]

/-- Iterating `MixLaw q 2 1` twice shows `q (padd z z) = 4 * q z` on every pair `z : P`. -/
theorem mixLaw_double_eq_four (q : P → Int) (hm : MixLaw q 2 1) (z : P) :
    q (padd z z) = 4 * q z := by
  rcases z with ⟨m, n⟩
  have h1 := hm m n
  have h2 := hm (m + n) (m - n)
  have hpair : ((m + n) + (m - n), (m + n) - (m - n)) = padd (m, n) (m, n) := by
    unfold padd
    dsimp only
    ext <;> omega
  rw [hpair] at h2
  omega

/-- Count-once doubling idempotence `q (padd z z) = q z` is incompatible with `MixLaw q 2 1`
on any nonzero readout (`DER-13001` cannot supply `OWE-10304` on mixing readouts). -/
theorem countOnce_incompatible_with_mixLaw (q : P → Int)
    (hidem : ∀ z : P, q (padd z z) = q z) (hm : MixLaw q 2 1) :
    ∀ z : P, q z = 0 := by
  intro z
  have h4 := mixLaw_double_eq_four q hm z
  have h1 := hidem z
  omega

/-- Guard B (local two-step form): under carrier-doubling invariance `q (padd z z) = q z` at a
single nonzero point `z = (m, n)`, the first mixing step `(m, n) ↦ (m + n, m - n)` and second
mixing step `(m + n, m - n) ↦ padd (m, n) (m, n)` cannot both double `q`. -/
theorem carrier_doubling_two_step_obstruction (q : P → Int) (m n : Int)
    (hdbl : q (padd (m, n) (m, n)) = q (m, n)) (hne : q (m, n) ≠ 0) :
    ¬ (q (m + n, m - n) = 2 * q (m, n) ∧
        q ((m + n) + (m - n), (m + n) - (m - n)) = 2 * q (m + n, m - n)) := by
  rintro ⟨hs1, hs2⟩
  have hpair : ((m + n) + (m - n), (m + n) - (m - n)) = padd (m, n) (m, n) := by
    unfold padd
    dsimp only
    ext <;> omega
  rw [hpair, hdbl] at hs2
  omega

/-- Guard A witness: list of `k` bound reports with pairwise distinct origins `0 .. k - 1`. -/
def distinctOriginList : Nat → List Report
  | 0 => []
  | k + 1 => fromOrigin 0 k :: distinctOriginList k

private theorem mem_filterMap_distinctOriginList :
    ∀ {k o : Nat}, o ∈ (distinctOriginList k).filterMap (contributes 1 2) → o < k
  | 0, _, h => by cases h
  | k + 1, o, h => by
      simp only [distinctOriginList, List.filterMap_cons] at h
      have hc : contributes 1 2 (fromOrigin 0 k) = some k := rfl
      rw [hc] at h
      rcases List.mem_cons.mp h with rfl | htail
      · omega
      · have hlt := mem_filterMap_distinctOriginList htail
        omega

theorem witnessCount_distinctOriginList :
    ∀ k : Nat, witnessCount 1 2 (distinctOriginList k) = k
  | 0 => rfl
  | k + 1 => by
      have ih := witnessCount_distinctOriginList k
      unfold witnessCount origins at ih ⊢
      simp only [distinctOriginList, List.filterMap_cons]
      have hc : contributes 1 2 (fromOrigin 0 k) = some k := rfl
      rw [hc]
      have hnot : ((distinctOriginList k).filterMap (contributes 1 2)).contains k = false := by
        cases hb : ((distinctOriginList k).filterMap (contributes 1 2)).contains k with
        | false => rfl
        | true =>
            have hm := List.contains_iff_mem.mp hb
            have hlt := mem_filterMap_distinctOriginList hm
            omega
      unfold dd
      rw [if_neg (fun ht => Bool.noConfusion (hnot.symm.trans ht))]
      simp only [List.length_cons, ih]

/-- Guard A (`swarm3` scope separation): without a carrier-doubling law `q (padd z z) = q z`, an
unconstrained state-to-report encoding emitting `(qCoupled z).toNat` distinct origins obeys
list-level `witnessCount_dup_idem` while realizing `qCoupled` (`MixLaw _ 2 1` and `¬ Split`). -/
def unconstrainedCountCoupled (z : P) : Int :=
  (witnessCount 1 2 (distinctOriginList (qCoupled z).toNat) : Int)

theorem unconstrainedCountCoupled_eq_qCoupled (z : P) :
    unconstrainedCountCoupled z = qCoupled z := by
  unfold unconstrainedCountCoupled
  rw [witnessCount_distinctOriginList]
  exact Int.toNat_of_nonneg (qCoupled_nonneg z)

theorem unconstrainedCountCoupled_keeps_mixLaw_not_split :
    MixLaw unconstrainedCountCoupled 2 1 ∧ ¬ Split unconstrainedCountCoupled := by
  have heq : unconstrainedCountCoupled = qCoupled := funext unconstrainedCountCoupled_eq_qCoupled
  rw [heq]
  exact ⟨qCoupled_inner_mix, not_split_qCoupled⟩

/-- Concrete non-mixing witness from `DER-13001`: embedding `(m, n)` via `m.natAbs` copies of
`fromOrigin 0 7` and `n.natAbs` copies of `fromOrigin 1 8` gives a count-once readout that passes
one mixing step `(1, 0) ↦ (1, 1)` (`1 ↦ 2`) yet fails at the second step `(1, 1) ↦ (2, 0)` (`1 ≠ 4`). -/
def originPairCount (z : P) : Int :=
  (witnessCount 1 2
    (List.replicate z.1.natAbs (fromOrigin 0 7) ++
     List.replicate z.2.natAbs (fromOrigin 1 8)) : Int)

theorem originPairCount_one_step_vs_two_step :
    originPairCount (padd (1, 0) (1, 0)) = originPairCount (1, 0) ∧
    originPairCount (1, 0) = 1 ∧
    originPairCount (1 + 0, 1 - 0) = 2 * originPairCount (1, 0) ∧
    originPairCount (1 + 1, 1 - 1) ≠ 2 * originPairCount (1, 1) := by
  decide

theorem originPairCount_not_mixLaw : ¬ MixLaw originPairCount 2 1 := by
  intro hm
  have h11 := hm 1 1
  have v20 : originPairCount (1 + 1, 1 - 1) = 1 := by decide
  have v11 : originPairCount (1, 1) = 2 := by decide
  rw [v20, v11] at h11
  omega

/-- Inner slot-disjoint predicate on `P = Int × Int`. -/
def SlotDisjoint (x y : P) : Prop :=
  (x.1 = 0 ∨ y.1 = 0) ∧ (x.2 = 0 ∨ y.2 = 0)

/-- Inner slot-disjoint additivity on `P = Int × Int`. -/
def SlotDisjointAdd (q : P → Int) : Prop :=
  ∀ x y : P, SlotDisjoint x y → q (padd x y) = q x + q y

/-- Inner slot-disjoint additivity holds iff `q (0, 0) = 0 ∧ Split q`. -/
theorem slotDisjointAdd_iff_zero_and_split (q : P → Int) :
    SlotDisjointAdd q ↔ (q (0, 0) = 0 ∧ Split q) := by
  constructor
  · intro hd
    have h0 : q (0, 0) = 0 := by
      have h := hd (0, 0) (0, 0) ⟨Or.inl rfl, Or.inl rfl⟩
      have hp : padd (0, 0) (0, 0) = (0, 0) := rfl
      rw [hp] at h
      omega
    refine ⟨h0, fun m n => ?_⟩
    have hmn := hd (m, 0) (0, n) ⟨Or.inr rfl, Or.inl rfl⟩
    have hp : padd (m, 0) (0, n) = (m, n) := by
      unfold padd
      dsimp only
      ext <;> omega
    rw [hp] at hmn
    exact hmn
  · rintro ⟨h0, hs⟩ ⟨x1, x2⟩ ⟨y1, y2⟩ ⟨hd1, hd2⟩
    unfold padd
    dsimp only
    rw [hs (x1 + y1) (x2 + y2), hs x1 x2, hs y1 y2]
    have h1 : q (x1 + y1, 0) = q (x1, 0) + q (y1, 0) := by
      rcases hd1 with rfl | rfl
      · rw [Int.zero_add, h0, Int.zero_add]
      · rw [Int.add_zero, h0, Int.add_zero]
    have h2 : q (0, x2 + y2) = q (0, x2) + q (0, y2) := by
      rcases hd2 with rfl | rfl
      · rw [Int.zero_add, h0, Int.zero_add]
      · rw [Int.add_zero, h0, Int.add_zero]
    omega

/-! ## Part B: Pairwise L1 `TwoMoves.Comparison` countermodel (`OWE-15` and `OWE-14`) -/

private theorem natAbs_double_int (x : Int) :
    ((x + x).natAbs : Int) = 2 * (x.natAbs : Int) := by
  rcases Int.eq_nat_or_neg x with ⟨k, rfl | rfl⟩
  · have h : ((k : Int) + (k : Int)).natAbs = k + k := by omega
    rw [h]
    omega
  · have h1 : (-(k : Int) + -(k : Int)) = -((k + k : Nat) : Int) := by omega
    rw [h1, Int.natAbs_neg, Int.natAbs_natCast, Int.natAbs_neg, Int.natAbs_natCast]
    omega

private theorem le_natAbs_int (x : Int) : x ≤ (x.natAbs : Int) := by
  rcases Int.eq_nat_or_neg x with ⟨k, rfl | rfl⟩ <;> omega

/-- Pairwise L1 `TwoMoves.Comparison` structure on `Int × Int` with `cost (a, b) = |a| + |b|`. -/
def l1PairComparison : Comparison where
  Carrier := Int × Int
  zero := (0, 0)
  add := fun u v => (u.1 + v.1, u.2 + v.2)
  neg := fun u => (-u.1, -u.2)
  smul := fun a u => (a * u.1, a * u.2)
  cost := fun u => (u.1.natAbs : Int) + (u.2.natAbs : Int)
  add_assoc := fun _ _ _ => by ext <;> (dsimp only; omega)
  add_comm := fun _ _ => by ext <;> (dsimp only; omega)
  zero_add := fun _ => by ext <;> (dsimp only; omega)
  add_zero := fun _ => by ext <;> (dsimp only; omega)
  add_neg := fun _ => by ext <;> (dsimp only; omega)
  neg_add := fun _ => by ext <;> (dsimp only; omega)
  neg_neg := fun _ => by ext <;> (dsimp only; omega)
  neg_add_distr := fun _ _ => by ext <;> (dsimp only; omega)
  smul_zero := fun _ => by ext <;> simp
  smul_one := fun _ => by ext <;> simp
  smul_add := fun a b u => by ext <;> (dsimp only; int_ring)
  smul_neg_one := fun u => by ext <;> (dsimp only; int_ring)
  cost_zero := rfl
  nonneg := fun u => by
    show 0 ≤ (u.1.natAbs : Int) + (u.2.natAbs : Int)
    omega
  cost_neg := fun u => by
    show ((-u.1).natAbs : Int) + ((-u.2).natAbs : Int) = (u.1.natAbs : Int) + (u.2.natAbs : Int)
    rw [Int.natAbs_neg, Int.natAbs_neg]
  double := fun u => by
    show ((u.1 + u.1).natAbs : Int) + ((u.2 + u.2).natAbs : Int) =
      2 * ((u.1.natAbs : Int) + (u.2.natAbs : Int))
    rw [natAbs_double_int u.1, natAbs_double_int u.2]
    omega

/-- `l1PairComparison` refutes `CapacityConservation` (`OWE-15`):
at `u = (1, 0)` and `v = (0, 1)`, `N(u + v) + N(u - v) = 4 + 4 = 8 ≠ 4 = 2 * (1 + 1)`. -/
theorem not_l1Pair_capacityConservation : ¬ l1PairComparison.CapacityConservation := by
  intro hcap
  have h := hcap (1, 0) (0, 1)
  have hl : l1PairComparison.N (l1PairComparison.add (1, 0) (0, 1)) +
      l1PairComparison.N (l1PairComparison.sub (1, 0) (0, 1)) = 8 := by decide
  have hr : 2 * (l1PairComparison.N (1, 0) + l1PairComparison.N (0, 1)) = 4 := by decide
  omega

/-- Forward probe independence on `l1PairComparison`: `u = (1, 0)` is probe-independent of
`v = (1, -1)` across all integers `p, q` with `0 < q`. -/
theorem l1Pair_probeIndep_forward (p q : Int) (hq : 0 < q) :
    q * q * l1PairComparison.N (1, 0) ≤
      l1PairComparison.N
        (l1PairComparison.add (l1PairComparison.smul q (1, 0)) (l1PairComparison.smul p (1, -1))) := by
  have hNu : l1PairComparison.N (1, 0) = 1 := rfl
  rw [hNu, Int.mul_one]
  unfold Comparison.N
  dsimp only [l1PairComparison]
  have h1 : q * 1 + p * 1 = q + p := by omega
  have h2 : q * 0 + p * -1 = -p := by omega
  rw [h1, h2]
  let c : Int := ((q + p).natAbs : Int) + ((-p).natAbs : Int)
  change q * q ≤ c * c
  have hl1 := le_natAbs_int (q + p)
  have hl2 := le_natAbs_int (-p)
  have hq_le_c : q ≤ c := by dsimp [c]; omega
  have hdiff_nonneg : 0 ≤ c - q := by omega
  have hq_nonneg : 0 ≤ q := by omega
  have hmul1 : 0 ≤ q * (c - q) := Int.mul_nonneg hq_nonneg hdiff_nonneg
  have hmul2 : 0 ≤ (c - q) * (c - q) := Int.mul_nonneg hdiff_nonneg hdiff_nonneg
  have hid : c * c - q * q = 2 * (q * (c - q)) + (c - q) * (c - q) := by int_ring
  omega

/-- Reverse probe independence fails on `l1PairComparison` at `p = -1, q = 1`:
`N(1 * (1, -1) + (-1) * (1, 0)) = N(0, -1) = 1 < 4 = 1^2 * N(1, -1)`. -/
theorem not_l1Pair_probeIndep_reverse :
    ¬ (∀ p q : Int, 0 < q →
        q * q * l1PairComparison.N (1, -1) ≤
          l1PairComparison.N
            (l1PairComparison.add (l1PairComparison.smul q (1, -1)) (l1PairComparison.smul p (1, 0)))) := by
  intro hrev
  have h := hrev (-1) 1 (by decide)
  have hl : (1 : Int) * 1 * l1PairComparison.N (1, -1) = 4 := by decide
  have hr : l1PairComparison.N
      (l1PairComparison.add (l1PairComparison.smul 1 (1, -1)) (l1PairComparison.smul (-1) (1, 0))) = 1 := by
    decide
  omega

/-- `l1PairComparison` refutes `Reciprocity` (`OWE-14`). -/
theorem not_l1Pair_reciprocity : ¬ l1PairComparison.Reciprocity := by
  intro hrec
  exact not_l1Pair_probeIndep_reverse (hrec (1, 0) (1, -1) l1Pair_probeIndep_forward)

end WitnessedDifference.InnerSeparabilityCountermodel
