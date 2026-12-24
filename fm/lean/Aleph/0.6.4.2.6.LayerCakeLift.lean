import Aleph.«0.4.1.12.2.CycleQuotient»

/-!
# LayerCakeLift: exact discrete layer-cake lift and the ordinary-L1 obstruction

Consolidation pass for `atlas/papers/006_quantum_mechanics_and_gravity/000_general_relativity/docs/two_ships` (Two Ships), paper
Section IV.4, claims `T-Q-03` / `T-Q-04` (and the `L1 Hilbert isometry` row of the
Part V obstruction table). Survey classification: **NEW** — no Aleph module owned
the layer-cake map, its exact isometry, or the four-point parallelogram countermodel
(nearest prior art: `WitnessedDifference.HilbertLiftCompletion` for l2 padding and
`OmegaCodex.Cosmos.SquareGramRepair` for Gram repair, neither of which states these).

The paper's continuum statement `Phi(p)(omega,t) = 1{0<t<p(omega)}` with
`|Phi p - Phi q|_2^2 = |p - q|_1` and `inner (Phi p) (Phi q) = integral min(p,q)
= 1 - TV(p,q)` is consolidated here in exact integer units: tables
`p : Fin n -> Nat` with values bounded by the layer count `N`, lifted space
`Fin n -> Fin N -> Nat` with `layerLift p i k = 1` iff `k.val < p i`, and:

1. `lift_norm_sq`: `|Phi p|_2^2 = |p|_1`;
2. `lift_isometry` / `lift_isometry_nat`: `|Phi p - Phi q|_2^2 = |p - q|_1`;
3. `lift_inner_eq_min`: `inner (Phi p) (Phi q) = sum_i min(p i, q i)`;
4. `lift_inner_eq_mass_minus_tv`: `2*inner + |p-q|_1 = 2M` for normalized tables
   (`|p|_1 = |q|_1 = M`), the scaled form of `inner = M*(1 - TV(p,q))` with
   `TV = |p-q|_1/(2M)`;
5. `l1_parallelogram_fails`: the ordinary `l1` norm on the two-point carrier with
   disjoint unit tables `f = (1,0)`, `g = (0,1)` violates the parallelogram identity
   (`|f+g|_1^2 + |f-g|_1^2 = 8` while `2|f|_1^2 + 2|g|_1^2 = 4`), so no Hilbert
   isometry exists for ordinary `L1`. This is the paper's four-point rectangle
   obstruction (`0, f, g, f+g`: edge distances `1`, diagonal distances `2`).

Correspondence classification (consolidation crosswalk): `T-Q-04` becomes CANONICAL
(integer-layer form); the continuum form remains a CONDITIONAL finite-to-continuum
transition exactly as the paper records it.

AuthorityEffect: None.

Terms: tables are `Fin n -> Nat` bounded by layer count `N`; sums are the house
finite sums `Aleph.CycleQuotient.finSum` (Int) and `Aleph.CycleQuotient.finSumNat` (Nat).
-/
set_option autoImplicit false

namespace Aleph.LayerCakeLift

open Aleph.CycleQuotient

/-! ## 1. Finite-sum plumbing -/

theorem finSumNat_add {n : Nat} (f g : Fin n → Nat) :
    finSumNat (fun i => f i + g i) = finSumNat f + finSumNat g := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [finSumNat]
    rw [ih]
    omega

theorem finSumNat_congr {n : Nat} {f g : Fin n → Nat} (h : ∀ i, f i = g i) :
    finSumNat f = finSumNat g := by
  induction n with
  | zero => rfl
  | succ n _ => simp only [finSumNat, h]

theorem finSum_add {n : Nat} (f g : Fin n → Int) :
    finSum (fun i => f i + g i) = finSum f + finSum g := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [finSum]
    rw [ih]
    omega

theorem finSum_congr {n : Nat} {f g : Fin n → Int} (h : ∀ i, f i = g i) :
    finSum f = finSum g := by
  induction n with
  | zero => rfl
  | succ n _ => simp only [finSum, h]

theorem finSum_mul_const {n : Nat} (c : Int) (f : Fin n → Int) :
    finSum (fun i => c * f i) = c * finSum f := by
  induction n with
  | zero => simp [finSum]
  | succ n ih =>
    simp only [finSum]
    rw [ih, Int.mul_add]

theorem finSum_natCast {n : Nat} (f : Fin n → Nat) :
    finSum (fun i => (f i : Int)) = (finSumNat f : Int) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [finSum, finSumNat]
    rw [ih]
    omega

/-- Splitting lemma for the outer sum at a concrete successor length. -/
theorem finSum_succ {n : Nat} (g : Fin (n + 1) → Int) :
    finSum g = g 0 + finSum (fun i => g i.succ) := rfl

/-- Double finite sum commutes. -/
theorem finSum_finSum_comm {m n : Nat} (f : Fin m → Fin n → Int) :
    finSum (fun a => finSum (fun b => f a b))
      = finSum (fun b => finSum (fun a => f a b)) := by
  induction m with
  | zero =>
    simp only [finSum]
    rw [finSum_zero]
  | succ m ih =>
    rw [finSum_succ]
    have hrhs : (fun b : Fin n => finSum (fun a : Fin (m + 1) => f a b))
        = (fun b : Fin n => f 0 b + finSum (fun a : Fin m => f a.succ b)) := by
      funext b
      rw [finSum_succ]
    rw [hrhs, finSum_add]
    rw [ih]

/-! ## 2. Layer counting (paper IV.4 layer-cake, integer units) -/

/-- Layer indicator: `1` exactly on the integer layers strictly below `m`. -/
def layered (m : Nat) {N : Nat} (k : Fin N) : Nat :=
  if k.val < m then 1 else 0

/-- Counting lemma: the number of layers below `m` inside `Fin N` is `min m N`. -/
theorem finSumNat_layered {N : Nat} (m : Nat) :
    finSumNat (fun k : Fin N => layered m k) = min m N := by
  induction N generalizing m with
  | zero => simp only [finSumNat]; omega
  | succ N ih =>
    simp only [finSumNat]
    have htail : (fun i : Fin N => layered m i.succ)
        = (fun i : Fin N => layered (m - 1) i) := by
      funext i
      cases m with
      | zero => simp [layered]
      | succ m' => simp [layered]
    rw [htail, ih (m - 1)]
    cases m with
    | zero => simp [layered]
    | succ m' => simp [layered]; omega

/-- The layer count of a bounded value is the value itself (Nat form). -/
theorem finSumNat_layered_of_le {N : Nat} {m : Nat} (hm : m ≤ N) :
    finSumNat (fun k : Fin N => layered m k) = m := by
  rw [finSumNat_layered]
  omega

/-- The layer count of a bounded value is the value itself (Int form). -/
theorem finSum_layered_of_le {N : Nat} {m : Nat} (hm : m ≤ N) :
    finSum (fun k : Fin N => ((layered m k : Nat) : Int)) = (m : Int) := by
  rw [finSum_natCast (fun k : Fin N => layered m k), finSumNat_layered_of_le hm]

/-- Pointwise square of the layer difference equals the difference of layer counts
    at `max` and `min` (values are `0/1` indicators). -/
theorem layered_sq_diff_pointwise {N : Nat} (a b : Nat) (k : Fin N) :
    (((layered a k : Nat) : Int) - ((layered b k : Nat) : Int)) ^ 2
      = ((layered (max a b) k : Nat) : Int) - ((layered (min a b) k : Nat) : Int) := by
  rcases Nat.le_total a b with hab | hab
  · rw [Nat.max_eq_right hab, Nat.min_eq_left hab]
    unfold layered
    split <;> split <;> omega
  · rw [Nat.max_eq_left hab, Nat.min_eq_right hab]
    unfold layered
    split <;> split <;> omega

/-- Pointwise product of layer indicators is the layer indicator of the minimum. -/
theorem layered_mul_pointwise {N : Nat} (a b : Nat) (k : Fin N) :
    ((layered a k : Nat) : Int) * ((layered b k : Nat) : Int)
      = ((layered (min a b) k : Nat) : Int) := by
  rcases Nat.le_total a b with hab | hab
  · rw [Nat.min_eq_left hab]
    unfold layered
    split <;> split <;> omega
  · rw [Nat.min_eq_right hab]
    unfold layered
    split <;> split <;> omega

/-- Pointwise indicator square is the indicator itself. -/
theorem layered_sq_pointwise {N : Nat} (a : Nat) (k : Fin N) :
    ((layered a k : Nat) : Int) * ((layered a k : Nat) : Int)
      = ((layered a k : Nat) : Int) := by
  unfold layered
  split <;> simp

/-- Per-row exact `L2` distance of layer indicators equals the `L1` distance
    (both values bounded by the layer count `N`). -/
theorem layered_sq_dist_row {N : Nat} (a b : Nat) (ha : a ≤ N) (hb : b ≤ N) :
    finSum (fun k : Fin N =>
      (((layered a k : Nat) : Int) - ((layered b k : Nat) : Int)) ^ 2)
      = (((max a b - min a b : Nat) : Int)) := by
  rw [finSum_congr (fun k => layered_sq_diff_pointwise a b k)]
  have h1 : finSum (fun k : Fin N => ((layered (max a b) k : Nat) : Int))
      = ((max a b : Nat) : Int) := finSum_layered_of_le (N := N) (m := max a b) (by omega)
  have h2 : finSum (fun k : Fin N => ((layered (min a b) k : Nat) : Int))
      = ((min a b : Nat) : Int) := finSum_layered_of_le (N := N) (m := min a b) (by omega)
  rw [finSum_sub, h1, h2, Int.ofNat_sub (by omega)]

/-! ## 3. The layer-cake lift and its exact identities (paper IV.4, T-Q-04) -/

/-- Discrete layer-cake lift: `Phi(p)(i, k) = 1{k < p i}`. -/
def layerLift {n N : Nat} (p : Fin n → Nat) (i : Fin n) (k : Fin N) : Nat :=
  layered (p i) k

/-- Squared `L2` norm of the lift equals the `L1` norm of the table:
    `|Phi p|_2^2 = |p|_1`. -/
theorem lift_norm_sq {n N : Nat} (p : Fin n → Nat) (hp : ∀ i, p i ≤ N) :
    finSum (fun i : Fin n => finSum (fun k : Fin N =>
        ((layerLift p i k : Nat) : Int) * ((layerLift p i k : Nat) : Int)))
      = (finSumNat p : Int) := by
  simp only [layerLift]
  have hrow : ∀ i : Fin n,
      finSum (fun k : Fin N =>
          (((layered (p i) k : Nat) : Int) * ((layered (p i) k : Nat) : Int)))
        = finSum (fun k : Fin N => ((layered (p i) k : Nat) : Int)) :=
    fun i => finSum_congr (fun k => layered_sq_pointwise (p i) k)
  rw [finSum_congr hrow]
  have h : (fun i : Fin n => finSum (fun k : Fin N => ((layered (p i) k : Nat) : Int)))
      = (fun i : Fin n => ((p i : Nat) : Int)) := by
    funext i
    exact finSum_layered_of_le (N := N) (m := p i) (hp i)
  rw [h, finSum_natCast]

/-- **Exact isometry (T-Q-04):** `|Phi p - Phi q|_2^2 = |p - q|_1`. -/
theorem lift_isometry {n N : Nat} (p q : Fin n → Nat) (hp : ∀ i, p i ≤ N)
    (hq : ∀ i, q i ≤ N) :
    finSum (fun i : Fin n => finSum (fun k : Fin N =>
        (((layerLift p i k : Nat) : Int) - ((layerLift q i k : Nat) : Int)) ^ 2))
      = finSum (fun i : Fin n => ((max (p i) (q i) - min (p i) (q i) : Nat) : Int)) := by
  simp only [layerLift]
  rw [finSum_congr (fun i => layered_sq_dist_row (p i) (q i) (hp i) (hq i))]

/-- The `L1` distance of a table pair, as a finite sum of natural distances. -/
def tableL1 {n : Nat} (p q : Fin n → Nat) : Nat :=
  finSumNat (fun i => max (p i) (q i) - min (p i) (q i))

/-- Isometry against `tableL1`: `|Phi p - Phi q|_2^2 = |p - q|_1` with the right
    side in `Nat` units cast to `Int`. -/
theorem lift_isometry_nat {n N : Nat} (p q : Fin n → Nat) (hp : ∀ i, p i ≤ N)
    (hq : ∀ i, q i ≤ N) :
    finSum (fun i : Fin n => finSum (fun k : Fin N =>
        (((layerLift p i k : Nat) : Int) - ((layerLift q i k : Nat) : Int)) ^ 2))
      = ((tableL1 p q : Nat) : Int) := by
  simp only [tableL1]
  rw [lift_isometry p q hp hq,
    ← finSum_natCast (fun i => (max (p i) (q i) - min (p i) (q i) : Nat))]

/-- Inner product of the lift in scaled integer form:
    `inner (Phi p) (Phi q) = sum_i sum_k Phi p i k * Phi q i k`. -/
def liftInner {n N : Nat} (p q : Fin n → Nat) : Int :=
  finSum (fun i : Fin n => finSum (fun k : Fin N =>
    ((layerLift p i k : Nat) : Int) * ((layerLift q i k : Nat) : Int)))

/-- **Inner product (T-Q-04):** `inner (Phi p, Phi q) = sum_i min(p i, q i)`. -/
theorem lift_inner_eq_min {n N : Nat} (p q : Fin n → Nat) (hp : ∀ i, p i ≤ N)
    (hq : ∀ i, q i ≤ N) :
    liftInner (N := N) p q
      = finSum (fun i : Fin n => ((min (p i) (q i) : Nat) : Int)) := by
  simp only [liftInner, layerLift]
  have hrow : ∀ i : Fin n,
      finSum (fun k : Fin N =>
          (((layered (p i) k : Nat) : Int) * ((layered (q i) k : Nat) : Int)))
        = finSum (fun k : Fin N => ((layered (min (p i) (q i)) k : Nat) : Int)) :=
    fun i => finSum_congr (fun k => layered_mul_pointwise (p i) (q i) k)
  rw [finSum_congr hrow]
  have h : (fun i : Fin n => finSum (fun k : Fin N =>
        ((layered (min (p i) (q i)) k : Nat) : Int)))
      = (fun i : Fin n => ((min (p i) (q i) : Nat) : Int)) := by
    funext i
    have hpi := hp i
    have hqi := hq i
    have hmN : min (p i) (q i) ≤ N := by omega
    exact finSum_layered_of_le (N := N) (m := min (p i) (q i)) hmN
  rw [h]

/-- **Scaled total-variation identity (T-Q-04):** `2*inner + |p-q|_1 = |p|_1 + |q|_1`.
    With `TV(p,q) = |p-q|_1/(2M)` this is `inner = M*(1 - TV(p,q))` for normalized
    tables of mass `M`, exactly the paper's `inner (Phi p, Phi q) = 1 - TV(p,q)`. -/
theorem lift_inner_plus_l1_eq_mass {n N : Nat} (p q : Fin n → Nat) (hp : ∀ i, p i ≤ N)
    (hq : ∀ i, q i ≤ N) :
    2 * liftInner (N := N) p q + (tableL1 p q : Int)
      = (finSumNat p : Int) + (finSumNat q : Int) := by
  rw [lift_inner_eq_min p q hp hq]
  rw [← finSum_mul_const 2 (fun i => ((min (p i) (q i) : Nat) : Int))]
  simp only [tableL1]
  rw [← finSum_natCast (fun i => (max (p i) (q i) - min (p i) (q i) : Nat))]
  rw [← finSum_add]
  have hper : (fun i : Fin n =>
      2 * ((min (p i) (q i) : Nat) : Int)
        + ((max (p i) (q i) - min (p i) (q i) : Nat) : Int))
      = (fun i : Fin n => ((p i : Nat) : Int) + ((q i : Nat) : Int)) := by
    funext i
    omega
  rw [hper, finSum_add, ← finSum_natCast, ← finSum_natCast]

/-- Normalized corollary: `2*inner + |p-q|_1 = 2M` when both tables have mass `M`. -/
theorem lift_inner_eq_mass_minus_tv {n N M : Nat} (p q : Fin n → Nat)
    (hp : ∀ i, p i ≤ N) (hq : ∀ i, q i ≤ N)
    (hpn : finSumNat p = M) (hqn : finSumNat q = M) :
    2 * liftInner (N := N) p q + (tableL1 p q : Int) = 2 * (M : Int) := by
  rw [lift_inner_plus_l1_eq_mass p q hp hq, hpn, hqn]
  omega

/-! ## 4. The ordinary-`L1` obstruction (paper IV.4, four-point rectangle) -/

/-- `l1` norm on the two-point carrier (`Fin 2`). -/
def l1norm (x : Fin 2 → Int) : Int :=
  finSum (fun i => (x i).natAbs)

/-- Disjoint unit tables `f = (1, 0)` and `g = (0, 1)`. -/
def rectF : Fin 2 → Int := fun i => if i.val = 0 then 1 else 0
def rectG : Fin 2 → Int := fun i => if i.val = 1 then 1 else 0

theorem l1norm_rectF : l1norm rectF = 1 := by
  simp [l1norm, finSum, rectF]

theorem l1norm_rectG : l1norm rectG = 1 := by
  simp [l1norm, finSum, rectG]

theorem l1norm_rectF_add_rectG : l1norm (fun i => rectF i + rectG i) = 2 := by
  simp [l1norm, finSum, rectF, rectG]

theorem l1norm_rectF_sub_rectG : l1norm (fun i => rectF i - rectG i) = 2 := by
  simp [l1norm, finSum, rectF, rectG]

/-- **The ordinary-`L1` obstruction (T-Q-04):** the parallelogram identity fails for
    the disjoint unit tables `f, g` — `|f+g|_1^2 + |f-g|_1^2 = 8` but
    `2|f|_1^2 + 2|g|_1^2 = 4`. Equivalently, the four points `0, f, g, f+g` (edge
    distances `1`, diagonal distances `2`) admit no Hilbert-space embedding, so no
    nonlinear Hilbert isometry exists for ordinary `L1`. -/
theorem l1_parallelogram_fails :
    l1norm (fun i => rectF i + rectG i) ^ 2 + l1norm (fun i => rectF i - rectG i) ^ 2
      ≠ 2 * (l1norm rectF) ^ 2 + 2 * (l1norm rectG) ^ 2 := by
  rw [l1norm_rectF_add_rectG, l1norm_rectF_sub_rectG, l1norm_rectF, l1norm_rectG]
  decide

end Aleph.LayerCakeLift
