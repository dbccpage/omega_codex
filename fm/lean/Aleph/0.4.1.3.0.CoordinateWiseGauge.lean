import Aleph.«0.0.0.0.4.FiberObstruction»

/-!
# Coordinate-wise gauge on a finite coordinate set

Source: `atlas/papers/003_projection_obstruction/020_coordinate_wise_additivity`
(`coordinate_wise_additivity.md`, GS-000 Theorems 1–3 and §2.4–§2.5).

This module records the finite natural-number core of those statements.
`ν` is an opaque gauge. Disjoint-support additivity, one-coordinate
homogeneity, and equality of basis values are hypotheses. Basis equality is
the consequence of a coordinate permutation used by Theorem 1. This file does
not construct a permutation action, a graph, or `Aut(G)`.

The comparison function is the coordinate sum `coordL1`. Under the hypotheses,
`ν` equals the weighted coordinate sum, and on a nonempty coordinate set a
common basis value collapses that sum to one scalar times `coordL1`.
Uniform edge weights are an extra hypothesis in the collapse to an unweighted
sum. The arithmetic counterexamples are natural-number analogues of CE1–CE5.
They do not check a real seminorm.

The two-edge replay `(3,-4)` and `(1,2)` has orbit-weighted total 13 and
unweighted total 10. Magnitudes `(7,3)` and `(3,7)` with weights `(1,2)` have
the same unweighted total and weighted totals 13 and 17. That pair is an
`Aleph.Obstruction.O` witness for the unweighted report and the weighted demand.

AuthorityEffect: None.

Terms: `CoordNatL1`, the coordinate lists, and the two report maps are supplied.
-/

namespace Aleph.CoordinateWiseGauge

def ray {n : Nat} (i : Fin n) (c : Nat) : Fin n → Nat :=
  fun j => if j = i then c else 0

def basis {n : Nat} (i : Fin n) : Fin n → Nat :=
  ray i 1

def coordWeighted : {n : Nat} → (Fin n → Nat) → (Fin n → Nat) → Nat
  | 0, _, _ => 0
  | m + 1, w, x =>
    w (Fin.last m) * x (Fin.last m) +
      coordWeighted (fun i => w (Fin.castSucc i)) (fun i => x (Fin.castSucc i))

def coordL1 : {n : Nat} → (Fin n → Nat) → Nat
  | 0, _ => 0
  | m + 1, x =>
    x (Fin.last m) + coordL1 (fun i => x (Fin.castSucc i))

/-- Positive-coordinate hypotheses of GS-000 Theorem 1.
`basis_equal` is the basis consequence of coordinate symmetry, not a
permutation action. -/
structure CoordNatL1 (n : Nat) where
  ν : (Fin n → Nat) → Nat
  map_zero : ν (fun _ => 0) = 0
  disjoint_add : ∀ x y : Fin n → Nat,
    (∀ i, x i = 0 ∨ y i = 0) → ν (fun i => x i + y i) = ν x + ν y
  coord_hom : ∀ (i : Fin n) (c : Nat),
    ν (ray i c) = c * ν (basis i)
  basis_equal : ∀ i j : Fin n, ν (basis i) = ν (basis j)

def lift {n : Nat} (y : Fin n → Nat) : Fin (n + 1) → Nat :=
  fun i => if h : (i : Nat) < n then y ⟨(i : Nat), h⟩ else 0

def restrict {n : Nat} (x : Fin (n + 1) → Nat) : Fin n → Nat :=
  fun i => x (Fin.castSucc i)

def front {n : Nat} (x : Fin (n + 1) → Nat) : Fin (n + 1) → Nat :=
  fun i => if i = Fin.last n then 0 else x i

def tip {n : Nat} (x : Fin (n + 1) → Nat) : Fin (n + 1) → Nat :=
  fun i => if i = Fin.last n then x i else 0

theorem lift_add {n : Nat} (x y : Fin n → Nat) :
    lift (fun i => x i + y i) = fun i => lift x i + lift y i := by
  funext i
  by_cases h : (i : Nat) < n
  · simp [lift, h]
  · simp [lift, h]

theorem lift_disjoint {n : Nat} {x y : Fin n → Nat}
    (h : ∀ i, x i = 0 ∨ y i = 0) :
    ∀ i, lift x i = 0 ∨ lift y i = 0 := by
  intro i
  by_cases hi : (i : Nat) < n
  · rcases h ⟨(i : Nat), hi⟩ with hx | hy
    · left
      simp [lift, hi, hx]
    · right
      simp [lift, hi, hy]
  · left
    simp [lift, hi]

theorem lift_ray {n : Nat} (i : Fin n) (c : Nat) :
    lift (ray i c) = ray (Fin.castSucc i) c := by
  funext j
  by_cases h : (j : Nat) < n
  · have hiff : (⟨(j : Nat), h⟩ : Fin n) = i ↔ j = Fin.castSucc i := by
      constructor
      · intro heq
        apply Fin.ext
        simp
        exact congrArg (fun z : Fin n => (z : Nat)) heq
      · intro heq
        apply Fin.ext
        simp
        exact congrArg (fun z : Fin (n + 1) => (z : Nat)) heq
    by_cases heq : j = Fin.castSucc i
    · simp [lift, ray, heq]
    · simp [lift, ray, h, heq, hiff]
  · have hne : j ≠ Fin.castSucc i := by
      intro heq
      have hlt : (Fin.castSucc i : Nat) < n := by simp
      have : (j : Nat) < n := by simp [heq]
      exact h this
    simp [lift, ray, h, hne]

theorem lift_basis {n : Nat} (i : Fin n) :
    lift (basis i) = basis (Fin.castSucc i) := by
  unfold basis
  exact lift_ray i 1

theorem lift_restrict_eq_front {n : Nat} (x : Fin (n + 1) → Nat) :
    lift (restrict x) = front x := by
  funext j
  by_cases hlast : j = Fin.last n
  · subst hlast
    simp [lift, front, Fin.val_last]
  · have hlt : (j : Nat) < n := by
      have hlt' : (j : Nat) < n + 1 := j.isLt
      have hne : (j : Nat) ≠ n := by
        intro hv
        apply hlast
        exact Fin.ext (by simp [Fin.val_last]; exact hv)
      omega
    simp [lift, front, restrict, hlast, hlt]

theorem tip_eq_ray {n : Nat} (x : Fin (n + 1) → Nat) :
    tip x = ray (Fin.last n) (x (Fin.last n)) := by
  funext i
  by_cases h : i = Fin.last n
  · simp [tip, ray, h]
  · simp [tip, ray, h]

theorem front_add_tip {n : Nat} (x : Fin (n + 1) → Nat) :
    (fun i => front x i + tip x i) = x := by
  funext i
  by_cases h : i = Fin.last n
  · simp [front, tip, h]
  · simp [front, tip, h]

def descend {n : Nat} (A : CoordNatL1 (n + 1)) : CoordNatL1 n where
  ν y := A.ν (lift y)
  map_zero := by
    have hz : lift (fun _ : Fin n => 0) = fun _ => 0 := by
      funext i
      simp [lift]
    simp [hz, A.map_zero]
  disjoint_add := by
    intro x y hdis
    rw [lift_add]
    exact A.disjoint_add (lift x) (lift y) (lift_disjoint hdis)
  coord_hom := by
    intro i c
    rw [lift_ray, lift_basis]
    exact A.coord_hom (Fin.castSucc i) c
  basis_equal := by
    intro i j
    rw [lift_basis, lift_basis]
    exact A.basis_equal (Fin.castSucc i) (Fin.castSucc j)

theorem coordWeighted_const {n : Nat} (c : Nat) (x : Fin n → Nat) :
    coordWeighted (fun _ => c) x = c * coordL1 x := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp [coordWeighted, coordL1, ih, Nat.mul_add]

theorem coordWeighted_congr {n : Nat} {w w' x : Fin n → Nat}
    (h : ∀ i, w i = w' i) : coordWeighted w x = coordWeighted w' x := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [coordWeighted]
    rw [h (Fin.last n)]
    exact congrArg (fun z => _ + z) (ih (fun i => h (Fin.castSucc i)))

/-- GS-000 Theorem 1, positive-coordinate core.
Disjoint-support additivity and one-coordinate homogeneity decompose `ν`
into the weighted coordinate sum. The weights are the gauge values on the
basis rays. -/
theorem coord_nat_l1_weighted {n : Nat} (A : CoordNatL1 n) (x : Fin n → Nat) :
    A.ν x = coordWeighted (fun i => A.ν (basis i)) x := by
  induction n with
  | zero =>
    have hx : x = fun _ => 0 := by
      funext i
      exact Fin.elim0 i
    rw [hx, A.map_zero]
    rfl
  | succ n ih =>
    have hdis : ∀ i, front x i = 0 ∨ tip x i = 0 := by
      intro i
      by_cases h : i = Fin.last n
      · left
        simp [front, h]
      · right
        simp [tip, h]
    have hsum := A.disjoint_add (front x) (tip x) hdis
    rw [front_add_tip] at hsum
    rw [← lift_restrict_eq_front, tip_eq_ray] at hsum
    rw [A.coord_hom (Fin.last n) (x (Fin.last n))] at hsum
    have hih := ih (descend A) (restrict x)
    have hinner :
        coordWeighted (fun i => (descend A).ν (basis i)) (restrict x) =
          coordWeighted (fun i => A.ν (basis (Fin.castSucc i))) (restrict x) := by
      apply coordWeighted_congr
      intro i
      show (descend A).ν (basis i) = A.ν (basis (Fin.castSucc i))
      rw [show (descend A).ν (basis i) = A.ν (lift (basis i)) from rfl]
      rw [lift_basis]
    rw [hinner] at hih
    have hsplit :
        coordWeighted (fun i => A.ν (basis i)) x =
          A.ν (basis (Fin.last n)) * x (Fin.last n) +
            coordWeighted (fun i => A.ν (basis (Fin.castSucc i))) (restrict x) := by
      simp [coordWeighted]
      rfl
    rw [hsplit, ← hih]
    calc
      A.ν x = A.ν (lift (restrict x)) + x (Fin.last n) * A.ν (basis (Fin.last n)) := hsum
      _ = A.ν (basis (Fin.last n)) * x (Fin.last n) + (descend A).ν (restrict x) := by
        rw [Nat.mul_comm (x (Fin.last n)), Nat.add_comm]
        rfl

/-- GS-000 Theorem 1, scalar core on a nonempty coordinate set.
Basis equality supplies the common weight `ν(e_last)`. -/
theorem coord_nat_l1_scalar {n : Nat} (A : CoordNatL1 (n + 1)) (x : Fin (n + 1) → Nat) :
    A.ν x = A.ν (basis (Fin.last n)) * coordL1 x := by
  rw [coord_nat_l1_weighted A x]
  rw [coordWeighted_congr (fun i => A.basis_equal i (Fin.last n))]
  exact coordWeighted_const _ x

/-- Faithfulness of a nonempty gauge forces the common basis weight to be positive. -/
theorem weight_pos_of_faithful {n : Nat} (A : CoordNatL1 (n + 1))
    (faithful : ∀ x, A.ν x = 0 → x = fun _ => 0) :
    0 < A.ν (basis (Fin.last n)) := by
  refine Nat.pos_of_ne_zero ?_
  intro h0
  have hz := congrFun (faithful (basis (Fin.last n)) h0) (Fin.last n)
  simp [basis, ray] at hz

/-- GS-000 Theorem 2, declared identification.
Equal transported gauges and the two weighted representations force equal
weights when the source gauge attains 1. No graph automorphism is constructed. -/
theorem declared_orbit_weights_equal {α β : Type}
    (j1 : α → Nat) (j2 : β → Nat) (J1 : α → Nat) (J2 : β → Nat)
    (c1 c2 : Nat) (τ : α → β)
    (hτ : ∀ v, j2 (τ v) = j1 v)
    (hJ1 : ∀ v, J1 v = c1 * j1 v)
    (hJ2 : ∀ w, J2 w = c2 * j2 w)
    (hInv : ∀ v, J2 (τ v) = J1 v)
    (v1 : α) (hv1 : j1 v1 = 1) :
    c1 = c2 := by
  have h := hInv v1
  rw [hJ2, hτ, hv1, Nat.mul_one, hJ1, hv1, Nat.mul_one] at h
  exact h.symm

def sumList : List Nat → Nat
  | [] => 0
  | a :: as => a + sumList as

theorem sumList_map_mul (w : Nat) (l : List Nat) :
    sumList (l.map (fun x => w * x)) = w * sumList l := by
  induction l with
  | nil => rfl
  | cons a as ih =>
    simp [sumList, ih, Nat.mul_add]

/-- GS-000 Theorem 3, two-edge arithmetic core. The shared weight is a hypothesis. -/
theorem uniform_two (w x y : Nat) : w * x + w * y = w * (x + y) :=
  (Nat.mul_add w x y).symm

/-- GS-000 §2.4 replay: orbit weights 1 and 2 give 13; the unweighted total is 10. -/
def pairL1 (a b : Int) : Nat := a.natAbs + b.natAbs

theorem orbit_weighted_replay :
    (1 * pairL1 3 (-4) + 2 * pairL1 1 2 = 13) ∧
    (pairL1 3 (-4) + pairL1 1 2 = 10) := by
  decide

/-- Same per-edge diagnostics and the same weights give the same weighted total. -/
def dotLists (w x : List Nat) : Nat :=
  sumList (List.zipWith (· * ·) w x)

theorem fixed_profile_factors (w d1 d2 : List Nat) (h : d1 = d2) :
    dotLists w d1 = dotLists w d2 := by
  subst h
  rfl

/-- GS-000 §3.5: unweighted totals can agree while weights `(1, 2)` give 13 and 17. -/
theorem unweighted_report_hides_orbit_weights :
    Aleph.Obstruction.O (fun p : Nat × Nat => p.1 + p.2) (fun p => p.1 + 2 * p.2) (7, 3) (3, 7) := by
  decide

theorem unweighted_report_does_not_decode_weights :
    ¬ Aleph.Obstruction.Factors (fun p : Nat × Nat => p.1 + p.2) (fun p => p.1 + 2 * p.2) :=
  Aleph.Obstruction.O_blocks_factors _ _ unweighted_report_hides_orbit_weights

/-- CE1 arithmetic analogue: a square sum is not a scalar multiple of the coordinate sum. -/
theorem ce1_quadratic_not_l1_scalar :
    ¬ (∃ w : Nat, ∀ x y : Nat, x ^ 2 + y ^ 2 = w * (x + y)) := by
  intro ⟨w, hw⟩
  have h10 := hw 1 0
  have h20 := hw 2 0
  simp [Nat.pow_succ, Nat.pow_zero] at h10 h20
  omega

/-- CE2 arithmetic analogue: unequal coordinate weights are not one scalar ℓ¹ sum. -/
theorem ce2_weighted_l1_not_uniform :
    ¬ (∃ w : Nat, ∀ x y : Nat, x + 2 * y = w * (x + y)) := by
  intro ⟨w, hw⟩
  have h10 := hw 1 0
  have h01 := hw 0 1
  omega

/-- CE3 arithmetic analogue: a cross term does not split into one function of each coordinate. -/
theorem ce3_cross_edge_coupling_not_edge_local :
    ¬ (∃ f g : Nat → Nat, ∀ a b : Nat, a + b + a * b = f a + g b) := by
  intro ⟨f, g, hfg⟩
  have h00 := hfg 0 0
  have h10 := hfg 1 0
  have h01 := hfg 0 1
  have h11 := hfg 1 1
  omega

/-- CE4 arithmetic analogue: orbit weights 1 and 2 do not collapse to one unweighted scalar. -/
theorem ce4_orbit_weighted_not_unweighted :
    ¬ (∃ α : Nat, ∀ x y : Nat, x + 2 * y = α * (x + y)) :=
  ce2_weighted_l1_not_uniform

/-- CE5 arithmetic witness at exponent 2. This is not the prose gauge for `0 < p < 1`. -/
theorem ce5_square_not_homogeneous :
    ¬ (∀ c x : Nat, (c * x) ^ 2 = c * x ^ 2) := by
  intro h
  have := h 2 1
  omega

#print axioms coord_nat_l1_weighted
#print axioms coord_nat_l1_scalar
#print axioms weight_pos_of_faithful
#print axioms declared_orbit_weights_equal
#print axioms unweighted_report_does_not_decode_weights
#print axioms ce1_quadratic_not_l1_scalar
#print axioms ce5_square_not_homogeneous

end Aleph.CoordinateWiseGauge
