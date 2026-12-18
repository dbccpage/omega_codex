/-!
# Absolute-value coordinate gauge

Source: `atlas/papers/003_projection_obstruction/020_coordinate_wise_additivity`,
Theorems 1–3. The scalar field in this Init target is `Int` for the general
finite coordinate set and `Rat` for the two-coordinate form. `ℝ` is not a type
in the Init-only Aleph target.

`abs_hom` is absolute homogeneity on each axis: `ν(c e_i) = |c| ν(e_i)`.
A coordinate swap is an explicit involution. Invariance under every swap
forces the basis weights to agree, which is the permutation step of Theorem 1.
The two-coordinate `Rat` form uses `Rat.abs`.

CE1 is the squared Euclidean gauge on `Int`: it is not an absolute-value
multiple of the coordinate sum, and it is not absolutely homogeneous.
CE5 is the coordinatewise cap `min(1, ·)`, which is disjoint-additive and
symmetric and fails absolute homogeneity. The prose power `0 < p < 1` is a
real-analytic formula; this cap is the exact finite witness available here.

AuthorityEffect: None.

Terms: `CoordIntL1`, `RatGauge`, and the swap involution are supplied.
-/

namespace Aleph.SignedCoordinateGauge

def ray {n : Nat} (i : Fin n) (c : Int) : Fin n → Int :=
  fun j => if j = i then c else 0

def basis {n : Nat} (i : Fin n) : Fin n → Int :=
  ray i 1

def coordWeighted : {n : Nat} → (Fin n → Nat) → (Fin n → Int) → Nat
  | 0, _, _ => 0
  | m + 1, w, x =>
    w (Fin.last m) * (x (Fin.last m)).natAbs +
      coordWeighted (fun i => w (Fin.castSucc i)) (fun i => x (Fin.castSucc i))

def absSum : {n : Nat} → (Fin n → Int) → Nat
  | 0, _ => 0
  | m + 1, x =>
    (x (Fin.last m)).natAbs + absSum (fun i => x (Fin.castSucc i))

/-- GS-000 Theorem 1 hypotheses on integer coordinates, with absolute values. -/
structure CoordIntL1 (n : Nat) where
  ν : (Fin n → Int) → Nat
  map_zero : ν (fun _ => 0) = 0
  disjoint_add : ∀ x y : Fin n → Int,
    (∀ i, x i = 0 ∨ y i = 0) → ν (fun i => x i + y i) = ν x + ν y
  abs_hom : ∀ (i : Fin n) (c : Int), ν (ray i c) = c.natAbs * ν (basis i)

def lift {n : Nat} (y : Fin n → Int) : Fin (n + 1) → Int :=
  fun i => if h : (i : Nat) < n then y ⟨(i : Nat), h⟩ else 0

def restrict {n : Nat} (x : Fin (n + 1) → Int) : Fin n → Int :=
  fun i => x (Fin.castSucc i)

def front {n : Nat} (x : Fin (n + 1) → Int) : Fin (n + 1) → Int :=
  fun i => if i = Fin.last n then 0 else x i

def tip {n : Nat} (x : Fin (n + 1) → Int) : Fin (n + 1) → Int :=
  fun i => if i = Fin.last n then x i else 0

theorem lift_add {n : Nat} (x y : Fin n → Int) :
    lift (fun i => x i + y i) = fun i => lift x i + lift y i := by
  funext i
  by_cases h : (i : Nat) < n
  · simp [lift, h]
  · simp [lift, h]

theorem lift_disjoint {n : Nat} {x y : Fin n → Int}
    (h : ∀ i, x i = 0 ∨ y i = 0) : ∀ i, lift x i = 0 ∨ lift y i = 0 := by
  intro i
  by_cases hi : (i : Nat) < n
  · rcases h ⟨(i : Nat), hi⟩ with hx | hy
    · left
      simp [lift, hi, hx]
    · right
      simp [lift, hi, hy]
  · left
    simp [lift, hi]

theorem lift_ray {n : Nat} (i : Fin n) (c : Int) :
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

theorem lift_restrict_eq_front {n : Nat} (x : Fin (n + 1) → Int) :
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

theorem tip_eq_ray {n : Nat} (x : Fin (n + 1) → Int) :
    tip x = ray (Fin.last n) (x (Fin.last n)) := by
  funext i
  by_cases h : i = Fin.last n
  · simp [tip, ray, h]
  · simp [tip, ray, h]

theorem front_add_tip {n : Nat} (x : Fin (n + 1) → Int) :
    (fun i => front x i + tip x i) = x := by
  funext i
  by_cases h : i = Fin.last n
  · simp [front, tip, h]
  · simp [front, tip, h]

def descend {n : Nat} (A : CoordIntL1 (n + 1)) : CoordIntL1 n where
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
  abs_hom := by
    intro i c
    rw [lift_ray, lift_basis]
    exact A.abs_hom (Fin.castSucc i) c

theorem coordWeighted_congr {n : Nat} {w w' : Fin n → Nat} {x : Fin n → Int}
    (h : ∀ i, w i = w' i) : coordWeighted w x = coordWeighted w' x := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [coordWeighted]
    rw [h (Fin.last n)]
    exact congrArg (fun z => _ + z) (ih (fun i => h (Fin.castSucc i)))

theorem coordWeighted_const {n : Nat} (c : Nat) (x : Fin n → Int) :
    coordWeighted (fun _ => c) x = c * absSum x := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp [coordWeighted, absSum, ih, Nat.mul_add]

/-- Theorem 1 on `Int`: absolute homogeneity and disjoint supports give
`ν(x) = Σ_i |x_i| ν(e_i)`. -/
theorem coord_int_l1_weighted {n : Nat} (A : CoordIntL1 n) (x : Fin n → Int) :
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
    rw [A.abs_hom (Fin.last n) (x (Fin.last n))] at hsum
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
          A.ν (basis (Fin.last n)) * (x (Fin.last n)).natAbs +
            coordWeighted (fun i => A.ν (basis (Fin.castSucc i))) (restrict x) := by
      simp [coordWeighted]
      rfl
    rw [hsplit, ← hih]
    calc
      A.ν x = A.ν (lift (restrict x)) + (x (Fin.last n)).natAbs * A.ν (basis (Fin.last n)) := hsum
      _ = A.ν (basis (Fin.last n)) * (x (Fin.last n)).natAbs + (descend A).ν (restrict x) := by
        rw [Nat.mul_comm ((x (Fin.last n)).natAbs), Nat.add_comm]
        rfl

def swapFwd {n : Nat} (i j k : Fin n) : Fin n :=
  if k = i then j else if k = j then i else k

theorem swapFwd_invol {n : Nat} (i j k : Fin n) : swapFwd i j (swapFwd i j k) = k := by
  by_cases hki : k = i
  · by_cases hij : i = j
    · simp [swapFwd, hki, hij]
    · simp [swapFwd, hki, hij]
  · by_cases hkj : k = j
    · simp [swapFwd, hki, hkj]
    · simp [swapFwd, hki, hkj]

def pull {n : Nat} (bak : Fin n → Fin n) (x : Fin n → Int) : Fin n → Int :=
  fun k => x (bak k)

theorem pull_basis {n : Nat} (fwd bak : Fin n → Fin n)
    (left_inv : ∀ k, fwd (bak k) = k) (right_inv : ∀ k, bak (fwd k) = k) (i : Fin n) :
    pull bak (basis i) = basis (fwd i) := by
  funext k
  simp [pull, basis, ray]
  by_cases h : bak k = i
  · have hk : k = fwd i := by
      have hfwd := congrArg fwd h
      rw [left_inv] at hfwd
      exact hfwd
    subst hk
    simp [h, right_inv]
  · have hk : k ≠ fwd i := by
      intro hk
      apply h
      rw [hk]
      exact right_inv i
    simp [h, hk]

/-- Invariance under the swap of `i` and `j` equates the two basis weights. -/
theorem swap_weights_equal {n : Nat} (A : CoordIntL1 n) (i j : Fin n)
    (hinv : ∀ x, A.ν (pull (swapFwd i j) x) = A.ν x) :
    A.ν (basis i) = A.ν (basis j) := by
  have hpull := pull_basis (swapFwd i j) (swapFwd i j)
    (fun k => swapFwd_invol i j k) (fun k => swapFwd_invol i j k) i
  have hfwd : swapFwd i j i = j := by
    simp [swapFwd]
  rw [hfwd] at hpull
  have h := hinv (basis i)
  rw [hpull] at h
  exact h.symm

/-- Theorem 1 scalar form: swap invariance collapses the weighted sum to one
absolute-value multiple. -/
theorem coord_int_l1_scalar_of_swaps {n : Nat} (A : CoordIntL1 (n + 1))
    (hswap : ∀ i, A.ν (basis i) = A.ν (basis (Fin.last n))) (x : Fin (n + 1) → Int) :
    A.ν x = A.ν (basis (Fin.last n)) * absSum x := by
  rw [coord_int_l1_weighted A x]
  rw [coordWeighted_congr hswap]
  exact coordWeighted_const _ x

/-- Two-coordinate form over `Rat`, the exact scalar field of this target. -/
structure RatGauge where
  ν : Rat → Rat → Rat
  disj : ∀ a b, ν a b = ν a 0 + ν 0 b
  hom0 : ∀ a, ν a 0 = Rat.abs a * ν 1 0
  hom1 : ∀ b, ν 0 b = Rat.abs b * ν 0 1

theorem rat_weighted (G : RatGauge) (a b : Rat) :
    G.ν a b = Rat.abs a * G.ν 1 0 + Rat.abs b * G.ν 0 1 := by
  rw [G.disj, G.hom0, G.hom1]

theorem rat_swap_weights (G : RatGauge) (hinv : ∀ a b, G.ν b a = G.ν a b) :
    G.ν 1 0 = G.ν 0 1 :=
  (hinv 1 0).symm

theorem rat_scalar (G : RatGauge) (hinv : ∀ a b, G.ν b a = G.ν a b) (a b : Rat) :
    G.ν a b = G.ν 1 0 * (Rat.abs a + Rat.abs b) := by
  have hw := rat_swap_weights G hinv
  rw [rat_weighted, hw, Rat.mul_comm (Rat.abs a), Rat.mul_comm (Rat.abs b), ← Rat.mul_add]

def l2sq (x y : Int) : Nat :=
  x.natAbs ^ 2 + y.natAbs ^ 2

/-- The ℓ¹ gauge and the square of the ℓ² gauge have the same zero kernel. -/
theorem l1_and_l2sq_same_zero (x y : Int) :
    x.natAbs + y.natAbs = 0 ↔ l2sq x y = 0 := by
  simp [l2sq, Nat.pow_two, Nat.add_eq_zero_iff, Nat.mul_eq_zero]

theorem equal_zero_kernel_different_geometry :
    l2sq 1 1 ≠ ((1 : Int).natAbs + (1 : Int).natAbs) ^ 2 := by
  decide

theorem l2sq_not_abs_homogeneous :
    ¬ (∀ c x y : Int, l2sq (c * x) (c * y) = c.natAbs * l2sq x y) := by
  intro h
  have h' := h 2 1 0
  simp [l2sq] at h'

theorem l2sq_not_scalar_l1 :
    ¬ (∃ w : Nat, ∀ x y : Int, l2sq x y = w * (x.natAbs + y.natAbs)) := by
  intro ⟨w, hw⟩
  have h10 := hw 1 0
  have h20 := hw 2 0
  simp [l2sq] at h10 h20
  omega

def cap1 (n : Nat) : Nat :=
  if n = 0 then 0 else 1

def capGauge (x y : Nat) : Nat :=
  cap1 x + cap1 y

theorem cap_disjoint (x y : Nat) : capGauge x 0 + capGauge 0 y = capGauge x y := by
  simp [capGauge, cap1]

theorem cap_symmetric (x y : Nat) : capGauge x y = capGauge y x := by
  simp [capGauge, Nat.add_comm]

theorem cap1_subadditive (a b : Nat) : cap1 (a + b) ≤ cap1 a + cap1 b := by
  simp [cap1]
  by_cases ha : a = 0 <;> by_cases hb : b = 0 <;> simp [ha, hb]

theorem cap_subadditive (a b c d : Nat) :
    capGauge (a + c) (b + d) ≤ capGauge a b + capGauge c d := by
  simp [capGauge]
  have h1 := cap1_subadditive a c
  have h2 := cap1_subadditive b d
  omega

theorem cap_not_abs_homogeneous :
    ¬ (∀ c x : Nat, capGauge (c * x) 0 = c * capGauge x 0) := by
  intro h
  have h' := h 2 1
  simp [capGauge, cap1] at h'


/-! ## Wave 2 (papers 020/030): weight uniqueness (gauge freedom)

AuthorityEffect: None.  `coord_int_l1_weighted` represents a signed
coordinate gauge by its basis weights; the representation is unique,
so the only gauge freedom in the coordinate classification is the
weight profile itself (and, under swap invariance, its common scalar
by `coord_int_l1_scalar_of_swaps`). -/

theorem coordWeighted_eq_zero_of_forall_zero {n : Nat} (w : Fin n → Nat)
    (x : Fin n → Int) (hx : ∀ i, x i = 0) : coordWeighted w x = 0 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    show w (Fin.last n) * (x (Fin.last n)).natAbs +
        coordWeighted (fun i => w (Fin.castSucc i))
          (fun i => x (Fin.castSucc i)) = 0
    rw [hx (Fin.last n),
      ih (fun i => w (Fin.castSucc i)) (fun i => x (Fin.castSucc i))
        (fun i => hx (Fin.castSucc i))]
    simp

theorem coordWeighted_basis {n : Nat} (w : Fin n → Nat) (i : Fin n) :
    coordWeighted w (basis i) = w i := by
  induction n with
  | zero => exact i.elim0
  | succ n ih =>
    by_cases hi : i = Fin.last n
    · subst hi
      have hrest : coordWeighted (fun i => w (Fin.castSucc i))
          (fun i => basis (Fin.last n) (Fin.castSucc i)) = 0 := by
        apply coordWeighted_eq_zero_of_forall_zero
        intro j
        have hne : Fin.castSucc j ≠ Fin.last n := by
          intro h
          have hv := congrArg Fin.val h
          simp [Fin.last] at hv
          omega
        simp [basis, ray, hne]
      show w (Fin.last n) * (basis (Fin.last n) (Fin.last n)).natAbs +
          coordWeighted (fun i => w (Fin.castSucc i))
            (fun i => basis (Fin.last n) (Fin.castSucc i)) = w (Fin.last n)
      rw [hrest]
      simp [basis, ray]
    · obtain ⟨j, hj⟩ : ∃ j : Fin n, Fin.castSucc j = i := by
        have hne : i.val ≠ n := by
          intro hv; apply hi; apply Fin.ext; simp [Fin.last, hv]
        have hlt : i.val < n := by omega
        exact ⟨⟨i.val, hlt⟩, Fin.ext rfl⟩
      subst hj
      have hlast : basis (Fin.castSucc j) (Fin.last n) = 0 := by
        have hne : Fin.last n ≠ Fin.castSucc j := by
          intro h
          have hv := congrArg Fin.val h
          simp [Fin.last] at hv
          omega
        simp [basis, ray, hne]
      have hrest : (fun i => basis (Fin.castSucc j) (Fin.castSucc i)) =
          basis j := by
        funext k
        by_cases hk : k = j
        · subst hk; simp [basis, ray]
        · have hne : Fin.castSucc k ≠ Fin.castSucc j := by
            intro h; apply hk; exact Fin.ext (congrArg (fun i : Fin (n + 1) => i.val) h)
          simp [basis, ray, hk, hne]
      simp [coordWeighted, hlast, hrest, ih]

/-- Weight-profile uniqueness: equal signed coordinate gauges have
equal weights at every coordinate. -/
theorem coordWeighted_weights_unique {n : Nat} {w w' : Fin n → Nat}
    (h : ∀ x : Fin n → Int, coordWeighted w x = coordWeighted w' x)
    (i : Fin n) : w i = w' i := by
  have hi := h (basis i)
  rwa [coordWeighted_basis, coordWeighted_basis] at hi

#print axioms coordWeighted_basis
#print axioms coordWeighted_weights_unique

#print axioms coord_int_l1_weighted
#print axioms coord_int_l1_scalar_of_swaps
#print axioms swap_weights_equal
#print axioms rat_scalar
#print axioms l2sq_not_scalar_l1
#print axioms cap_not_abs_homogeneous

end Aleph.SignedCoordinateGauge
