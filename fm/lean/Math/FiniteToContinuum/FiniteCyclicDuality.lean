/-!
# Finite cyclic duality

Core-only Lean 4.33, no Mathlib, no `Classical.choice`. A port, with new statements,
of the finite stages of `atlas/030_finite_to_continuum/code/pontryagin_duality.py` and
`coda_2d_pontryagin.py` (stages 0 and 1 and the classes `DiscreteLatticeFourier` and
`Discrete2DTorusFourier`, whose loops never evaluate a character).

A character of Z/N takes values in the turns `j/N` of the circle, written as the
residue `j < N`; the circle itself is not constructed here. The pairing
`pair N k x = k*x mod N` is bi-additive, symmetric and nondegenerate; every additive
map `Nat -> Z/N` is `pair N (φ 1)`, so the index map is an additive bijection
Z/N -> Hom(Z/N, Z/N) (finite Pontryagin duality for one cyclic factor), and points
are separated by characters (the bidual evaluation is injective; surjectivity is not stated). For Z/N1 x Z/N2 the
circle-valued pairing `k1*x1/N1 + k2*x2/N2 mod 1` is written as a residue mod `N1*N2`;
it is nondegenerate, separates points, every additive character that kills the two periods
is a pairing with an index pair below the periods, every index pair gives such a character, and
index pairs below the periods give distinct characters: a one-to-one correspondence. Characters are maps on `Nat` (and `Nat x Nat`)
that kill the periods, so they factor through the finite groups (`Character.period`).
-/

namespace FiniteToContinuum.FiniteCyclicDuality

/-- Circle-valued pairing on Z/N, written as the residue `k*x mod N` (turn `k*x/N`). -/
def pair (N k x : Nat) : Nat := (k * x) % N

theorem pair_lt (N k x : Nat) (h : 0 < N) : pair N k x < N := Nat.mod_lt _ h

theorem pair_symm (N k x : Nat) : pair N k x = pair N x k := by
  unfold pair; rw [Nat.mul_comm]

theorem pair_add_left (N k k' x : Nat) :
    pair N (k + k') x = (pair N k x + pair N k' x) % N := by
  unfold pair; rw [Nat.add_mul, Nat.add_mod]

theorem pair_add_right (N k x x' : Nat) :
    pair N k (x + x') = (pair N k x + pair N k x') % N := by
  unfold pair; rw [Nat.mul_add, Nat.add_mod]

theorem pair_mod_left (N k x : Nat) : pair N (k % N) x = pair N k x := by
  unfold pair; rw [Nat.mod_mul_mod]

theorem pair_mod_right (N k x : Nat) : pair N k (x % N) = pair N k x := by
  unfold pair; rw [Nat.mul_mod_mod]

theorem pair_one (N k : Nat) : pair N k 1 = k % N := by
  unfold pair; rw [Nat.mul_one]

theorem pair_period (N k : Nat) : pair N k N = 0 := by
  unfold pair; exact Nat.mul_mod_left k N

/-- Nondegeneracy: a character index that pairs trivially with every point is zero mod N. -/
theorem nondegenerate (N k : Nat) (h : ∀ x, pair N k x = 0) : k % N = 0 := by
  rw [← pair_one]; exact h 1

/-- An additive character of Z/N with values in Z/N (the turns `j/N`). -/
structure Character (N : Nat) where
  toFun : Nat → Nat
  lt : ∀ x, toFun x < N
  add : ∀ x y, toFun (x + y) = (toFun x + toFun y) % N

theorem Character.map_zero {N : Nat} (φ : Character N) : φ.toFun 0 = 0 := by
  have h := φ.add 0 0
  have hl := φ.lt 0
  simp only [Nat.add_zero] at h
  -- φ0 = (φ0 + φ0) % N with φ0 < N
  have : (φ.toFun 0 + φ.toFun 0) % N = φ.toFun 0 := h.symm
  rcases Nat.lt_or_ge (φ.toFun 0 + φ.toFun 0) N with hlt | hge
  · rw [Nat.mod_eq_of_lt hlt] at this; omega
  · rw [Nat.mod_eq_sub_mod hge, Nat.mod_eq_of_lt (by omega)] at this; omega

/-- Every character is pairing with its value at the generator. -/
theorem Character.eq_pair {N : Nat} (φ : Character N) (x : Nat) :
    φ.toFun x = pair N (φ.toFun 1) x := by
  induction x with
  | zero => rw [φ.map_zero]; unfold pair; simp
  | succ n ih =>
    rw [φ.add, ih, pair_add_right, pair_one, Nat.mod_eq_of_lt (φ.lt 1)]

/-- The character attached to an index `k`. -/
def ofIndex (N k : Nat) (h : 0 < N) : Character N where
  toFun x := pair N k x
  lt x := pair_lt N k x h
  add x y := pair_add_right N k x y

/-- Duality, surjective half: every character is `ofIndex` of an index below `N`. -/
theorem character_is_index {N : Nat} (h : 0 < N) (φ : Character N) :
    φ.toFun 1 < N ∧ ∀ x, φ.toFun x = (ofIndex N (φ.toFun 1) h).toFun x :=
  ⟨φ.lt 1, fun x => φ.eq_pair x⟩

/-- Duality, injective half: indices below `N` with equal characters are equal. -/
theorem index_injective (N k k' : Nat) (h : 0 < N) (hk : k < N) (hk' : k' < N)
    (he : ∀ x, (ofIndex N k h).toFun x = (ofIndex N k' h).toFun x) : k = k' := by
  have h1 := he 1
  simp only [ofIndex, pair_one, Nat.mod_eq_of_lt hk, Nat.mod_eq_of_lt hk'] at h1
  exact h1

/-- The index map is additive: `ofIndex (k + k')` is the pointwise sum of characters. -/
theorem index_additive (N k k' x : Nat) (h : 0 < N) :
    (ofIndex N (k + k') h).toFun x =
      ((ofIndex N k h).toFun x + (ofIndex N k' h).toFun x) % N :=
  pair_add_left N k k' x

/-- Points below `N` are separated by characters (the bidual evaluation is injective; its
surjectivity is not stated). -/
theorem points_separated (N x y : Nat) (hx : x < N) (hy : y < N)
    (he : ∀ k, pair N k x = pair N k y) : x = y := by
  have h1 := he 1
  rw [pair_symm N 1 x, pair_symm N 1 y, pair_one, pair_one,
    Nat.mod_eq_of_lt hx, Nat.mod_eq_of_lt hy] at h1
  exact h1

/-! Two dimensions: Z/N1 x Z/N2 with the circle-valued pairing
`k1*x1/N1 + k2*x2/N2 mod 1`, written as a residue mod `N1*N2`. -/

def pair2 (N1 N2 k1 k2 x1 x2 : Nat) : Nat :=
  (k1 * x1 * N2 + k2 * x2 * N1) % (N1 * N2)

theorem pair2_axis1 (N1 N2 k1 k2 : Nat) :
    pair2 N1 N2 k1 k2 1 0 = (k1 % N1) * N2 := by
  unfold pair2
  simp only [Nat.mul_one, Nat.mul_zero, Nat.zero_mul, Nat.add_zero]
  exact Nat.mul_mod_mul_right N2 k1 N1

theorem pair2_axis2 (N1 N2 k1 k2 : Nat) :
    pair2 N1 N2 k1 k2 0 1 = (k2 % N2) * N1 := by
  unfold pair2
  simp only [Nat.mul_one, Nat.mul_zero, Nat.zero_mul, Nat.zero_add]
  rw [Nat.mul_comm N1 N2]
  exact Nat.mul_mod_mul_right N1 k2 N2

/-- Two-dimensional nondegeneracy: an index pairing trivially with both axes is zero. -/
theorem nondegenerate2 (N1 N2 k1 k2 : Nat) (h1 : 0 < N1) (h2 : 0 < N2)
    (h : ∀ x1 x2, pair2 N1 N2 k1 k2 x1 x2 = 0) : k1 % N1 = 0 ∧ k2 % N2 = 0 := by
  have a := h 1 0
  have b := h 0 1
  rw [pair2_axis1] at a
  rw [pair2_axis2] at b
  exact ⟨(Nat.mul_eq_zero.mp a).resolve_right (by omega),
         (Nat.mul_eq_zero.mp b).resolve_right (by omega)⟩

/-- Two-dimensional point separation on the axes. -/
theorem points_separated2 (N1 N2 x1 x2 y1 y2 : Nat) (h1 : 0 < N1) (h2 : 0 < N2)
    (hx1 : x1 < N1) (hy1 : y1 < N1) (hx2 : x2 < N2) (hy2 : y2 < N2)
    (he : ∀ k1 k2, pair2 N1 N2 k1 k2 x1 x2 = pair2 N1 N2 k1 k2 y1 y2) :
    x1 = y1 ∧ x2 = y2 := by
  have a := he 1 0
  have b := he 0 1
  unfold pair2 at a b
  simp only [Nat.one_mul, Nat.zero_mul, Nat.add_zero, Nat.zero_add] at a b
  rw [Nat.mul_mod_mul_right, Nat.mul_mod_mul_right, Nat.mod_eq_of_lt hx1,
    Nat.mod_eq_of_lt hy1] at a
  rw [Nat.mul_comm N1 N2, Nat.mul_mod_mul_right, Nat.mul_mod_mul_right,
    Nat.mod_eq_of_lt hx2, Nat.mod_eq_of_lt hy2] at b
  exact ⟨Nat.eq_of_mul_eq_mul_right h2 a, Nat.eq_of_mul_eq_mul_right h1 b⟩

/-- Two-dimensional characters into the turns `j/(N1*N2)`, killing both periods. -/
structure Character2 (N1 N2 : Nat) where
  toFun : Nat → Nat → Nat
  lt : ∀ x1 x2, toFun x1 x2 < N1 * N2
  add : ∀ x1 x2 y1 y2, toFun (x1 + y1) (x2 + y2) = (toFun x1 x2 + toFun y1 y2) % (N1 * N2)
  kill1 : toFun N1 0 = 0
  kill2 : toFun 0 N2 = 0

/-- The first axis of a two-dimensional character, as a one-dimensional character. -/
def Character2.axis1 {N1 N2 : Nat} (φ : Character2 N1 N2) : Character (N1 * N2) where
  toFun x := φ.toFun x 0
  lt x := φ.lt x 0
  add x y := by have h := φ.add x 0 y 0; simpa using h

def Character2.axis2 {N1 N2 : Nat} (φ : Character2 N1 N2) : Character (N1 * N2) where
  toFun x := φ.toFun 0 x
  lt x := φ.lt 0 x
  add x y := by have h := φ.add 0 x 0 y; simpa using h

theorem split_axes {N1 N2 : Nat} (φ : Character2 N1 N2) (x1 x2 : Nat) :
    φ.toFun x1 x2 = (φ.toFun x1 0 + φ.toFun 0 x2) % (N1 * N2) := by
  have h := φ.add x1 0 0 x2
  simpa using h

/-- If `N1 * a` vanishes mod `N1 * N2`, then `a` is a multiple of `N2`. -/
theorem period_forces_multiple (N1 N2 a : Nat) (h1 : 0 < N1)
    (h : (a * N1) % (N1 * N2) = 0) : N2 ∣ a := by
  have hd : N1 * N2 ∣ N1 * a := by
    rw [Nat.mul_comm N1 a]; exact Nat.dvd_of_mod_eq_zero h
  exact (Nat.mul_dvd_mul_iff_left h1).mp hd

/-- Two-dimensional duality, surjective half: every character is a pairing. -/
theorem character2_is_pairing (N1 N2 : Nat) (h1 : 0 < N1) (h2 : 0 < N2)
    (φ : Character2 N1 N2) :
    ∃ k1 k2, ∀ x1 x2, φ.toFun x1 x2 = pair2 N1 N2 k1 k2 x1 x2 := by
  have e1 : ∀ x, φ.toFun x 0 = pair (N1 * N2) (φ.toFun 1 0) x :=
    fun x => φ.axis1.eq_pair x
  have e2 : ∀ x, φ.toFun 0 x = pair (N1 * N2) (φ.toFun 0 1) x :=
    fun x => φ.axis2.eq_pair x
  have d1 : N2 ∣ φ.toFun 1 0 := by
    apply period_forces_multiple N1 N2 _ h1
    have := φ.kill1; rw [e1] at this; unfold pair at this; exact this
  have d2 : N1 ∣ φ.toFun 0 1 := by
    apply period_forces_multiple N2 N1 _ h2
    have := φ.kill2; rw [e2, Nat.mul_comm N1 N2] at this; unfold pair at this; exact this
  obtain ⟨k1, hk1⟩ := d1
  obtain ⟨k2, hk2⟩ := d2
  refine ⟨k1, k2, fun x1 x2 => ?_⟩
  rw [split_axes, e1, e2, hk1, hk2]
  unfold pair pair2
  rw [Nat.mod_add_mod, Nat.add_mod_mod]
  congr 1
  rw [Nat.mul_comm N2 k1, Nat.mul_right_comm k1 N2 x1, Nat.mul_comm N1 k2,
    Nat.mul_right_comm k2 N1 x2]

/-- A character factors through Z/N: it kills the period. -/
theorem Character.period {N : Nat} (φ : Character N) : φ.toFun N = 0 := by
  rw [φ.eq_pair]; exact pair_period N _

theorem pair2_symm (N1 N2 k1 k2 x1 x2 : Nat) :
    pair2 N1 N2 k1 k2 x1 x2 = pair2 N1 N2 x1 x2 k1 k2 := by
  unfold pair2; rw [Nat.mul_comm k1 x1, Nat.mul_comm k2 x2]

/-- Every index pair gives a two-dimensional character. -/
def ofIndex2 (N1 N2 k1 k2 : Nat) (h1 : 0 < N1) (h2 : 0 < N2) : Character2 N1 N2 where
  toFun x1 x2 := pair2 N1 N2 k1 k2 x1 x2
  lt x1 x2 := Nat.mod_lt _ (Nat.mul_pos h1 h2)
  add x1 x2 y1 y2 := by
    unfold pair2
    rw [← Nat.add_mod]
    congr 1
    simp only [Nat.mul_add, Nat.add_mul]
    omega
  kill1 := by
    unfold pair2
    have e : k1 * N1 * N2 + k2 * 0 * N1 = k1 * (N1 * N2) := by
      rw [Nat.mul_zero, Nat.zero_mul, Nat.add_zero, Nat.mul_assoc]
    rw [e, Nat.mul_mod_left]
  kill2 := by
    unfold pair2
    have e : k1 * 0 * N2 + k2 * N2 * N1 = k2 * (N1 * N2) := by
      rw [Nat.mul_zero, Nat.zero_mul, Nat.zero_add, Nat.mul_assoc, Nat.mul_comm N2 N1]
    rw [e, Nat.mul_mod_left]

/-- Reducing the indices below the periods does not change the pairing. -/
theorem pair2_mod (N1 N2 k1 k2 x1 x2 : Nat) :
    pair2 N1 N2 (k1 % N1) (k2 % N2) x1 x2 = pair2 N1 N2 k1 k2 x1 x2 := by
  unfold pair2
  conv => rhs; rw [← Nat.mod_add_div k1 N1, ← Nat.mod_add_div k2 N2]
  have e : (k1 % N1 + N1 * (k1 / N1)) * x1 * N2 + (k2 % N2 + N2 * (k2 / N2)) * x2 * N1 =
      (k1 % N1 * x1 * N2 + k2 % N2 * x2 * N1) + (N1 * N2) * (k1 / N1 * x1 + k2 / N2 * x2) := by
    simp only [Nat.mul_add, Nat.mul_comm, Nat.mul_left_comm]
    omega
  rw [e, Nat.add_mul_mod_self_left]

/-- Every two-dimensional character is the pairing with an index pair below the periods. -/
theorem character2_is_bounded_pairing (N1 N2 : Nat) (h1 : 0 < N1) (h2 : 0 < N2)
    (φ : Character2 N1 N2) :
    ∃ k1 k2, k1 < N1 ∧ k2 < N2 ∧ ∀ x1 x2, φ.toFun x1 x2 = pair2 N1 N2 k1 k2 x1 x2 := by
  obtain ⟨k1, k2, hk⟩ := character2_is_pairing N1 N2 h1 h2 φ
  exact ⟨k1 % N1, k2 % N2, Nat.mod_lt _ h1, Nat.mod_lt _ h2,
    fun x1 x2 => by rw [pair2_mod]; exact hk x1 x2⟩

/-- Two-dimensional duality, injective half: index pairs below the periods give different
characters. With `character2_is_bounded_pairing` and `ofIndex2`, characters of Z/N1 x Z/N2
that kill both periods correspond one to one to index pairs below the periods. -/
theorem index2_injective (N1 N2 k1 k2 l1 l2 : Nat) (h1 : 0 < N1) (h2 : 0 < N2)
    (hk1 : k1 < N1) (hl1 : l1 < N1) (hk2 : k2 < N2) (hl2 : l2 < N2)
    (he : ∀ x1 x2, pair2 N1 N2 k1 k2 x1 x2 = pair2 N1 N2 l1 l2 x1 x2) :
    k1 = l1 ∧ k2 = l2 :=
  points_separated2 N1 N2 k1 k2 l1 l2 h1 h2 hk1 hl1 hk2 hl2
    (fun x1 x2 => by rw [pair2_symm, he, ← pair2_symm])

end FiniteToContinuum.FiniteCyclicDuality
