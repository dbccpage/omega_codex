import Aleph.«0.4.1.14.0.Undischarged»

/-!
# Finite claims from paper 060

Integer and matrix forms of the covering-edge claims whose Aleph
types were missing. The same declarations are the finite forms of the
matching claim ids in
`002_finite_obstruction_calculus/003_from_covering_edge_descent_complexes_to_functorial_presheaves_and_coherence_defects`.
Banach, cyclotomic fields, and transcendental enclosures stay outside.
A proved row is a theorem. An open, interpretive, or scope row is an
undischarged name.

AuthorityEffect: None.
-/

namespace Aleph.Discovery

def iabsC (a : Int) : Int := if 0 ≤ a then a else -a

/-- A functor `F : Pᵒᵖ →` finite normed stalks. `restrict` is contravariant,
`idLaw` is the identity law, and `chainLaw` is chain composition.
The `Nat`-valued `norm` is the finite stand-in for a Banach stalk. -/
structure DiamondFunctor (P : Type) where
  le : P → P → Prop
  stalk : P → Type
  norm : ∀ x, stalk x → Nat
  restrict : ∀ {x y : P}, le x y → stalk y → stalk x
  reflLe : ∀ x, le x x
  transLe : ∀ {x y z : P}, le x y → le y z → le x z
  idLaw : ∀ x (v : stalk x), restrict (reflLe x) v = v
  chainLaw :
    ∀ {x y z : P} (hxy : le x y) (hyz : le y z) (v : stalk z),
      restrict (transLe hxy hyz) v = restrict hxy (restrict hyz v)

structure M2 where
  a : Int
  b : Int
  c : Int
  d : Int
deriving DecidableEq

def M2.mul (x y : M2) : M2 where
  a := x.a * y.a + x.b * y.c
  b := x.a * y.b + x.b * y.d
  c := x.c * y.a + x.d * y.c
  d := x.c * y.b + x.d * y.d

def M2.add (x y : M2) : M2 where
  a := x.a + y.a
  b := x.b + y.b
  c := x.c + y.c
  d := x.d + y.d

def M2.sub (x y : M2) : M2 where
  a := x.a - y.a
  b := x.b - y.b
  c := x.c - y.c
  d := x.d - y.d

def M2.zero : M2 := ⟨0, 0, 0, 0⟩

def M2.idone : M2 := ⟨1, 0, 0, 1⟩

def M2.tr (x : M2) : Int := x.a + x.d

def M2.det (x : M2) : Int := x.a * x.d - x.b * x.c

/-- Classical adjugate. `g.mul g.adj = det(g) * I`. -/
def M2.adj (g : M2) : M2 where
  a := g.d
  b := -g.b
  c := -g.c
  d := g.a

def M2.comm (k x : M2) : M2 := (k.mul x).sub (x.mul k)

theorem m2_mul_assoc (x y z : M2) : (x.mul y).mul z = x.mul (y.mul z) := by
  cases x; cases y; cases z
  simp [M2.mul, M2.mk.injEq]
  grind

theorem m2_leibniz (k x y : M2) :
    M2.comm k (x.mul y) =
      ((M2.comm k x).mul y).add (x.mul (M2.comm k y)) := by
  cases k; cases x; cases y
  simp [M2.comm, M2.mul, M2.sub, M2.add, M2.mk.injEq]
  grind

theorem m2_dk (k : M2) : M2.comm k k = M2.zero := by
  cases k
  simp [M2.comm, M2.mul, M2.sub, M2.zero]

/-- Degree-1 block of the curved derivation: associativity, the
Leibniz law, and `D K = 0`. -/
theorem po001_c16 (k x y z : M2) :
    (x.mul y).mul z = x.mul (y.mul z) ∧
      M2.comm k (x.mul y) =
        ((M2.comm k x).mul y).add (x.mul (M2.comm k y)) ∧
      M2.comm k k = M2.zero :=
  ⟨m2_mul_assoc x y z, m2_leibniz k x y, m2_dk k⟩

theorem iabsC_one (lam : Int) (h : iabsC lam ≤ 1) : lam = -1 ∨ lam = 0 ∨ lam = 1 := by
  unfold iabsC at h
  by_cases hp : 0 ≤ lam
  · have : lam ≤ 1 := by simpa [hp] using h
    omega
  · have : -lam ≤ 1 := by simpa [hp] using h
    omega

theorem iabsC_bound (lam w : Int) (h : iabsC lam ≤ 1) : lam * w ≤ iabsC w := by
  rcases iabsC_one lam h with h1 | h0 | hp
  · subst h1
    unfold iabsC
    split <;> omega
  · subst h0
    unfold iabsC
    split <;> omega
  · subst hp
    unfold iabsC
    split <;> omega

/-- One-row primal-dual bound: a multiplier with `d λ = 0` and `|λ| ≤ 1`
is a lower bound on every primal residual. Equality at one `t` certifies it. -/
theorem po001_c18 (z lam d : Int) (hker : d * lam = 0) (hlam : iabsC lam ≤ 1) :
    ∀ t, lam * z ≤ iabsC (z - d * t) := by
  intro t
  have hcomm : lam * d = d * lam := by grind
  have hzero : lam * d * t = 0 := by
    rw [hcomm, hker]
    omega
  have key : lam * z = lam * (z - d * t) := by
    grind
  rw [key]
  exact iabsC_bound lam (z - d * t) hlam

def curv (rba rcb rca : Int) : Int := rba * rcb - rca

/-- Flat extension along agreeing saturated paths is unique, the
normal form keeps the mixed terms, and cancellable endpoint gauges
preserve flatness. -/
theorem po001_c19 :
    (∀ p1 p2 : Int, p1 = p2 →
      ∃ rca, curv p1 1 rca = 0 ∧ curv p2 1 rca = 0 ∧
        ∀ rca', curv p1 1 rca' = 0 → rca' = rca) ∧
    (curv (1 + 1) (1 + 1) (1 + 0) = 3 ∧ (0 : Int) ≠ 3) ∧
    (∀ g h k : Int, g ≠ 0 → h ≠ 0 → (g * k * h = 0 ↔ k = 0)) := by
  refine ⟨?_, ?_, ?_⟩
  · intro p1 p2 hp
    refine ⟨p1, ?_, ?_, ?_⟩
    · simp [curv]
    · simp [curv, hp]
    · intro rca' h
      simp [curv] at h
      omega
  · decide
  · intro g h k hg hh
    constructor
    · intro hz
      rcases Int.mul_eq_zero.mp hz with hk | hh0
      · rcases Int.mul_eq_zero.mp hk with hg0 | hk0
        · exact absurd hg0 hg
        · exact hk0
      · exact absurd hh0 hh
    · intro hk
      simp [hk]

def routeTombstone (steps budget state : Nat) : Option Nat :=
  if budget < steps then some (state + 2 * steps + 1) else none

/-- The routing model halts when the step count exceeds the budget
and records a pure stamp of that state. The stamp is not an
authentication bit. -/
theorem po001_c20 (steps budget state : Nat) :
    (budget < steps →
      routeTombstone steps budget state = some (state + 2 * steps + 1)) ∧
    (steps ≤ budget → routeTombstone steps budget state = none) := by
  constructor
  · intro h
    simp [routeTombstone, h]
  · intro h
    have : ¬ budget < steps := by omega
    simp [routeTombstone, this]

/-- Diamond operational commutator equals the curvature gap of the
two branches against one long edge, with the flat and curved fixtures. -/
theorem po001_c21 (r10 r31 r20 r32 r30 v : Int) :
    (r10 * r31 * v - r20 * r32 * v) =
      ((r10 * r31 - r30) - (r20 * r32 - r30)) * v ∧
      ((2 * 3 - 6 * 1) * 5 = 0 ∧ (2 * 3 - 7 * 1) * 5 = -5 ∧
        iabsC ((2 * 3 - 7 * 1) * 5) = 5) := by
  constructor
  · grind
  · decide

def ledgerCharge (m : Nat) : Nat := 2 * m

/-- The model assigns charge `2m` to `m` collapsed records. -/
theorem po001_c22 (m : Nat) : ledgerCharge m = 2 * m := rfl

def faceDelta2 (rba rdc hdcb hdca hdba hcba : Int) : Int :=
  rba * hdcb - hdca + hdba - hcba * rdc

def faceCurv (rba rcb rca : Int) : Int := rba * rcb - rca

/-- Theorem 3.6 on a face-poset four-chain: the operator coboundary
of curvature is zero for arbitrary integer restrictions. -/
theorem po001_c23 (rba rcb rca rdc rdb rda : Int) :
    faceDelta2 rba rdc
      (faceCurv rcb rdc rdb)
      (faceCurv rca rdc rda)
      (faceCurv rba rdb rda)
      (faceCurv rba rcb rca) = 0 := by
  simp [faceDelta2, faceCurv]
  grind

def bit (b : Bool) : Int := if b then 1 else -1

def chsh (a0 a1 b0 b1 : Bool) : Int :=
  bit a0 * bit b0 + bit a0 * bit b1 + bit a1 * bit b0 - bit a1 * bit b1

def natDist (x y : Nat) : Nat := if x ≥ y then x - y else y - x

/-- A one-bit two-context distance vanishes iff a global value exists,
and every local CHSH assignment is at most 2 while the PR value 4
sits 2 above that bound. -/
theorem po001_c24 (x y : Nat) :
    ((x = y) ↔ natDist x y = 0) ∧
      ((x = y) ↔ ∃ g : Nat, g = x ∧ g = y) ∧
      (∀ a0 a1 b0 b1, iabsC (chsh a0 a1 b0 b1) ≤ 2) ∧
      ((1 + 1 + 1 + 1 : Int) - 2 = 2) := by
  refine ⟨?_, ?_, ?_, by decide⟩
  · constructor
    · intro h
      subst h
      simp [natDist]
    · intro h
      by_cases hxy : x ≥ y
      · simp [natDist, hxy] at h
        omega
      · simp [natDist, hxy] at h
        omega
  · constructor
    · intro h
      exact ⟨x, rfl, h⟩
    · intro ⟨g, hx, hy⟩
      rw [← hx, hy]
  · intro a0 a1 b0 b1
    cases a0 <;> cases a1 <;> cases b0 <;> cases b1 <;> decide

/-- Exact squaring encloses `2(√2 - 1)` between `828/1000` and
`829/1000`: `(1 + 828/2000)² < 2 < (1 + 829/2000)²`, width `1/1000`. -/
theorem po001_c25 :
    ((1414 : Int) * 1414 < 2 * 1000 * 1000) ∧
      (2 * 2000 * 2000 < (2829 : Int) * 2829) ∧
      ((829 : Rat) / 1000 - (828 : Rat) / 1000 = (1 : Rat) / 1000) := by
  refine ⟨by decide, by decide, by grind⟩

def sx : M2 := ⟨0, 1, 1, 0⟩
def sz : M2 := ⟨1, 0, 0, -1⟩

theorem m2_tr_conj (g a : M2) (hdet : g.det = 1) :
    (((g.mul a).mul g.adj).tr) = a.tr := by
  cases g; cases a
  simp [M2.mul, M2.adj, M2.tr, M2.det] at *
  grind

theorem pauli_loop : (sx.mul sz).mul (sx.mul sz) ≠ M2.idone := by
  decide

/-- Trace is invariant under determinant-one conjugation, and a
concrete Wilson loop is not the identity. -/
theorem po001_c26 (g a : M2) (hdet : g.det = 1) :
    ((g.mul a).mul g.adj).tr = a.tr ∧
      (sx.mul sz).mul (sx.mul sz) ≠ M2.idone :=
  ⟨m2_tr_conj g a hdet, pauli_loop⟩

/-- Oriented tetrahedral face circulations cancel, and a noncommuting
mutation is visible. -/
theorem po001_c27 (e01 e12 e02 e23 e03 e13 : Int) :
    (e01 + e12 - e02) + (e02 + e23 - e03) +
        (e03 + (-e13) - e01) + (e13 + (-e23) - e12) = 0 ∧
      sx.mul sz ≠ sz.mul sx := by
  constructor
  · omega
  · decide

def po001_c04_standard : ScopeFence
    "Strict presheaf completion unlocks the 1-categorical presheaf and category-of-elements interface" :=
  ⟨()⟩

def po001_c13_interpretive : ScopeFence
    "Curvature is read as a local coherence defect and a signed obstruction to functoriality" :=
  ⟨()⟩

def po001_c14_scope : ScopeFence
    "No physical necessity, infinite-time persistence, global cross-observer norm, unconditioned authority, or generic higher cohomology is claimed" :=
  ⟨()⟩

def po001_c15_open : OpenSentence
    "Promoting curvature to a generic H2 class requires a flat-complex hypothesis or a curved-cohomology construction and a separate gauge-rectification theorem" :=
  ⟨()⟩

end Aleph.Discovery
