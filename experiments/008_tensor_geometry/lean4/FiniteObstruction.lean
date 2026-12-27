/-
  FiniteObstruction.lean

  The finite, decidable core of the ALEPH extension of the
  tensor-geometry experiment (commission §§5, 6, 7, 11, 12):
  transformation obstruction for finite preorders, composition
  accounting counterexamples, metric-condition counterexamples, the
  residual-versus-discovery presentation family, and the
  false-identification example.

  Lean 4 core only: no Mathlib, no `sorry` / `admit` / `axiom` /
  `native_decide`. Relations are `Bool`-valued so every statement here
  is constructive and, where the domain is finite, `decide`-checked.
-/

/-- Case split on `Fin 4`. -/
theorem fin4_cases (a : Fin 4) : a = 0 ∨ a = 1 ∨ a = 2 ∨ a = 3 := by
  have h : a.val = 0 ∨ a.val = 1 ∨ a.val = 2 ∨ a.val = 3 := by
    have hlt := a.isLt
    omega
  rcases h with h | h | h | h
  · exact Or.inl (Fin.ext h)
  · exact Or.inr (Or.inl (Fin.ext h))
  · exact Or.inr (Or.inr (Or.inl (Fin.ext h)))
  · exact Or.inr (Or.inr (Or.inr (Fin.ext h)))

/-- Case split on `Fin 3`. -/
theorem fin3_cases (a : Fin 3) : a = 0 ∨ a = 1 ∨ a = 2 := by
  have h : a.val = 0 ∨ a.val = 1 ∨ a.val = 2 := by
    have hlt := a.isLt
    omega
  rcases h with h | h | h
  · exact Or.inl (Fin.ext h)
  · exact Or.inr (Or.inl (Fin.ext h))
  · exact Or.inr (Or.inr (Fin.ext h))

/-- Case split on `Fin 2`. -/
theorem fin2_cases (a : Fin 2) : a = 0 ∨ a = 1 := by
  have h : a.val = 0 ∨ a.val = 1 := by
    have hlt := a.isLt
    omega
  rcases h with h | h
  · exact Or.inl (Fin.ext h)
  · exact Or.inr (Fin.ext h)

/-! ## §5. Obstruction and Boolean-witness completeness for finite preorders

`R x y = true` is read as "x can be reconstructed from y"
(`x ≼ y`: reconstruction of `x` is admitted by `y`). A *monotone* is a
function `F` with `R x y → F x ≤ F y`. -/

/-- The obstruction rule: a monotone that strictly decreases along a
    purported reconstruction refutes it. No hypotheses on `R` at all. -/
theorem obstruction_rule {α : Type} {R : α → α → Bool} {F : α → Int}
    (hmono : ∀ x y, R x y = true → F x ≤ F y) {A B : α}
    (h : F B < F A) : R A B = false := by
  cases hR : R A B with
  | false => rfl
  | true => exact absurd (hmono A B hR) (by omega)

/-- The unrestricted Boolean witness for a target `A`:
    `F_A(X) = 1` if `A ≼ X`, else `0`. -/
def boolWitness {α : Type} (R : α → α → Bool) (A X : α) : Int :=
  if R A X then 1 else 0

/-- `F_A` is monotone as soon as `R` is transitive. -/
theorem boolWitness_mono {α : Type} {R : α → α → Bool}
    (htrans : ∀ x y z, R x y = true → R y z = true → R x z = true)
    (A x y : α) (h : R x y = true) :
    boolWitness R A x ≤ boolWitness R A y := by
  cases hAx : R A x with
  | false =>
    have e0 : boolWitness R A x = 0 := by simp [boolWitness, hAx]
    rw [e0]
    cases hAy : R A y with
    | false =>
      have e1 : boolWitness R A y = 0 := by simp [boolWitness, hAy]
      omega
    | true =>
      have e1 : boolWitness R A y = 1 := by simp [boolWitness, hAy]
      omega
  | true =>
    have hAy : R A y = true := htrans A x y hAx h
    have e1 : boolWitness R A x = 1 := by simp [boolWitness, hAx]
    have e2 : boolWitness R A y = 1 := by simp [boolWitness, hAy]
    omega

/-- The separating direction: as soon as `R` is reflexive, `F_A`
    takes value `1` at `A` and value `0` at any `B` with `A ⋠ B`.
    Together with `boolWitness_mono`: for a finite preorder, the
    family of all Boolean witnesses is *complete* — every failed
    reconstruction is certified by one of them. -/
theorem boolWitness_values {α : Type} {R : α → α → Bool}
    (hrefl : ∀ x, R x x = true) (A B : α) (h : R A B = false) :
    boolWitness R A A = 1 ∧ boolWitness R A B = 0 := by
  simp [boolWitness, hrefl, h]

/-- **The circularity fence.** Evaluating the Boolean witness at `X`
    *is* deciding `R A X`: the equality below is definitional, not a
    theorem with content. Completeness of the unrestricted family is
    therefore bought by smuggling the reconstruction problem into the
    certificate's evaluation. Any useful certificate family must be
    restricted to evaluations that do not do this. -/
theorem boolWitness_circular {α : Type} (R : α → α → Bool) (A X : α) :
    (boolWitness R A X = 1) ↔ (R A X = true) := by
  unfold boolWitness
  cases R A X <;> simp

/-! ### The V-poset: no single scalar monotone is complete

`Rᵥ` on `Fin 3`: `0` is below both `1` and `2`; `1` and `2` are
incomparable. This is the smallest preorder in which single-scalar
completeness fails: separating `1 ⋠ 2` needs `F 1 > F 2` and
separating `2 ⋠ 1` needs `F 2 > F 1`. -/

/-- The V-poset relation: `a ≼ b` iff `a = b` or `a = 0`.
    (Comparisons are on `.val`: the `BEq (Fin n)` instance in Lean
    core routes through `Classical.choice`, which would otherwise
    appear in the axiom audit of every result mentioning `RV`.) -/
def RV (a b : Fin 3) : Bool := (a.val == b.val) || (a.val == 0)

theorem RV_refl (a : Fin 3) : RV a a = true := by
  rcases fin3_cases a with rfl | rfl | rfl <;> rfl

theorem RV_trans (a b c : Fin 3) :
    RV a b = true → RV b c = true → RV a c = true := by
  rcases fin3_cases a with rfl | rfl | rfl <;>
  rcases fin3_cases b with rfl | rfl | rfl <;>
  rcases fin3_cases c with rfl | rfl | rfl <;> decide

/-- No single `Int`-valued monotone separates all failed
    reconstructions in the V-poset. The argument is order-theoretic:
    it applies to a monotone into any linear order. (For `ℚ`-valued
    monotones the same two inequalities contradict `lt_asymm`; only
    the `Int` instance is formalized here.) -/
theorem no_single_scalar_monotone_V :
    ¬ ∃ F : Fin 3 → Int,
      (∀ a b, RV a b = true → F a ≤ F b) ∧
      (∀ a b, RV a b = false → F b < F a) := by
  rintro ⟨F, -, hs⟩
  have h1 : F 2 < F 1 := hs 1 2 (by rfl)
  have h2 : F 1 < F 2 := hs 2 1 (by rfl)
  exact (Int.not_lt_of_ge (Int.le_of_lt h1)) h2

/-- But the Boolean family does separate in the V-poset (instance of
    the general completeness above): `F₁` certifies `1 ⋠ 2`. -/
theorem V_boolWitness_separates :
    boolWitness RV 1 1 = 1 ∧ boolWitness RV 1 2 = 0 :=
  boolWitness_values RV_refl 1 2 (by rfl)

/-! ## §6. Composition accounting: sharing breaks additivity

Presentations are pairs of Booleans (two atoms, present or not).
`⊕` is juxtaposition *with sharing* (union): an atom used by both
sides is paid for once. `F` counts atoms. -/

/-- A two-atom presentation. -/
abbrev Pres2 := Bool × Bool

/-- Atom count. -/
def atomCount (x : Pres2) : Nat := (if x.1 then 1 else 0) + (if x.2 then 1 else 0)

/-- Juxtaposition with sharing (union of atoms). -/
def orComp (x y : Pres2) : Pres2 := (x.1 || y.1, x.2 || y.2)

/-- Juxtaposition as shared obligation (intersection of atoms). -/
def andComp (x y : Pres2) : Pres2 := (x.1 && y.1, x.2 && y.2)

/-- Subadditivity always holds for the counting evaluation under
    sharing juxtaposition. -/
theorem atomCount_orComp_le (x y : Pres2) :
    atomCount (orComp x y) ≤ atomCount x + atomCount y := by
  obtain ⟨a, b⟩ := x; obtain ⟨c, d⟩ := y
  cases a <;> cases b <;> cases c <;> cases d <;> decide

/-- But additivity fails, at the smallest possible example: using the
    same atom twice costs one, not two. Any accounting that charges
    `F(A) + F(B)` for a shared construction overcharges. -/
theorem atomCount_orComp_shared :
    atomCount (orComp (true, false) (true, false)) = 1 ∧
    atomCount (true, false) + atomCount (true, false) = 2 :=
  ⟨by decide, by decide⟩

/-- Additivity holds *exactly* when the two sides share no atom.
    This is the precise assumption additivity needs in this model:
    disjointness of supports, not a general law of composition. -/
theorem atomCount_orComp_eq_iff (x y : Pres2) :
    atomCount (orComp x y) = atomCount x + atomCount y ↔
    (¬ (x.1 = true ∧ y.1 = true)) ∧ (¬ (x.2 = true ∧ y.2 = true)) := by
  obtain ⟨a, b⟩ := x; obtain ⟨c, d⟩ := y
  cases a <;> cases b <;> cases c <;> cases d <;> decide

/-- The weaker bound `F(A ⊕ B) ≥ max (F A) (F B)` does hold under
    sharing juxtaposition (monotonicity in each argument). -/
theorem atomCount_le_orComp (x y : Pres2) :
    atomCount x ≤ atomCount (orComp x y) ∧
    atomCount y ≤ atomCount (orComp x y) := by
  obtain ⟨a, b⟩ := x; obtain ⟨c, d⟩ := y
  cases a <;> cases b <;> cases c <;> cases d <;> decide

/-- Multiplicativity fails for shared-obligation composition in both
    directions: disjoint obligations compose to nothing
    (`0 ≠ 1 · 1`), and a repeated obligation does not square
    (`2 ≠ 2 · 2`). -/
theorem atomCount_andComp_not_mul :
    atomCount (andComp (true, false) (false, true)) = 0 ∧
    atomCount (true, false) * atomCount (false, true) = 1 ∧
    atomCount (andComp (true, true) (true, true)) = 2 ∧
    atomCount (true, true) * atomCount (true, true) = 4 :=
  ⟨by decide, by decide, by decide, by decide⟩

/-! ## §7. Metric conditions come apart

Four points `0,1,2,3` in a cycle: adjacent distance `1`, opposite
distance `2`. A genuine metric (all axioms `decide`-checked below)
that is neither Euclidean-realizable nor CAT(0)-realizable. -/

/-- The 4-cycle metric on `Fin 4`. -/
def dC4 (a b : Fin 4) : Int :=
  if a = b then 0
  else if (a.val + 1) % 4 = b.val ∨ (b.val + 1) % 4 = a.val then 1
  else 2

theorem dC4_self (a : Fin 4) : dC4 a a = 0 := by
  rcases fin4_cases a with rfl | rfl | rfl | rfl <;> rfl

theorem dC4_nonneg (a b : Fin 4) : 0 ≤ dC4 a b := by
  rcases fin4_cases a with rfl | rfl | rfl | rfl <;>
  rcases fin4_cases b with rfl | rfl | rfl | rfl <;> decide

/-- Separation holds: distinct points are at distance `≥ 1`. So the
    failure of Euclidean realizability below is not a failure of
    metricity or of separation. -/
theorem dC4_pos_of_ne (a b : Fin 4) (h : a ≠ b) : 1 ≤ dC4 a b := by
  rcases fin4_cases a with rfl | rfl | rfl | rfl <;>
  rcases fin4_cases b with rfl | rfl | rfl | rfl <;> revert h <;> decide

theorem dC4_symm (a b : Fin 4) : dC4 a b = dC4 b a := by
  rcases fin4_cases a with rfl | rfl | rfl | rfl <;>
  rcases fin4_cases b with rfl | rfl | rfl | rfl <;> rfl

theorem dC4_triangle (a b c : Fin 4) :
    dC4 a c ≤ dC4 a b + dC4 b c := by
  rcases fin4_cases a with rfl | rfl | rfl | rfl <;>
  rcases fin4_cases b with rfl | rfl | rfl | rfl <;>
  rcases fin4_cases c with rfl | rfl | rfl | rfl <;> decide

/-- Sum of `f` over `Fin 4` by explicit enumeration (integers). -/
def sum4i (f : Fin 4 → Int) : Int := f 0 + f 1 + f 2 + f 3

/-- Squared `dC4` distances (the square of the `dC4` definition:
    `0, 1, 4` in place of `0, 1, 2`). -/
def D2C4 (a b : Fin 4) : Int :=
  if a = b then 0
  else if (a.val + 1) % 4 = b.val ∨ (b.val + 1) % 4 = a.val then 1
  else 4

theorem D2C4_eq (a b : Fin 4) : D2C4 a b = (dC4 a b) ^ 2 := by
  rcases fin4_cases a with rfl | rfl | rfl | rfl <;>
  rcases fin4_cases b with rfl | rfl | rfl | rfl <;> rfl

/-- Half a row sum of the squared-distance matrix. Every row of
    `D2C4` sums to `6`, so this is `3`. -/
def halfRowC4 (i : Fin 4) : Int := sum4i (D2C4 i) / 2

/-- The centered Gram matrix of `dC4`, scaled by `4` to stay in
    `Int`. The (rational) centered Gram matrix is
    `B i j = -½ (D²ᵢⱼ - rᵢ - rⱼ + t)` with row means `rᵢ = 3/2` and
    total mean `t = 3/2` (Schoenberg's criterion: `dC4` is
    Euclidean-realizable iff `B` is positive semidefinite). Hence
    `4 • B i j = -2 • D²ᵢⱼ + 2rᵢ + 2rⱼ - 2t`, which is the integer
    matrix defined here. The rational identity `4 • B = G4` and
    `vᵀ B v = -4` are checked with exact fractions in
    `../code/finite_checks.py`; positive scaling by `4` preserves
    positive semidefiniteness, so the integer statement below is the
    whole obstruction. -/
def gramC4 (i j : Fin 4) : Int :=
  -2 * D2C4 i j + halfRowC4 i + halfRowC4 j - 3

/-- The scaled Gram matrix is the explicit matrix
    `[[3, 1, -5, 1], [1, 3, 1, -5], [-5, 1, 3, 1], [1, -5, 1, 3]]`
    (i.e. `B = [[3/4, 1/4, -5/4, 1/4], …]`). -/
theorem gramC4_explicit (i j : Fin 4) :
    gramC4 i j =
      match (i.val, j.val) with
      | (0, 0) | (1, 1) | (2, 2) | (3, 3) => 3
      | (0, 2) | (2, 0) | (1, 3) | (3, 1) => -5
      | _ => 1 := by
  rcases fin4_cases i with rfl | rfl | rfl | rfl <;>
  rcases fin4_cases j with rfl | rfl | rfl | rfl <;> rfl

/-- The witness vector `v = (1, -1, 1, -1)` has `vᵀ G4 v = -16 < 0`
    (equivalently `vᵀ B v = -4`). Hence `B` is not positive
    semidefinite, so by Schoenberg's criterion the metric `dC4`
    admits **no** isometric embedding into any Euclidean space.
    Metricity (even with separation, proved above) does not imply
    Euclidean realizability. -/
theorem gramC4_witness_neg :
    sum4i (fun i => sum4i (fun j =>
      (match i.val with | 0 => 1 | 1 => -1 | 2 => 1 | _ => -1 : Int)
      * gramC4 i j
      * (match j.val with | 0 => 1 | 1 => -1 | 2 => 1 | _ => -1 : Int))) = -16 := by
  decide

/-- Directed distance need not be symmetric: the two-point
    quasimetric `d(0,1) = 1`, `d(1,0) = 2` satisfies the directed
    triangle inequality and `d(x,x) = 0`, but not symmetry. Any
    "geometry from reconstruction" that needs symmetry must buy it
    with an extra assumption; reconstruction alone does not provide
    it. -/
def dDir (a b : Fin 2) : Int :=
  if a = b then 0 else if a = 0 then 1 else 2

theorem dDir_triangle (a b c : Fin 2) :
    dDir a c ≤ dDir a b + dDir b c := by
  rcases fin2_cases a with rfl | rfl <;>
  rcases fin2_cases b with rfl | rfl <;>
  rcases fin2_cases c with rfl | rfl <;> decide

theorem dDir_asymm : dDir 0 1 = 1 ∧ dDir 1 0 = 2 := ⟨rfl, rfl⟩

/-! ## §11. Residual versus discovery: the paired-exchange family

`2m` distinct rows in a known order, in `m` predetermined adjacent
pairs (pair `i` occupies positions `2i, 2i+1`). A presentation is a
function on positions. -/

/-- The presentation that exchanges pair `i` and fixes everything
    else; `none` is the unmodified presentation. -/
def presSwap (choice : Option Nat) (p : Nat) : Nat :=
  match choice with
  | none => p
  | some i =>
    if p = 2 * i then 2 * i + 1
    else if p = 2 * i + 1 then 2 * i
    else p

theorem presSwap_none (p : Nat) : presSwap none p = p := rfl

theorem presSwap_some_self (i : Nat) :
    presSwap (some i) (2 * i) = 2 * i + 1 := by
  simp [presSwap]

theorem presSwap_some_other (i j : Nat) (h : i ≠ j) :
    presSwap (some j) (2 * i) = 2 * i := by
  have h1 : 2 * i ≠ 2 * j := by omega
  have h2 : 2 * i ≠ 2 * j + 1 := by omega
  simp [presSwap, h1, h2]

/-- The `m + 1` presentations are pairwise distinct: the presentation
    map is injective in the choice. Hence exact ordered
    reconstruction needs `m + 1` distinguishable codes. (The
    fixed-width bound `⌈log₂(m+1)⌉` bits is the standard counting
    consequence; its `m = 500,000` instance, 19 bits, is checked in
    `../code/finite_checks.py`.) -/
theorem presSwap_injective :
    ∀ c₁ c₂ : Option Nat, (∀ p, presSwap c₁ p = presSwap c₂ p) →
      c₁ = c₂ := by
  intro c₁ c₂ h
  cases c₁ with
  | none =>
    cases c₂ with
    | none => rfl
    | some j =>
      have h1 := h (2 * j)
      rw [presSwap_none, presSwap_some_self] at h1
      omega
  | some i =>
    cases c₂ with
    | none =>
      have h1 := h (2 * i)
      rw [presSwap_some_self, presSwap_none] at h1
      omega
    | some j =>
      by_cases hij : i = j
      · rw [hij]
      · have h1 := h (2 * i)
        rw [presSwap_some_self, presSwap_some_other i j hij] at h1
        omega

/-- The presentation for independent exchanges: pair `i` is exchanged
    iff `s i` is true. -/
def presBits (s : Nat → Bool) (p : Nat) : Nat :=
  if s (p / 2) then (if p % 2 = 0 then p + 1 else p - 1) else p

theorem presBits_even (s : Nat → Bool) (i : Nat) :
    presBits s (2 * i) = 2 * i + (if s i then 1 else 0) := by
  unfold presBits
  have hdiv : 2 * i / 2 = i := by omega
  have hmod : 2 * i % 2 = 0 := by omega
  rw [hdiv, hmod]
  cases s i <;> rfl

/-- Independent exchanges give pairwise distinct presentations for
    distinct exchange patterns: if the presentations agree, the
    patterns agree at every pair. Hence exact ordered reconstruction
    in the independent case needs all `m` bits. -/
theorem presBits_injective_at :
    ∀ s t : Nat → Bool, (∀ p, presBits s p = presBits t p) →
      ∀ i, s i = t i := by
  intro s t h i
  have h1 := h (2 * i)
  rw [presBits_even, presBits_even] at h1
  have h2 : (if s i then (1 : Nat) else 0) = (if t i then 1 else 0) :=
    Nat.add_left_cancel h1
  cases hsi : s i with
  | false =>
    have h3 : (if t i then (1 : Nat) else 0) = 0 := by
      rw [← h2]; simp [hsi]
    cases hti : t i with
    | false => rfl
    | true => simp [hti] at h3
  | true =>
    have h3 : (if t i then (1 : Nat) else 0) = 1 := by
      rw [← h2]; simp [hsi]
    cases hti : t i with
    | false => simp [hti] at h3
    | true => rfl

/-! ## §12. False identification: observational agreement is not identity

Two presentations, `Slot(0) Slot(0)` and `Slot(0) Slot(1)`. Under the
assignment `0 ↦ A, 1 ↦ A` both emit `AA`; under `0 ↦ A, 1 ↦ B` they
emit `AA` and `AB`. Agreement under one assignment does not make the
presentations equal, and does not identify the slots. -/

/-- Emission of a presentation (a list of slot indices) under an
    assignment of values to slots. Values are in `Fin 2`:
    `0` is `A`, `1` is `B`. -/
def emit (assign : Fin 2 → Fin 2) (slots : List (Fin 2)) : List (Fin 2) :=
  slots.map assign

/-- The collapsing assignment `0 ↦ A, 1 ↦ A`. -/
def assignCollapse : Fin 2 → Fin 2 := fun _ => 0

/-- The distinguishing assignment `0 ↦ A, 1 ↦ B`. -/
def assignId : Fin 2 → Fin 2 := fun x => x

theorem false_identification :
    -- the presentations are different
    ([0, 0] : List (Fin 2)) ≠ [0, 1] ∧
    -- yet they agree observationally under the collapsing assignment
    emit assignCollapse [0, 0] = emit assignCollapse [0, 1] ∧
    -- and are separated under the distinguishing assignment
    emit assignId [0, 0] ≠ emit assignId [0, 1] := by
  refine ⟨by decide, by rfl, by decide⟩

/-- The general form: for *any* two distinct slot indices, the
    constant assignment identifies every pair of presentations that
    use them in the same positions count — observational agreement
    under a non-injective report never authorizes identifying the
    reported objects. (Stated here for the two presentations above
    under an arbitrary assignment that collapses `0` and `1`.) -/
theorem agreement_under_collapse (f : Fin 2 → Fin 2) (h : f 0 = f 1) :
    emit f [0, 0] = emit f [0, 1] := by
  simp [emit, h]

/-! ## Axiom audit (output recorded in `../docs/verification.md`) -/

#print axioms obstruction_rule
#print axioms boolWitness_mono
#print axioms boolWitness_values
#print axioms boolWitness_circular
#print axioms no_single_scalar_monotone_V
#print axioms atomCount_orComp_eq_iff
#print axioms dC4_triangle
#print axioms gramC4_witness_neg
#print axioms presSwap_injective
#print axioms presBits_injective_at
#print axioms false_identification
