/-!
# Acquisition of queries and of capabilities

Keys C10-095 (FL275), C10-132 (FL323), C14-035.  Core Lean only.
`Classical` choice is used in `zero_set_iff_rectangle` (deciding membership in an arbitrary
relation) and in `parity_invisible`; see the printed axiom lists.
-/

namespace Recovered.Acquisition

/-! ## C10-095 (FL275): the value of queries is not submodular

Vectors are in `F₂²`; the target is `span {e₁}`, the queries are `a = e₁ + e₂` and `b = e₂`. -/

def add (u v : Bool × Bool) : Bool × Bool := (u.1 ^^ v.1, u.2 ^^ v.2)

/-- All finite sums of members of `S`: the span over `F₂`. -/
def span : List (Bool × Bool) → List (Bool × Bool)
  | [] => [(false, false)]
  | v :: S => span S ++ (span S).map (add v)

def e₁ : Bool × Bool := (true, false)
def a : Bool × Bool := (true, true)
def b : Bool × Bool := (false, true)

/-- Dimension of `span {e₁} ∩ span S`, which is `1` or `0`. -/
def cover (S : List (Bool × Bool)) : Nat := if e₁ ∈ span S then 1 else 0

/-- Each query alone gains nothing and the pair gains one, so the submodular inequality
`f {a} + f {b} ≥ f {a, b} + f ∅` fails.  Every single-query step from `∅` has zero gain. -/
theorem cover_not_submodular :
    cover [] = 0 ∧ cover [a] = 0 ∧ cover [b] = 0 ∧ cover [a, b] = 1 ∧
      ¬ (cover [a, b] + cover [] ≤ cover [a] + cover [b]) := by decide

/-! ## C14-035: order-`k` interaction is invisible to queries of order below `k` -/

section Order

variable {n : Nat}

/-- Size of a subset of `Fin n`. -/
def size (S : Fin n → Bool) : Nat := (List.finRange n).countP S

/-- The pure interaction of the set `U`: value `1` exactly on supersets of `U`. -/
def unanimity (U S : Fin n → Bool) : Nat := if ∀ i, U i = true → S i = true then 1 else 0

/-- An adaptive procedure all of whose queries have size below `k`. -/
inductive Proc (n k : Nat) where
  | answer (out : Nat)
  | query (S : Fin n → Bool) (low : size S < k) (next : Nat → Proc n k)

def Proc.run {k : Nat} (v : (Fin n → Bool) → Nat) : Proc n k → Nat
  | .answer out => out
  | .query S _ next => (next (v S)).run v

theorem run_eq_of_agree {k : Nat} (v w : (Fin n → Bool) → Nat)
    (h : ∀ S, size S < k → v S = w S) (P : Proc n k) : P.run v = P.run w := by
  induction P with
  | answer out => rfl
  | query S low next ih => simp only [Proc.run, h S low]; exact ih _

theorem unanimity_low (U S : Fin n → Bool) (h : size S < size U) : unanimity U S = 0 := by
  unfold unanimity
  rw [ite_eq_right]
  intro hsub
  have : size U ≤ size S := List.countP_mono_left (fun i _ hi => hsub i hi)
  omega

/-- The zero function and the interaction of a `k`-element set differ at that set, yet every
adaptive procedure querying only sets of size below `k` returns the same answer on both. -/
theorem interaction_invisible (U : Fin n → Bool) :
    (∀ P : Proc n (size U), P.run (fun _ => 0) = P.run (unanimity U)) ∧
      unanimity U U = 1 := by
  refine ⟨fun P => run_eq_of_agree _ _ (fun S hS => (unanimity_low U S hS).symm) P, ?_⟩
  simp [unanimity]

end Order

/-! ### The observational form: parity of `k` bits -/

def parity : List Bool → Bool
  | [] => false
  | x :: xs => x ^^ parity xs

def flip : Nat → List Bool → List Bool
  | _, [] => []
  | 0, x :: xs => (!x) :: xs
  | j + 1, x :: xs => x :: flip j xs

theorem flip_length (j : Nat) (x : List Bool) : (flip j x).length = x.length := by
  induction x generalizing j with
  | nil => cases j <;> rfl
  | cons y x ih => cases j <;> simp [flip, ih]

theorem parity_flip (j : Nat) (x : List Bool) (h : j < x.length) :
    parity (flip j x) = !parity x := by
  induction x generalizing j with
  | nil => simp at h
  | cons y x ih =>
    cases j with
    | zero => simp [flip, parity]
    | succ j =>
      simp only [flip, parity, ih j (by simpa using h), Bool.xor_not]

theorem flip_other (i j : Nat) (x : List Bool) (h : i ≠ j) : (flip j x)[i]? = x[i]? := by
  induction x generalizing i j with
  | nil => cases j <;> rfl
  | cons y x ih =>
    cases j with
    | zero => cases i with
      | zero => exact absurd rfl h
      | succ i => simp [flip]
    | succ j => cases i with
      | zero => simp [flip]
      | succ i => simp only [flip, List.getElem?_cons_succ]; exact ih i j (by omega)

theorem length_le_of_nodup_subset (l s : List Nat) (hl : l.Nodup) (h : ∀ x ∈ l, x ∈ s) :
    l.length ≤ s.length := by
  induction l generalizing s with
  | nil => simp
  | cons y l ih =>
    have hy : y ∈ s := h y (by simp)
    rw [List.nodup_cons] at hl
    have := ih (s.erase y) hl.2 (fun x hx => by
      have hne : x ≠ y := fun e => hl.1 (e ▸ hx)
      exact (List.mem_erase_of_ne hne).mpr (h x (by simp [hx])))
    have hlen := List.length_erase_of_mem hy
    have := List.length_pos_of_mem hy
    simp only [List.length_cons]; omega

/-- Reading fewer than `k` positions of a `k`-bit word never determines its parity. -/
theorem parity_invisible (k : Nat) (S : List Nat) (hS : S.length < k) (x : List Bool)
    (hx : x.length = k) :
    ∃ y : List Bool, y.length = k ∧ (∀ i ∈ S, y[i]? = x[i]?) ∧ parity y ≠ parity x := by
  have : ∃ j, j < k ∧ j ∉ S := by
    apply Classical.byContradiction
    intro h
    have := length_le_of_nodup_subset (List.range k) S List.nodup_range (fun j hj => by
      apply Classical.byContradiction
      intro hjS
      exact h ⟨j, List.mem_range.mp hj, hjS⟩)
    simp at this; omega
  obtain ⟨j, hj, hjS⟩ := this
  refine ⟨flip j x, by rw [flip_length, hx], fun i hi => flip_other i j x ?_, ?_⟩
  · exact fun e => hjS (e ▸ hi)
  · rw [parity_flip j x (by omega)]; cases parity x <;> simp

/-! ## C10-132 (FL323): complete information does not give construction -/

/-- A relation is the zero set of a nonnegative additively separable energy iff it is closed
under recombination of coordinates (a rectangle).  Uses `Classical` choice in the converse. -/
theorem zero_set_iff_rectangle {X Y : Type} (D : X → Y → Prop) :
    (∃ f : X → Int, ∃ g : Y → Int, (∀ x y, 0 ≤ f x + g y) ∧ ∀ x y, D x y ↔ f x + g y = 0) ↔
      ∀ x y x' y', D x y → D x' y' → D x y' := by
  constructor
  · intro ⟨f, g, pos, zero⟩ x y x' y' h h'
    rw [zero] at h h' ⊢
    have := pos x y'
    have := pos x' y
    omega
  · intro rect
    classical
    refine ⟨fun x => if ∃ y, D x y then 0 else 1, fun y => if ∃ x, D x y then 0 else 1,
      fun x y => by dsimp only; split <;> split <;> omega, fun x y => ?_⟩
    dsimp only
    constructor
    · intro h
      rw [ite_eq_left (show ∃ y, D x y from ⟨y, h⟩), ite_eq_left (show ∃ x, D x y from ⟨x, h⟩)]
      rfl
    · intro h
      split at h <;> split at h <;> try omega
      rename_i hx hy
      obtain ⟨y', hy'⟩ := hx
      obtain ⟨x', hx'⟩ := hy
      exact rect x y' x' y hy' hx'

/-- The two coordinate observations lose no information, yet equality of two bits is not the
zero set of any nonnegative `f x + g y`; one joint term does it. -/
theorem information_not_construction :
    (∀ p q : Bool × Bool, p.1 = q.1 → p.2 = q.2 → p = q) ∧
      (¬ ∃ f g : Bool → Int,
        (∀ x y, 0 ≤ f x + g y) ∧ ∀ x y, x = y ↔ f x + g y = 0) ∧
      (∃ h : Bool → Bool → Int, (∀ x y, 0 ≤ h x y) ∧ ∀ x y, x = y ↔ h x y = 0) := by
  refine ⟨fun p q h1 h2 => Prod.ext h1 h2, fun h => ?_, ?_⟩
  · have := (zero_set_iff_rectangle (fun x y : Bool => x = y)).mp h false false true true rfl rfl
    exact Bool.noConfusion this
  · exact ⟨fun x y => if x = y then 0 else 1, by decide, by decide⟩

/-- Nonnegativity is needed: without it equality *is* the zero set of a separable function. -/
theorem separable_equality_without_positivity :
    ∃ f g : Bool → Int, ∀ x y, x = y ↔ f x + g y = 0 :=
  ⟨fun x => if x then 1 else 0, fun y => if y then -1 else 0, by decide⟩

end Recovered.Acquisition

#print axioms Recovered.Acquisition.cover_not_submodular
#print axioms Recovered.Acquisition.run_eq_of_agree
#print axioms Recovered.Acquisition.unanimity_low
#print axioms Recovered.Acquisition.interaction_invisible
#print axioms Recovered.Acquisition.flip_length
#print axioms Recovered.Acquisition.parity_flip
#print axioms Recovered.Acquisition.flip_other
#print axioms Recovered.Acquisition.length_le_of_nodup_subset
#print axioms Recovered.Acquisition.parity_invisible
#print axioms Recovered.Acquisition.zero_set_iff_rectangle
#print axioms Recovered.Acquisition.information_not_construction
#print axioms Recovered.Acquisition.separable_equality_without_positivity
