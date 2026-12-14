import Std

namespace ComputationReview.TensorPlacement

/-- The four columns of one row, from least to most significant bit, over F₂. -/
abbrev Row := BitVec 4

inductive Cut where
  | ab_cd | ad_bc | ac_bd
  deriving DecidableEq

def cross (a b c d : Bool) : Bool := (a == c) && (b == d)

def entry (cut : Cut) (i j : Fin 4) : Bool :=
  let u := decide (2 ≤ i.val)
  let v := decide (i.val % 2 = 1)
  let x := decide (2 ≤ j.val)
  let y := decide (j.val % 2 = 1)
  match cut with
  | .ab_cd => cross u v x y
  | .ad_bc => cross u x y v
  | .ac_bd => cross u x v y

def rows (cut : Cut) : List Row := List.ofFn fun i : Fin 4 =>
  BitVec.ofNat 4 ((entry cut i 0).toNat + 2 * (entry cut i 1).toNat +
    4 * (entry cut i 2).toNat + 8 * (entry cut i 3).toNat)

/-- The sums a party can produce from a list of row factors using binary coefficients. -/
def span : List Row → List Row
  | [] => [0]
  | r :: rs => let ys := span rs; ys ++ ys.map (fun y => r ^^^ y)

/-- Each left coefficient is allowed to depend on the row; the right factors are shared. -/
def covers (target factors : List Row) : Prop := ∀ r ∈ target, r ∈ span factors

instance (target factors : List Row) : Decidable (covers target factors) :=
  inferInstanceAs (Decidable (∀ r ∈ target, r ∈ span factors))

def combine : List Row → List Bool → Option Row
  | [], [] => some 0
  | v :: vs, b :: bs => (combine vs bs).map fun x => if b then v ^^^ x else x
  | _, _ => none

theorem span_spec (vs : List Row) (r : Row) :
    r ∈ span vs ↔ ∃ bs, combine vs bs = some r := by
  induction vs generalizing r with
  | nil =>
    constructor
    · rintro (h : r ∈ [0])
      exact ⟨[], congrArg some (List.mem_singleton.mp h).symm⟩
    · rintro ⟨bs, h⟩
      cases bs <;> simpa [span, combine] using h.symm
  | cons v vs ih =>
    simp only [span, List.mem_append, List.mem_map]
    constructor
    · rintro (h | ⟨t, h, rfl⟩)
      · obtain ⟨bs, hk⟩ := (ih r).mp h
        exact ⟨false :: bs, by simp [combine, hk]⟩
      · obtain ⟨bs, hk⟩ := (ih t).mp h
        exact ⟨true :: bs, by simp [combine, hk]⟩
    · rintro ⟨bs, h⟩
      cases bs with
      | nil => simp [combine] at h
      | cons b bs =>
        cases e : combine vs bs with
        | none => simp [combine, e] at h
        | some t =>
          cases b with
          | false =>
            have eq : t = r := by simpa [combine, e] using h
            exact Or.inl (eq ▸ (ih t).mpr ⟨bs, e⟩)
          | true =>
            exact Or.inr ⟨t, (ih t).mpr ⟨bs, e⟩, by simpa [combine, e] using h⟩

theorem crossing_rows :
    rows .ab_cd = [1,2,4,8] ∧ rows .ad_bc = [1,4,2,8] ∧ rows .ac_bd = [9,0,0,9] := by decide

theorem along_wires : covers (rows .ac_bd) [9] ∧ ¬ covers (rows .ac_bd) [] := by decide

theorem four_factors : covers (rows .ab_cd) [1,2,4,8] ∧ covers (rows .ad_bc) [1,2,4,8] := by decide

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
private theorem missing_basis :
    ∀ a b c : Fin 16, ¬ covers [1,2,4,8] [BitVec.ofFin a, BitVec.ofFin b, BitVec.ofFin c] := by
  decide

theorem three_factors_fail (u v w : Row) :
    ¬ covers (rows .ab_cd) [u,v,w] ∧ ¬ covers (rows .ad_bc) [u,v,w] := by
  have bad := missing_basis u.toFin v.toFin w.toFin
  rw [crossing_rows.1, crossing_rows.2.1]
  exact ⟨bad, fun h => bad (fun r hr => h r (by simpa [or_left_comm, or_assoc, or_comm] using hr))⟩

/-- Padding a shorter factorization with a zero row preserves every available sum. -/
theorem span_pad (vs : List Row) (r : Row) : r ∈ span (0 :: vs) ↔ r ∈ span vs := by
  simp [span]


/-- The two rows of binary equality when its two input ports are held apart. -/
theorem one_wire_separate :
    covers [1,2] [1,2] ∧ ∀ r : Fin 16, ¬ covers [1,2] [BitVec.ofFin r] := by decide

/-- Grouping both ports into one row gives the entries 1,0,0,1. -/
theorem one_wire_together : covers [9] [9] ∧ ¬ covers [9] [] := by decide

def unitBits {n : Nat} : Option (Fin n → Bool) → List Bool
  | none => []
  | some w => List.ofFn w

theorem empty_unit_readout :
    (none : Option (Fin 0 → Bool)) ≠ some Fin.elim0 ∧
    unitBits (none : Option (Fin 0 → Bool)) = unitBits (some Fin.elim0) := by
  exact ⟨by simp, rfl⟩

def energy : List Nat → Nat
  | [] => 0
  | i :: is => (2*i+1) + energy is

theorem energy_sum (xs : List Nat) : energy xs = 2*xs.sum + xs.length := by
  induction xs with
  | nil => rfl
  | cons i is ih => simp only [energy, List.sum_cons, List.length_cons, ih]; omega

theorem paired_energy (xs ys : List Nat) (h : xs.length = ys.length) :
    energy xs + energy ys = 2 * (xs.sum + ys.sum + xs.length) := by
  rw [energy_sum, energy_sum, ← h]
  omega

theorem odd_cutoff (xs ys : List Nat) (h : xs.length = ys.length) (n : Nat) :
    energy xs + energy ys ≤ 2*n + 1 ↔ energy xs + energy ys ≤ 2*n := by
  rw [paired_energy xs ys h]
  omega

theorem residue_control :
    energy [0] + energy [1] = 2*(energy [0] + energy [0]) ∧
    energy [0] + energy [0] ≠ 2*(energy [0] + energy [0]) := by decide


/-- Integral coefficients, starting at degree zero. The empty list represents zero. -/
abbrev Poly := List Int

private def add : Poly → Poly → Poly
  | [], q => q
  | p, [] => p
  | a :: p, b :: q => (a+b) :: add p q

private def neg (p : Poly) : Poly := p.map (fun c => -c)

private def mul : Poly → Poly → Poly
  | [], _ => []
  | a :: p, q => add (q.map (a * ·)) (0 :: mul p q)

private def det : Nat → List (List Poly) → Poly
  | 0, _ => [1]
  | n+1, a =>
    ((a.headD []).zipIdx.map fun (p, j) =>
      let minor := a.tail.map (·.eraseIdx j)
      let term := mul p (det n minor)
      if j % 2 = 0 then term else neg term).foldr add []

/-- At energy four and size one a state is ({0},{1}) or ({1},{0}). -/
private def meixB (i j : Bool) : Poly :=
  if !j then [1] else if i then [1,0,-2] else [0,0,-1]

private def meixC (i j : Bool) : Poly :=
  if !j then [1] else if i then [-2,0,1] else [-1]

private def lam (i : Bool) : Poly := if i then [0,0,0,1] else [0,1]

private def eqLam (i j : Bool) : Poly := if i == j then lam i else []

private def abEntry (i j : Bool) : Poly := mul [-1,0,1] (mul (lam i) (meixB i j))

private def dcEntry (i j : Bool) : Poly := mul (lam j) (meixB j i)

/-- Specialization of the signed determinant in Paper.prop_identity for μ=ν=1.
The input words at c and d are swapped and the block order is a,d,c,b. -/
def coefficientPoly (a b c d : Bool) : Poly :=
  let ar := a
  let ac := !a
  let br := b
  let bc := !b
  let cr := !c
  let cc := c
  let dr := !d
  let dc := d
  det 4 [
    [[], meixC ar dc, eqLam ar cc, abEntry ar bc],
    [neg (meixC ac dr), [], dcEntry dr cc, neg (eqLam dr bc)],
    [neg (eqLam ac cr), neg (dcEntry dc cr), [], neg (mul [-1,0,1] (meixC cr bc))],
    [neg (abEntry ac br), eqLam dc br, mul [-1,0,1] (meixC cc br), []]]

def coeff (n : Nat) (a b c d : Bool) : Int := (coefficientPoly a b c d)[n]?.getD 0

def coefficientMatrix (n : Nat) : List (List Int) :=
  List.ofFn fun i : Fin 4 => List.ofFn fun j : Fin 4 =>
    coeff n (decide (2 ≤ i.val)) (decide (i.val % 2 = 1))
      (decide (2 ≤ j.val)) (decide (j.val % 2 = 1))

theorem degree_eight :
    coefficientMatrix 8 = [[10,-8,-8,4],[-8,10,14,-8],[-8,14,10,-8],[4,-8,-8,10]] := by decide

def integerDet (m : List (List Int)) : Int :=
  (det m.length (m.map fun row => row.map (fun a => [a]))).headD 0

theorem middle_minors :
    integerDet (coefficientMatrix 8) = -1920 ∧
    integerDet ((coefficientMatrix 8).tail.map List.tail) = -448 ∧
    ((coefficientMatrix 8).flatten.all (fun a => a % 2 == 0)) = true := by
  rw [degree_eight]
  decide

theorem sum_coefficients (a b c d : Bool) :
    ((List.range 17).map fun n => coeff n a b c d).sum = if cross a b c d then 1 else 0 := by
  cases a <;> cases b <;> cases c <;> cases d <;> decide

end ComputationReview.TensorPlacement
