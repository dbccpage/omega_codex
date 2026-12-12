import Aleph.«0.0.2.1.0.PrimitiveDifference»

/-!
# Boole from a primitive difference

Source: new derivation on the two-slot carrier of DER-01 (omega_codex `lean4/PrimitiveDifference.lean`:
`counterpart`, `counterpart_involution`, `counterpart_ne`, `difference = Bool.xor`) for the route of
`atlas/090_computation_complexity_pvnp/from_first_mark_to_quantum_computing.md` at omega_codex main
416cd75994001b7f4e0c30de1b728c6dbdd88215: section 1 supplies the two separated marks, section 5
the reversible embedding. The atlas has no Boole, Shannon-expansion or NAND material; those parts
are new here, and there is no legacy Lean for this slice. The difference formulas of section 2 are
built from DER-01's `difference` itself.

Layer: formal distinction (the two-slot carrier and its difference) and structural
obstruction (what the difference alone cannot express).

Admissions, by name:
* `two_slot_carrier`: a type `α` with a fixed-point-free involution `c` and a point `a`
  such that every element is `a` or `c a` (the two-slot reading of DER-01).
* `admitted_conjunction`: a binary operation beyond the difference (here NAND) is
  declared; the module shows that the difference alone does not supply it.
These admissions are named readings of the hypotheses and the `NandForm` constructor, not Lean
axioms.

Core Lean 4 only.
-/

namespace OmegaCodex.Computation.BooleFromDifference

/-! ## 1. Any two-slot carrier with its counterpart is Bool with `not` -/

/-- Reading of a two-slot carrier into `Bool`: `a` is `false`, `c a` is `true`. -/
def toBool {α : Type} [DecidableEq α] (a : α) (x : α) : Bool := decide (x ≠ a)

def ofBool {α : Type} (a : α) (c : α → α) : Bool → α
  | false => a
  | true => c a

theorem toBool_ofBool {α : Type} [DecidableEq α] (a : α) (c : α → α)
    (hfix : ∀ x, c x ≠ x) (b : Bool) : toBool a (ofBool a c b) = b := by
  cases b
  · simp [toBool, ofBool]
  · simp [toBool, ofBool, hfix a]

theorem ofBool_toBool {α : Type} [DecidableEq α] (a : α) (c : α → α)
    (htwo : ∀ x, x = a ∨ x = c a) (x : α) : ofBool a c (toBool a x) = x := by
  by_cases hx : x = a
  · subst hx; simp [toBool, ofBool]
  · have h : x = c a := (htwo x).resolve_left hx
    have hb : toBool a x = true := by simp [toBool, hx]
    rw [hb]; exact h.symm

/-- The counterpart involution is carried to `not`. -/
theorem toBool_counterpart {α : Type} [DecidableEq α] (a : α) (c : α → α)
    (hfix : ∀ x, c x ≠ x) (htwo : ∀ x, x = a ∨ x = c a)
    (x : α) : toBool a (c x) = !(toBool a x) := by
  rcases htwo x with h | h
  · subst h; simp [toBool, hfix x]
  · subst h
    have : c (c a) = a := by
      rcases htwo (c (c a)) with h | h
      · exact h
      · exact absurd h (hfix (c a))
    simp [toBool, this, hfix a]

/-- Without the two-slot condition the reading fails: on `Nat` with `c n = n + 1`
(fixed-point free) the reading of `c 1 = 2` is not the negation of the reading of `1`. -/
theorem toBool_counterpart_needs_two_slot :
    toBool (0 : Nat) ((fun n => n + 1) 1) ≠ !(toBool (0 : Nat) 1) := by decide

/-- DER-01's two-slot carrier meets the hypotheses of section 1 with `a = false`. -/
theorem primitive_difference_two_slot :
    (∀ x, OmegaCodex.PrimitiveDifference.counterpart (OmegaCodex.PrimitiveDifference.counterpart x) = x) ∧
    (∀ x, OmegaCodex.PrimitiveDifference.counterpart x ≠ x) ∧
    (∀ x, x = false ∨ x = OmegaCodex.PrimitiveDifference.counterpart false) := by
  refine ⟨OmegaCodex.PrimitiveDifference.counterpart_involution,
    OmegaCodex.PrimitiveDifference.counterpart_ne, fun x => ?_⟩
  cases x
  · exact Or.inl rfl
  · exact Or.inr rfl

/-- Boole's laws on the two-slot carrier, checked over all cases: commutativity, associativity,
distributivity both ways, complement, De Morgan, absorption and idempotence. -/
theorem boole_laws : ∀ a b c : Bool,
    (a && b) = (b && a) ∧ (a || b) = (b || a) ∧
    ((a && b) && c) = (a && (b && c)) ∧ ((a || b) || c) = (a || (b || c)) ∧
    (a && (b || c)) = ((a && b) || (a && c)) ∧ (a || (b && c)) = ((a || b) && (a || c)) ∧
    (a && !a) = false ∧ (a || !a) = true ∧
    (!(a && b)) = (!a || !b) ∧ (!(a || b)) = (!a && !b) ∧
    (a && (a || b)) = a ∧ (a || (a && b)) = a ∧ (a && a) = a ∧ (a || a) = a := by
  decide

/-! ## 2. The difference alone generates only affine functions -/

/-- Formulas built from the difference (`xor`), constants and variables. -/
inductive XorForm (n : Nat) : Type where
  | const : Bool → XorForm n
  | var : Fin n → XorForm n
  | xor : XorForm n → XorForm n → XorForm n

def XorForm.eval {n : Nat} : XorForm n → (Fin n → Bool) → Bool
  | .const b, _ => b
  | .var i, x => x i
  | .xor p q, x => OmegaCodex.PrimitiveDifference.difference (p.eval x) (q.eval x)

/-- Pointwise xor of three inputs. -/
def xor3 {n : Nat} (x y z : Fin n → Bool) : Fin n → Bool :=
  fun i => Bool.xor (Bool.xor (x i) (y i)) (z i)

/-- Affine law: `f (x ⊕ y ⊕ z) = f x ⊕ f y ⊕ f z`. -/
def Affine {n : Nat} (f : (Fin n → Bool) → Bool) : Prop :=
  ∀ x y z, f (xor3 x y z) = Bool.xor (Bool.xor (f x) (f y)) (f z)

theorem xorForm_affine {n : Nat} (p : XorForm n) : Affine p.eval := by
  induction p with
  | const b => intro x y z; cases b <;> rfl
  | var i => intro x y z; rfl
  | xor p q ihp ihq =>
    intro x y z
    simp only [XorForm.eval]
    rw [ihp x y z, ihq x y z]
    cases p.eval x <;> cases p.eval y <;> cases p.eval z <;>
      cases q.eval x <;> cases q.eval y <;> cases q.eval z <;> rfl

/-- Conjunction of the two inputs of a two-input function. -/
def andFn : (Fin 2 → Bool) → Bool := fun x => x 0 && x 1

theorem andFn_not_affine : ¬ Affine andFn := by
  intro h
  have := h (fun i => if i = 0 then true else false) (fun i => if i = 0 then false else true)
    (fun _ => false)
  revert this; decide

/-- The difference, constants and variables do not express conjunction. -/
theorem and_not_xor_expressible : ¬ ∃ p : XorForm 2, ∀ x, p.eval x = andFn x := by
  rintro ⟨p, hp⟩
  apply andFn_not_affine
  intro x y z
  rw [← hp, ← hp, ← hp, ← hp]
  exact xorForm_affine p x y z

/-! ## 3. Monotone formulas do not express negation -/

inductive MonoForm (n : Nat) : Type where
  | const : Bool → MonoForm n
  | var : Fin n → MonoForm n
  | and : MonoForm n → MonoForm n → MonoForm n
  | or : MonoForm n → MonoForm n → MonoForm n

def MonoForm.eval {n : Nat} : MonoForm n → (Fin n → Bool) → Bool
  | .const b, _ => b
  | .var i, x => x i
  | .and p q, x => p.eval x && q.eval x
  | .or p q, x => p.eval x || q.eval x

def LeB (a b : Bool) : Prop := a = true → b = true

theorem monoForm_monotone {n : Nat} (p : MonoForm n) (x y : Fin n → Bool)
    (hxy : ∀ i, LeB (x i) (y i)) : LeB (p.eval x) (p.eval y) := by
  induction p with
  | const b => intro h; exact h
  | var i => exact hxy i
  | and p q ihp ihq =>
    intro h
    simp only [MonoForm.eval, Bool.and_eq_true] at h ⊢
    exact ⟨ihp h.1, ihq h.2⟩
  | or p q ihp ihq =>
    intro h
    simp only [MonoForm.eval, Bool.or_eq_true] at h ⊢
    rcases h with h | h
    · exact Or.inl (ihp h)
    · exact Or.inr (ihq h)

theorem not_monotone_expressible :
    ¬ ∃ p : MonoForm 1, ∀ x, p.eval x = !(x 0) := by
  rintro ⟨p, hp⟩
  have h := monoForm_monotone p (fun _ => false) (fun _ => true) (fun _ _ => rfl)
  rw [hp, hp] at h
  exact absurd (h rfl) (by decide)

/-! ## 4. Shannon expansion and NAND completeness -/

/-- NAND formulas with a constant leaf. -/
inductive NandForm (n : Nat) : Type where
  | tru : NandForm n
  | var : Fin n → NandForm n
  | nand : NandForm n → NandForm n → NandForm n

def NandForm.eval {n : Nat} : NandForm n → (Fin n → Bool) → Bool
  | .tru, _ => true
  | .var i, x => x i
  | .nand p q, x => !(p.eval x && q.eval x)

def NandForm.size {n : Nat} : NandForm n → Nat
  | .tru => 1
  | .var _ => 1
  | .nand p q => p.size + q.size + 1

/-- Prepend one input value: `cons b x` reads `b` at index 0 and `x j` at `j+1`. -/
def cons {n : Nat} (b : Bool) (x : Fin n → Bool) : Fin (n + 1) → Bool :=
  fun i => if h : i.val = 0 then b else x ⟨i.val - 1, by omega⟩

theorem cons_zero {n : Nat} (b : Bool) (x : Fin n → Bool) : cons b x 0 = b := rfl

theorem cons_succ {n : Nat} (b : Bool) (x : Fin n → Bool) (j : Fin n) :
    cons b x j.succ = x j := by
  simp [cons, Fin.succ]

theorem cons_eta {n : Nat} (x : Fin (n + 1) → Bool) : cons (x 0) (fun i => x i.succ) = x := by
  funext i
  by_cases h : i.val = 0
  · have : i = 0 := Fin.ext h
    subst this; rfl
  · simp only [cons, h, dite_false]
    congr 1
    apply Fin.ext
    simp [Fin.succ]
    omega

/-- Weakening along `Fin.succ`: a formula in `n` variables read in `n+1` variables. -/
def NandForm.lift {n : Nat} : NandForm n → NandForm (n + 1)
  | .tru => .tru
  | .var i => .var i.succ
  | .nand p q => .nand p.lift q.lift

theorem NandForm.eval_lift {n : Nat} (p : NandForm n) (x : Fin (n + 1) → Bool) :
    p.lift.eval x = p.eval (fun i => x i.succ) := by
  induction p with
  | tru => rfl
  | var i => rfl
  | nand p q ihp ihq => simp [NandForm.lift, NandForm.eval, ihp, ihq]

theorem NandForm.size_lift {n : Nat} (p : NandForm n) : p.lift.size = p.size := by
  induction p with
  | tru => rfl
  | var i => rfl
  | nand p q ihp ihq => simp [NandForm.lift, NandForm.size, ihp, ihq]

/-- Shannon's selector: `mux s a b` is `a` when `s` holds and `b` otherwise,
written with NAND only: `nand (nand s a) (nand (nand s s) b)`. -/
def mux {n : Nat} (s a b : NandForm n) : NandForm n :=
  .nand (.nand s a) (.nand (.nand s s) b)

theorem eval_mux {n : Nat} (s a b : NandForm n) (x : Fin n → Bool) :
    (mux s a b).eval x = (if s.eval x then a.eval x else b.eval x) := by
  simp only [mux, NandForm.eval]
  cases s.eval x <;> cases a.eval x <;> cases b.eval x <;> rfl

/-- Shannon expansion on the first variable. -/
theorem shannon_expansion {n : Nat} (f : (Fin (n + 1) → Bool) → Bool)
    (x : Fin (n + 1) → Bool) :
    f x = ((x 0 && f (cons true (fun i => x i.succ))) ||
      (!(x 0) && f (cons false (fun i => x i.succ)))) := by
  have hx : x = cons (x 0) (fun i => x i.succ) := (cons_eta x).symm
  cases h0 : x 0
  · simp only [Bool.false_and, Bool.not_false, Bool.true_and, Bool.false_or]
    conv => lhs; rw [hx, h0]
  · simp only [Bool.true_and, Bool.not_true, Bool.false_and, Bool.or_false]
    conv => lhs; rw [hx, h0]

theorem ite_bool_select (w u v : Bool) :
    (if w = true then u else v) = (w && u || !w && v) := by
  cases w <;> cases u <;> cases v <;> rfl

/-- The constant `false` as a NAND formula. -/
def fls {n : Nat} : NandForm n := .nand .tru .tru

/-- The size budget of the construction: `B 0 = 3`, `B (n+1) = 2 B n + 7`. -/
def budget : Nat → Nat
  | 0 => 3
  | n + 1 => 2 * budget n + 7

/-- Every Boolean function of `n` inputs has a NAND formula of size at most `budget n`. -/
theorem nand_complete : ∀ (n : Nat) (f : (Fin n → Bool) → Bool),
    ∃ p : NandForm n, (∀ x, p.eval x = f x) ∧ p.size ≤ budget n
  | 0, f => by
    cases hf : f (fun i => i.elim0)
    · refine ⟨fls, fun x => ?_, by decide⟩
      have : x = (fun i => i.elim0) := funext (fun i => i.elim0)
      subst this; simp [fls, NandForm.eval, hf]
    · refine ⟨.tru, fun x => ?_, by decide⟩
      have : x = (fun i => i.elim0) := funext (fun i => i.elim0)
      subst this; simp [NandForm.eval, hf]
  | n + 1, f => by
    obtain ⟨p1, hp1, hs1⟩ := nand_complete n (fun y => f (cons true y))
    obtain ⟨p0, hp0, hs0⟩ := nand_complete n (fun y => f (cons false y))
    refine ⟨mux (.var 0) p1.lift p0.lift, fun x => ?_, ?_⟩
    · rw [eval_mux, NandForm.eval_lift, NandForm.eval_lift, hp1, hp0, shannon_expansion f x]
      simp only [NandForm.eval]
      generalize f (cons true fun i => x i.succ) = u
      generalize f (cons false fun i => x i.succ) = v
      exact ite_bool_select (x 0) u v
    · simp only [mux, NandForm.size, NandForm.size_lift, budget]
      omega

theorem budget_closed (n : Nat) : budget n = 10 * 2 ^ n - 7 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [budget, ih, Nat.pow_succ]
    have : 1 ≤ 2 ^ n := Nat.one_le_two_pow
    omega

/-! ## 5. The reversible embedding -/

/-- `(x, y) ↦ (x, y xor f x)`. -/
def revEmbed {α : Type} (f : α → Bool) (p : α × Bool) : α × Bool :=
  (p.1, Bool.xor p.2 (f p.1))

theorem revEmbed_involutive {α : Type} (f : α → Bool) (p : α × Bool) :
    revEmbed f (revEmbed f p) = p := by
  obtain ⟨x, y⟩ := p
  simp only [revEmbed]
  cases y <;> cases f x <;> rfl

theorem revEmbed_injective {α : Type} (f : α → Bool) {p q : α × Bool}
    (h : revEmbed f p = revEmbed f q) : p = q := by
  rw [← revEmbed_involutive f p, ← revEmbed_involutive f q, h]

theorem revEmbed_reads_f {α : Type} (f : α → Bool) (x : α) :
    (revEmbed f (x, false)).2 = f x := by
  simp [revEmbed]

end OmegaCodex.Computation.BooleFromDifference
