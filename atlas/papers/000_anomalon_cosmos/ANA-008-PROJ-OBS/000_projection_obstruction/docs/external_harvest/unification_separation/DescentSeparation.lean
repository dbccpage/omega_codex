/-!
# Slice E — descent/separation fixtures (Lean core only, no Mathlib)

AuthorityEffect: None. This module does NOT reprove the canonical owners:
* set-level fiber/factorization: ANA-051 `ProjectionFidelity`
  (`fiberConstant_iff_factors`, `obstruction_excludes_decoder`);
* stable quotient / kernel: ANA-666 `One.Kernel` + `FutureKernel.Stable`.
It kernel-checks only the finite separation fixtures of `models.py`:
odd signed triangle, F2 Hodge overlap, Z-torsion, parity conjugation,
dynamics instability, CHSH arithmetic, rewrite non-confluence.
-/
namespace SliceE

/-- Gauge potentials on a triangle: signs (s01,s12,s20) in F2 are removable
iff some vertex potentials φ satisfy φu+φv = s on each edge (Bool xor). -/
def removableTri (s : Bool × Bool × Bool) : Prop :=
  ∃ φ : Bool × Bool × Bool,
    (φ.1 != φ.2.1) = s.1 ∧ (φ.2.1 != φ.2.2) = s.2.1 ∧ (φ.2.2 != φ.1) = s.2.2

theorem even_triangle_removable : removableTri (true, true, false) :=
  ⟨(false, true, false), by decide⟩

theorem odd_triangle_not_removable : ¬ removableTri (true, false, false) := by
  rintro ⟨⟨a, b, c⟩, h1, h2, h3⟩
  cases a <;> cases b <;> cases c <;> simp_all

theorem odd_triangle_111_not_removable : ¬ removableTri (true, true, true) := by
  rintro ⟨⟨a, b, c⟩, h1, h2, h3⟩
  cases a <;> cases b <;> cases c <;> simp_all

/-- Z-torsion Hodge fixture: d0 = (2 : Int → Int). 1 is not exact over Z,
2 is exact, and 1 = 2 * (1/2) over Rat. Harmonic ker(δ=[2]) is trivial,
so the torsion class has no harmonic representative. -/
theorem torsion_not_exact : ¬ ∃ x : Int, 2 * x = 1 := by omega
theorem torsion_double_exact : ∃ x : Int, 2 * x = 2 := ⟨1, by decide⟩
theorem torsion_exact_over_rat : ∃ x : Rat, 2 * x = 1 := ⟨1/2, by decide +kernel⟩
theorem torsion_harmonic_trivial : ∀ x : Int, 2 * x = 0 → x = 0 := by omega

/-- F2 Hodge overlap: C1 = Bool×Bool, exact = coexact = harmonic = {(0,0),(1,1)}
for d0 = [1;1], d1 = [1,1] (d1∘d0 = 2 = 0 in F2, ≠ 0 over Z).
Hence no Hodge direct sum over F2. -/
def exactF2 (v : Bool × Bool) : Prop := ∃ x : Bool, v = (x, x)
def coexactF2 (v : Bool × Bool) : Prop := ∃ y : Bool, v = (y, y)
def harmonicF2 (v : Bool × Bool) : Prop := (v.1 != v.2) = false
theorem f2_exact_eq_coexact : ∀ v, exactF2 v ↔ coexactF2 v := fun _ => Iff.rfl
theorem f2_exact_eq_harmonic : ∀ v, exactF2 v ↔ harmonicF2 v := by
  rintro ⟨a, b⟩; cases a <;> cases b <;> simp [exactF2, harmonicF2]
theorem f2_overlap_nonzero : exactF2 (true, true) ∧ coexactF2 (true, true)
    ∧ harmonicF2 (true, true) := ⟨⟨true, rfl⟩, ⟨true, rfl⟩, rfl⟩

/-- Majorana parity fixture: P = diag(1,-1), γ = offdiag(1,1) as
(a,b,c,d) = [[a,b],[c,d]] over Int. PγP = -γ, tr γ = 0, γ² = I. -/
abbrev Mat2 := Int × Int × Int × Int
def mul2 (A B : Mat2) : Mat2 :=
  (A.1*B.1 + A.2.1*B.2.2.1, A.1*B.2.1 + A.2.1*B.2.2.2,
   A.2.2.1*B.1 + A.2.2.2*B.2.2.1, A.2.2.1*B.2.1 + A.2.2.2*B.2.2.2)
def parityP : Mat2 := (1, 0, 0, -1)
def gamma : Mat2 := (0, 1, 1, 0)
theorem parity_flips_gamma : mul2 (mul2 parityP gamma) parityP = (0, -1, -1, 0) := by decide
theorem gamma_trace_zero : gamma.1 + gamma.2.2.2 = 0 := by decide
theorem gamma_sq : mul2 gamma gamma = (1, 0, 0, 1) := by decide

/-- Dynamics instability fixture: q merges 0,1 with equal labels, but the
step separates their q-classes. Present-label factorization holds;
stable-quotient descent fails. (Owner of `Stable`: ANA-666 FutureKernel.) -/
def q3 : Nat → Nat := fun x => if x = 2 then 1 else 0
def step3 : Nat → Nat := fun x => if x = 1 then 1 else 2
theorem label_factors : q3 0 = q3 1 := by decide
theorem step_separates : q3 (step3 0) ≠ q3 (step3 1) := by decide

/-- CHSH arithmetic fixture: PR-box value 4 exceeds the classical bound 2.
The signed-measure existence / positivity obstruction is in models.py. -/
theorem chsh_pr : (1 + 1 + 1 - (-1) : Int) = 4 ∧ (2 : Int) < 4 := by decide

/-- Rewrite fixtures: terminating non-confluent (a→b, a→c, b≠c both normal)
and confluent non-terminating (a→a). Quotient factorization does not
supply a canonical normal form. -/
inductive Sym | a | b | c deriving DecidableEq
def stepNC : Sym → List Sym
  | .a => [.b, .c] | .b => [] | .c => []
theorem nonconfluent : stepNC .a = [.b, .c] ∧ stepNC .b = [] ∧ stepNC .c = []
    ∧ Sym.b ≠ Sym.c := by decide
def stepNT : Sym → Sym := fun _ => .a
theorem nonterminating : ∀ n : Nat, Nat.rec (motive := fun _ => Sym) .a
    (fun _ s => stepNT s) n = .a := by
  intro n; induction n with
  | zero => rfl
  | succ _ ih => simp [stepNT]

end SliceE
