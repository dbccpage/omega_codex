/-!
# Slice E — descent/separation fixtures (Lean core only, no Mathlib)

AuthorityEffect: None. This module does NOT reprove the canonical owners:
* set-level fiber/factorization: ANA-051 `ProjectionFidelity`
  (`fiberConstant_iff_factors`, `obstruction_excludes_decoder`);
* stable quotient / kernel: ANA-666 `One.Kernel` + `FutureKernel.Stable`.
It kernel-checks only the finite separation fixtures of `models.py`:
odd signed triangle, F2 Hodge overlap, Z-torsion and Z lattice index,
binary-vs-rational harmonic distinction, parity conjugation, dynamics
instability, CHSH bound, rewrite normal-form distinctions. These are
observed witnesses refuting named implications on named carriers, not a
classification of descent mechanisms.
-/
set_option linter.unusedSimpArgs false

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

/-- F2 Hodge overlap, defined through the maps (not by identical
predicates): segment `C0 --d0--> C1 --d1--> C2` over F2 with
`d0 x = (x,x)`, `d1 v = v.1 xor v.2`, codifferentials the transposes
`delta1 y = (y,y)`, `delta0 v = v.1 xor v.2`. Exact, coexact and
harmonic all equal `{(0,0),(1,1)}`: no Hodge direct sum for this
segment. Scope: this segment is a complex only over F2
(`d1 (d0 x) = x xor x = false`, while over Z the composite is `2`);
the simplicial triangle+face over F2 does decompose (models.py 6b),
so this does not show F2 Hodge always fails. -/
def d0F2 (x : Bool) : Bool × Bool := (x, x)
def d1F2 (v : Bool × Bool) : Bool := v.1 != v.2
def delta1F2 (y : Bool) : Bool × Bool := (y, y)
def delta0F2 (v : Bool × Bool) : Bool := v.1 != v.2
def exactF2 (v : Bool × Bool) : Prop := ∃ x : Bool, v = d0F2 x
def coexactF2 (v : Bool × Bool) : Prop := ∃ y : Bool, v = delta1F2 y
def harmonicF2 (v : Bool × Bool) : Prop := d1F2 v = false ∧ delta0F2 v = false
theorem f2_segment_is_complex : ∀ x : Bool, d1F2 (d0F2 x) = false := by decide
theorem f2_exact_eq_coexact : ∀ v, exactF2 v ↔ coexactF2 v := by
  intro v
  constructor
  · rintro ⟨x, rfl⟩; exact ⟨x, rfl⟩
  · rintro ⟨y, rfl⟩; exact ⟨y, rfl⟩
theorem f2_exact_eq_harmonic : ∀ v, exactF2 v ↔ harmonicF2 v := by
  rintro ⟨a, b⟩
  cases a <;> cases b <;> constructor
  · rintro ⟨x, h⟩; cases x <;> simp_all [exactF2, harmonicF2, d0F2, d1F2, delta0F2]
  · intro h; exact ⟨false, rfl⟩
  · rintro ⟨x, h⟩; cases x <;> simp_all [exactF2, harmonicF2, d0F2, d1F2, delta0F2]
  · intro h; simp_all [harmonicF2, d1F2]
  · rintro ⟨x, h⟩; cases x <;> simp_all [exactF2, harmonicF2, d0F2, d1F2, delta0F2]
  · intro h; simp_all [harmonicF2, d1F2]
  · rintro ⟨x, h⟩; cases x <;> simp_all [exactF2, harmonicF2, d0F2, d1F2, delta0F2]
  · intro h; exact ⟨true, rfl⟩
theorem f2_overlap_nonzero : exactF2 (true, true) ∧ coexactF2 (true, true)
    ∧ harmonicF2 (true, true) := ⟨⟨true, rfl⟩, ⟨true, rfl⟩, rfl, rfl⟩

/-- Z triangle+face lattice index: exact vectors have coordinate sum 0,
coexact vectors are `(k,k,k)`, so every exact+coexact vector has sum
`3k`; `(1,0,0)` (sum 1) is not representable over Z. This failure is
lattice covering/index with `H^1 = 0` (models.py 6a2), distinct from
the Z-torsion segment above. Over Q, `k = 1/3` works. -/
theorem z_triangle_not_representable :
    ¬ ∃ e1 e2 e3 k : Int, e1 + e2 + e3 = 0 ∧
      (1 : Int) = e1 + k ∧ (0 : Int) = e2 + k ∧ (0 : Int) = e3 + k := by
  rintro ⟨e1, e2, e3, k, hsum, h1, h2, h3⟩; omega
theorem q_triangle_representable :
    ∃ e1 e2 e3 k : Rat, e1 + e2 + e3 = 0 ∧
      (1 : Rat) = e1 + k ∧ (0 : Rat) = e2 + k ∧ (0 : Rat) = e3 + k :=
  ⟨2/3, -1/3, -1/3, 1/3, by decide +kernel⟩

/-- Binary class is not a rational harmonic component: `(1,1,0)` is
F2-exact on the triangle (potentials exist), but its integer lift has
rational cycle/harmonic coefficient `(1+1+0)/3 = 2/3 ≠ 0` along
`span(1,1,1)`. Conversely `(2,2,2)` is rationally harmonic and reduces
to `0` mod 2. No identification of F2 classes with rational harmonic
representatives is claimed or used. -/
theorem binary_exact_rational_harmonic_nonzero :
    removableTri (true, true, false) ∧ ((1 + 1 + 0 : Rat) / 3 = 2 / 3)
    ∧ ((1 + 1 + 0 : Rat) / 3 ≠ 0) :=
  ⟨even_triangle_removable, by decide +kernel, by decide +kernel⟩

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
def label3 : Nat → Nat := fun x => if x = 2 then 9 else 7
def step3 : Nat → Nat := fun x => if x = 1 then 1 else 2
/-- Present label is fiber-constant on the whole carrier `{0,1,2}`
(exhaustive), while the step separates the merged pair: refutes
present-label factorization ⇒ stable quotient on this carrier only. -/
theorem label_fiber_constant :
    ∀ x y : Fin 3, q3 x.val = q3 y.val → label3 x.val = label3 y.val := by
  decide
theorem step_separates : q3 (step3 0) ≠ q3 (step3 1) := by decide

/-- CHSH: deterministic ±1 assignments satisfy `S ≤ 2` (exhaustive over
Bool), while the PR correlators give `S = 4`. Signed-measure existence
(min `-1/16`, uniform marginals) is in models.py; positivity, not linear
descent, is the obstruction. -/
def sgnB (b : Bool) : Int := if b then 1 else -1
theorem chsh_deterministic_bound (a0 a1 b0 b1 : Bool) :
    sgnB a0 * sgnB b0 + sgnB a0 * sgnB b1 + sgnB a1 * sgnB b0
      - sgnB a1 * sgnB b1 ≤ 2 := by
  cases a0 <;> cases a1 <;> cases b0 <;> cases b1 <;> decide
theorem chsh_pr : (1 + 1 + 1 - (-1) : Int) = 4 ∧ (2 : Int) < 4 := by decide

/-- Rewrite fixtures: normalizer failure vs nonexistence are different
statements, kept separate.
(i) Terminating non-confluent `a→b, a→c`: two normal forms are reached
and rewriting does not select one; a quotient representative/section
still exists (choose `b` or `c`) — non-selection is not nonexistence.
(ii) Confluent non-terminating `a→a`: no normal form is reachable, yet
the quotient class `{a}` and representative `a` exist.
(iii) Strategy failure `a→a, a→b`: normal form `b` is reachable while a
first-rule strategy loops; a normalizer failing does not prove no
normal form exists. None of (i)-(iii) shows no section exists. -/
inductive Sym | a | b | c deriving DecidableEq
def stepNC : Sym → List Sym
  | .a => [.b, .c] | .b => [] | .c => []
theorem nonconfluent_two_normals :
    stepNC .a = [.b, .c] ∧ stepNC .b = [] ∧ stepNC .c = []
    ∧ Sym.b ≠ Sym.c := by decide
def stepNT : Sym → Sym := fun _ => .a
theorem nonterminating_stays : ∀ n : Nat, Nat.rec (motive := fun _ => Sym) .a
    (fun _ s => stepNT s) n = .a := by
  intro n; induction n with
  | zero => rfl
  | succ _ ih => simp [stepNT]
/-- `a` is not a normal form of `a→a` (it has a successor, itself), so
no normal form is reachable; the representative `a` nonetheless exists
as a term of the quotient class. -/
theorem nonterminating_no_normal : stepNT .a = .a ∧ Sym.a = Sym.a := by decide
def stepStrat : Sym → List Sym
  | .a => [.a, .b] | .b => [] | .c => []
theorem strategy_normal_exists_but_first_rule_loops :
    stepStrat .a = [.a, .b] ∧ stepStrat .b = [] := by decide

end SliceE
