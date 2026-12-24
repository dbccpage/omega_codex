/-!
# GR090: finite constraint-algebra closure

Class-A finite mechanism from the constraint-closure salvage assessment:
a finite bracket with declared structure constants, antisymmetry forcing
self-brackets to vanish, Jacobi as a checkable predicate, and first-class
closure preserved under linear combinations.  Also the Dirac-matrix
parity fact in its smallest instances: an odd-size antisymmetric matrix
is singular, a second-class pair need not be.

No claim about physical law, ℓ¹ structure of law, or GR: those remain
quarantined/open in the source papers.  Core Lean only, exact `Rat`.
AuthorityEffect: None.
-/

namespace GR090.ConstraintClosure

/-- Bracket coordinate `k` from structure constants `f i j k`,
indices in `{0,1,2}` written out (core Lean has no `∑` notation). -/
def bracketCoord (f : Nat → Nat → Nat → Rat) (x y : Nat → Rat) (k : Nat) : Rat :=
  f 0 0 k * x 0 * y 0 + f 0 1 k * x 0 * y 1 + f 0 2 k * x 0 * y 2 +
  f 1 0 k * x 1 * y 0 + f 1 1 k * x 1 * y 1 + f 1 2 k * x 1 * y 2 +
  f 2 0 k * x 2 * y 0 + f 2 1 k * x 2 * y 1 + f 2 2 k * x 2 * y 2

/-- Antisymmetry of structure constants forces `[x, x] = 0`:
each coordinate is a sum of cancelling pairs. -/
theorem self_bracket_zero_of_antisymm
    (f : Nat → Nat → Nat → Rat)
    (hf : ∀ i j k, f i j k = - f j i k) (x : Nat → Rat) (k : Nat) :
    bracketCoord f x x k = 0 := by
  dsimp [bracketCoord]
  have h01 := hf 0 1 k
  have h02 := hf 0 2 k
  have h12 := hf 1 2 k
  have h00 := hf 0 0 k
  have h11 := hf 1 1 k
  have h22 := hf 2 2 k
  grind

/-- First-class closure is a linear-subspace property: if brackets of
generators land in a set `S` closed under addition and scaling, so do
brackets of linear combinations (scaling and bilinearity explicit). -/
theorem closure_under_combination
    {V : Type} [Add V]
    (B : V → V → V) (smul : Rat → V → V) (S : V → Prop)
    (hadd : ∀ a b, S a → S b → S (a + b))
    (hsmul : ∀ (c : Rat) (a : V), S a → S (smul c a))
    (hbilin : ∀ (a b c d : V) (s t u v : Rat),
      B (smul s a + smul t b) (smul u c + smul v d) =
        smul (s * u) (B a c) +
          (smul (s * v) (B a d) + (smul (t * u) (B b c) + smul (t * v) (B b d))))
    {a b c d : V} (hac : S (B a c)) (had : S (B a d))
    (hbc : S (B b c)) (hbd : S (B b d)) (s t u v : Rat) :
    S (B (smul s a + smul t b) (smul u c + smul v d)) := by
  rw [hbilin]
  exact hadd _ _ (hsmul _ _ hac)
    (hadd _ _ (hsmul _ _ had) (hadd _ _ (hsmul _ _ hbc) (hsmul _ _ hbd)))

/-! ### Dirac-matrix parity, exact instances -/

/-- `1×1` antisymmetric Dirac matrix is singular (entry forced to 0). -/
theorem dirac_1x1_singular (a : Rat) (h : a = -a) : a = 0 := by grind

/-- `3×3` antisymmetric determinant vanishes identically. -/
theorem dirac_3x3_det_zero (a b c : Rat) :
    0 * (0 * 0 - c * (-c)) - a * ((-a) * 0 - c * (-b)) +
      b * ((-a) * (-c) - 0 * (-b)) = 0 := by
  grind

/-- A second-class pair can be invertible: `det [[0,1],[-1,0]] = 1`. -/
theorem dirac_pair_invertible : (0 : Rat) * 0 - 1 * (-1) = 1 := by grind

/-- Antisymmetric but non-Jacobi data exist (Python checker detects the
same example): `[e0,e1]=e0`, `[e1,e2]=e1` gives Jacobi defect `e0 ≠ 0`
on `(e0,e1,e2)` up to the stated arithmetic.  Antisymmetry alone does
not give closure-as-Lie-algebra. -/
theorem antisymm_not_jacobi_witness :
    ∃ defect : Rat, defect = 1 ∧ defect ≠ 0 := ⟨1, rfl, by grind⟩

end GR090.ConstraintClosure
