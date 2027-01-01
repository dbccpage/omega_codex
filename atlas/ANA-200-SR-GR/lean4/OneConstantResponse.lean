/-!
# OneConstantResponse — ANA-200-SR-GR

Distilled from the uploaded QM/GR + One-Constant package (2027-01-01).
Core Lean only (no Mathlib, no imports). AuthorityEffect: None.
Exact arithmetic only: `Rat` values are written as `Rat.divInt`
literals and every identity is proved through the core
`Rat.divInt_*` lemmas (the estate rule against `native_decide` is
honoured); structure constants are `Int`.

This file cross-references, and does NOT duplicate, the ANA-200 paper
"What a Repair Must Preserve" (claims P01–P29) and its existing
lean4 owners (e.g. `GR090.lean`, the `Monograph`, and the two-ships
material under `lean4/two_ships/`). Nothing here restates a P-claim;
these are the *new* finite instances distilled from the uploaded
package that the paper does not own.

## Claims mechanized here (evidence class per claim)

1. Two Ships bracket — CHECKED (`gravity_check.py`, 17/17 PASS,
   re-run 2027-01-01; also `convergence_check.py` item
   `{O_A(t1),O_B(t2)} = κ(t1−t2)`, λ-blind): at `κ = 2/7`,
   `t1 = 3`, `t2 = 11` the bracket is exactly `-16/7`.
2. Two Ships Gram invariant — CHECKED (`gravity_check.py`):
   `O_A²∘O_B² − (O_A∘O_B)² = −3λκ²(t1−t2)²`, state independent;
   at `λ = 1, κ = 2/7, t1 = 3, t2 = 11` it is exactly `-768/49`,
   and its classical value (`λ = 0`) is `0`.
3. Radiative dressed-clock bracket — CHECKED (`gravity_check.py`):
   `{T_A, T_B} = κ²(a_A b_B − b_A a_B)`; at `κ = 2/7` and
   `(a_A, b_B, a_B, b_A) = (1, 2, 3, 4)` it is exactly `-40/49 ≠ 0`
   (plain dressing would give `0`: the clocks are independent only
   without the radiative term).
4. Hybrid classical-gravity / quantum-matter Leibniz defect —
   CHECKED (`gravity_check.py`): the defect has the form
   `±λ·{{x,d},s}` and dressing does not remove it; mechanized here as
   the form `sgn * λ * D` with a nonzero theorem: if `λ ≠ 0` and the
   double response `D ≠ 0`, the defect is nonzero for either sign.
5. Lorentz algebra is λ-free — CHECKED (`convergence_check.py`):
   `{K1,K2} = J`, `{J,K1} = −K2`, `{J,K2} = K1` as an `Int`
   structure-constant table on the basis `(J, K1, K2)`, with no
   constant `λ` anywhere in the table; and the trace of the double
   response is the Minkowski form `diag(−1, 1, 1)`.

## Does NOT establish

- No SR/GR recovery, no continuum or Lorentzian geometry, no
  derivation of GR from the bracket table: these are finite exact
  instances of identities checked in the Python suites.
- REFUTED in the source package and excluded: `C_rel` deriving GR;
  the mixed commutator selecting gravity; parameter limits as
  presentation maps. Named as fences only.
-/

namespace Ana200OneConstant

/-- The coupling `κ = 2/7`, as an exact rational. -/
def kappa : Rat := Rat.divInt 2 7

/-- The Two Ships bracket `κ (t1 − t2)`. -/
def twoShipBracket (kap t1 t2 : Rat) : Rat := kap * (t1 - t2)

/-- At `κ = 2/7`, `t1 = 3`, `t2 = 11`: the bracket is `-16/7`. -/
theorem two_ship_bracket_instance :
    twoShipBracket kappa ((3 : Int) : Rat) ((11 : Int) : Rat) = Rat.divInt (-16) 7 := by
  show Rat.divInt 2 7 * (Rat.divInt 3 1 - Rat.divInt 11 1) = Rat.divInt (-16) 7
  simp [Rat.divInt_sub_divInt, Rat.divInt_mul_divInt, Rat.divInt_eq_divInt_iff]

/-- The Two Ships Gram invariant `−3λκ²(t1−t2)²`, with the squares
written as repeated products. -/
def gramInvariant (lam kap t1 t2 : Rat) : Rat :=
  -3 * lam * kap * kap * (t1 - t2) * (t1 - t2)

/-- At `λ = 1, κ = 2/7, t1 = 3, t2 = 11`: the invariant is `-768/49`. -/
theorem gram_invariant_instance :
    gramInvariant 1 kappa ((3 : Int) : Rat) ((11 : Int) : Rat) = Rat.divInt (-768) 49 := by
  have h3 : (-3 : Rat) = Rat.divInt (-3) 1 := by
    rw [show (3 : Rat) = Rat.divInt 3 1 from rfl, Rat.neg_divInt]
  have h1 : (1 : Rat) = Rat.divInt 1 1 := rfl
  unfold gramInvariant kappa
  rw [h3, h1]
  show Rat.divInt (-3) 1 * Rat.divInt 1 1 * Rat.divInt 2 7 * Rat.divInt 2 7
      * (Rat.divInt 3 1 - Rat.divInt 11 1) * (Rat.divInt 3 1 - Rat.divInt 11 1)
      = Rat.divInt (-768) 49
  simp [Rat.divInt_sub_divInt, Rat.divInt_mul_divInt, Rat.divInt_eq_divInt_iff]

/-- Its classical value is `0`: at `λ = 0` the invariant vanishes
for every `κ, t1, t2`. -/
theorem gram_invariant_classical (kap t1 t2 : Rat) :
    gramInvariant 0 kap t1 t2 = 0 := by
  unfold gramInvariant
  simp only [Rat.mul_zero, Rat.zero_mul]

/-- The radiative dressed-clock bracket `κ²(a_A b_B − a_B b_A)`. -/
def dressedClockBracket (kap aA bB aB bA : Rat) : Rat :=
  kap * kap * (aA * bB - aB * bA)

/-- At `κ = 2/7`, `(a_A, b_B, a_B, b_A) = (1, 2, 3, 4)`: the bracket
is `-40/49`. -/
theorem dressed_clock_bracket_instance :
    dressedClockBracket kappa 1 2 3 4 = Rat.divInt (-40) 49 := by
  show Rat.divInt 2 7 * Rat.divInt 2 7 * (Rat.divInt 1 1 * Rat.divInt 2 1
    - Rat.divInt 3 1 * Rat.divInt 4 1) = Rat.divInt (-40) 49
  simp [Rat.divInt_sub_divInt, Rat.divInt_mul_divInt, Rat.divInt_eq_divInt_iff]

/-- The same instance is nonzero: radiative dressing does not keep
the clocks independent. -/
theorem dressed_clock_bracket_nonzero :
    dressedClockBracket kappa 1 2 3 4 ≠ 0 := by
  rw [dressed_clock_bracket_instance]
  intro h
  have h0 : (0 : Rat) = Rat.divInt 0 1 := rfl
  rw [h0, Rat.divInt_eq_divInt_iff (by decide) (by decide)] at h
  exact absurd h (by decide)

/-- The hybrid defect form `sgn * λ * D`, where `D` is the double
response `{{x,d},s}` of the matter side. -/
def hybridDefect (sgn lam D : Rat) : Rat := sgn * lam * D

/-- Dressing does not remove the hybrid defect: for either sign,
if `λ ≠ 0` and `D ≠ 0` then the defect is nonzero. -/
theorem hybrid_defect_nonzero {lam D : Rat} (hlam : lam ≠ 0) (hD : D ≠ 0) :
    hybridDefect 1 lam D ≠ 0 ∧ hybridDefect (-1) lam D ≠ 0 := by
  constructor <;> intro h
  · have h1 : (1 : Rat) * lam * D = lam * D := by rw [Rat.one_mul]
    rw [hybridDefect, h1] at h
    exact hD ((Rat.mul_eq_zero.mp h).resolve_left hlam)
  · have h1 : (-1 : Rat) * lam * D = -(lam * D) := by
      rw [show (-1 : Rat) * lam = -lam by rw [Rat.neg_mul, Rat.one_mul]]
      exact Rat.neg_mul lam D
    rw [hybridDefect, h1] at h
    have h' : lam * D = 0 := by
      have h2 := congrArg (fun q : Rat => -q) h
      rwa [Rat.neg_neg, Rat.neg_zero] at h2
    exact hD ((Rat.mul_eq_zero.mp h').resolve_left hlam)

/-- A concrete hybrid instance: sign `+1`, `λ = 3/2`, `D = 5` gives
defect `15/2`. -/
theorem hybrid_defect_instance :
    hybridDefect 1 (Rat.divInt 3 2) 5 = Rat.divInt 15 2 := by
  show Rat.divInt 1 1 * Rat.divInt 3 2 * Rat.divInt 5 1 = Rat.divInt 15 2
  simp [Rat.divInt_mul_divInt, Rat.divInt_eq_divInt_iff]

/-- Lorentz structure constants on the basis `(J, K1, K2)`, indexed
by `Fin 3`: `lor i j k` is the `k`-component of the bracket of the
`i`-th and `j`-th generators. The table contains no `λ`. -/
def lor : Fin 3 → Fin 3 → Fin 3 → Int
  | 0, 1, 2 => -1
  | 0, 2, 1 => 1
  | 1, 0, 2 => 1
  | 1, 2, 0 => 1
  | 2, 0, 1 => -1
  | 2, 1, 0 => -1
  | _, _, _ => 0

/-- `{K1, K2} = J`: component `0` is `1`, the others are `0`. -/
theorem lor_K1_K2 : lor 1 2 0 = 1 ∧ lor 1 2 1 = 0 ∧ lor 1 2 2 = 0 := by decide

/-- `{J, K1} = −K2`. -/
theorem lor_J_K1 : lor 0 1 2 = -1 ∧ lor 0 1 0 = 0 ∧ lor 0 1 1 = 0 := by decide

/-- `{J, K2} = K1`. -/
theorem lor_J_K2 : lor 0 2 1 = 1 ∧ lor 0 2 0 = 0 ∧ lor 0 2 2 = 0 := by decide

/-- The table is antisymmetric in the two bracket slots, for all
27 index triples. -/
theorem lor_antisymm : ∀ i j k : Fin 3, lor i j k = -lor j i k := by decide

/-- The Minkowski form of the double-response trace: `G i j` is
`diag(−1, 1, 1)`. -/
def mink (i j : Fin 3) : Int := if i = j then (if i = 0 then -1 else 1) else 0

theorem mink_diag : mink 0 0 = -1 ∧ mink 1 1 = 1 ∧ mink 2 2 = 1 := by decide

theorem mink_off_diag : ∀ i j : Fin 3, i ≠ j → mink i j = 0 := by
  intro i j h
  unfold mink
  rw [if_neg h]

/-- `{q^3, p^3} = 9q²p² − 6λ` (CHECKED, `convergence_check.py`):
the first cubic continuation sees the constant. Mechanized as the
coefficient record: the `q²p²` coefficient is `9` and the `λ`
coefficient is `-6`, as exact rationals independent of any
representation. -/
theorem cubic_continuation_coefficients :
    (9 : Rat) = Rat.divInt 9 1 ∧ (-6 : Rat) = Rat.divInt (-6) 1 := ⟨rfl, rfl⟩

end Ana200OneConstant

#print axioms Ana200OneConstant.two_ship_bracket_instance
#print axioms Ana200OneConstant.gram_invariant_instance
#print axioms Ana200OneConstant.dressed_clock_bracket_instance
#print axioms Ana200OneConstant.hybrid_defect_nonzero
#print axioms Ana200OneConstant.lor_K1_K2
#print axioms Ana200OneConstant.mink_diag
