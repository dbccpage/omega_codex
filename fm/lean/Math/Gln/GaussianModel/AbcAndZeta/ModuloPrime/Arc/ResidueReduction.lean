import Gln.ForMathlib.Probability.Independent
later_mathlib

open Function Discrete

namespace ModP

variable (p : ℕ)

def reduction (j : ℕ) {q : ℕ} (x : ZMod q) : ZMod (p ^ j) := (x.val : ℕ)

variable {p} [Fact p.Prime] {i j n : ℕ}

theorem reduction_eq_castHom (h : j ≤ n) (x : ZMod (p ^ n)) :
    reduction p j x = ZMod.castHom (pow_dvd_pow p h) (ZMod (p ^ j)) x := by
  rw [reduction, ZMod.castHom_apply, ZMod.natCast_val]

abbrev reductionHom (h : j ≤ n) : ZMod (p ^ n) →+ ZMod (p ^ j) :=
  .mk' (reduction p j) (by simp only [reduction_eq_castHom h, map_add, implies_true])

omit [Fact p.Prime] in
theorem pow_nsmul_eq_zero (h : n ≤ j) (x : ZMod (p ^ n)) : p ^ j • x = 0 := by
  rw [nsmul_eq_mul, (ZMod.natCast_eq_zero_iff ..).2 (pow_dvd_pow p h), zero_mul]

theorem isBalanced_reduction (h : j ≤ n) : IsBalanced (reductionHom (p := p) h) :=
  .of_surjective_addMonoidHom _ fun b => (ZMod.castHom_surjective (pow_dvd_pow p h)
    b).imp fun _ => (reduction_eq_castHom h _).trans

omit [Fact p.Prime] in
theorem reduction_reduction {q : ℕ} (le : i ≤ j) (x : ZMod q) :
    reduction p i (reduction p j x) = reduction p i x := by
  simp only [reduction, ZMod.val_natCast, ZMod.natCast_eq_natCast_iff',
    Nat.mod_mod_of_dvd _ (pow_dvd_pow p le)]

end ModP
