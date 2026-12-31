import Mathlib
import Gln.ForMathlib.Compatibility.MemLp

noncomputable section

namespace PadicSections
namespace G

open Polynomial in
theorem exists_clear_denominators_aeval {R F A : Type} [CommRing R] [IsDomain R] [Field F] [Algebra R F]
    [IsFractionRing R F] [Field A] [Algebra F A] [Algebra R A] [IsScalarTower R F A]
    (n : ℕ) (hn : 1 ≤ n) (q : Polynomial F) (β : A) :
    ∃ (Bq : Polynomial R) (d : F), d ≠ 0 ∧
      (Bq.map (algebraMap R A)).eval β = algebraMap F A d ^ n * aeval β q := by
  obtain ⟨⟨b, hb⟩, hbq⟩ := IsLocalization.integerNormalization_map_to_map (nonZeroDivisors R) q
  set N := IsLocalization.integerNormalization (nonZeroDivisors R) q
  refine ⟨C (b ^ (n - 1)) * N, algebraMap R F b, ?_, ?_⟩
  · exact IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors hb
  · have h1 : N.map (algebraMap R A) = (N.map (algebraMap R F)).map (algebraMap F A) := by
      rw [Polynomial.map_map, ← IsScalarTower.algebraMap_eq]
    have h2 : (N.map (algebraMap R A)).eval β = algebraMap F A (algebraMap R F b) * aeval β q := by
      rw [h1, hbq, Polynomial.eval_map_algebraMap]
      simp [Algebra.smul_def, ← IsScalarTower.algebraMap_apply]
    rw [Polynomial.map_mul, Polynomial.eval_mul, h2, Polynomial.map_C, Polynomial.eval_C,
      IsScalarTower.algebraMap_apply R F A, ← mul_assoc, map_pow, map_pow, ← pow_succ]
    rw [Nat.sub_add_cancel hn]
