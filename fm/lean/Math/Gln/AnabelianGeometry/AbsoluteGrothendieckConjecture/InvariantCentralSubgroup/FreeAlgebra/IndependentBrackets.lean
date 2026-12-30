import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.InvariantCentralSubgroup.IntermediateStatements
import Gln.ForMathlib.Compatibility.MemLp

namespace AbsoluteGrothendieck.ProLSurfaceCentralSubgroup
noncomputable section
open Polynomial

theorem algHom_map_bracket {R A B : Type} [CommRing R] [Ring A] [Ring B] [Algebra R A] [Algebra R B]
    (f : A →ₐ[R] B) (u v : A) : f (br u v) = br (f u) (f v) := by
  simp only [br, map_sub, map_mul]

theorem algHom_map_bracket_iterate {R A B : Type} [CommRing R] [Ring A] [Ring B] [Algebra R A] [Algebra R B]
    (f : A →ₐ[R] B) (u v : A) (n : ℕ) : f ((br u)^[n] v) = (br (f u))^[n] (f v) := by
  induction n generalizing v with
  | zero => rfl
  | succ n ih => simp only [Function.iterate_succ_apply, ih, algHom_map_bracket]

section
variable {S : Type} [CommRing S]

def superdiagonalMatrix (a b : S) : Matrix (Fin 3) (Fin 3) S := !![0, a, 0; 0, 0, b; 0, 0, 0]

def cornerEntryMatrix (a : S) : Matrix (Fin 3) (Fin 3) S := !![0, 0, a; 0, 0, 0; 0, 0, 0]

def shiftedDiagonalMatrix (x : S) : Matrix (Fin 3) (Fin 3) S := !![x + 1, 0, 0; 0, 1, 0; 0, 0, 0]

theorem bracket_shiftedDiagonal_superdiagonal (x a b : S) : br (shiftedDiagonalMatrix x) (superdiagonalMatrix a b) = superdiagonalMatrix (x * a) b := by
  unfold br shiftedDiagonalMatrix superdiagonalMatrix
  ext i j
  fin_cases i <;> fin_cases j <;> simp <;> ring

theorem bracket_superdiagonal_superdiagonal (a b c d : S) : br (superdiagonalMatrix a b) (superdiagonalMatrix c d) = cornerEntryMatrix (a * d - c * b) := by
  unfold br cornerEntryMatrix superdiagonalMatrix
  ext i j
  fin_cases i <;> fin_cases j <;> simp

theorem bracket_shiftedDiagonal_iterate (x : S) (n : ℕ) : (br (shiftedDiagonalMatrix x))^[n] (superdiagonalMatrix 1 1) = superdiagonalMatrix (x ^ n) 1 := by
  induction n with
  | zero => simp
  | succ n ih => rw [Function.iterate_succ_apply', ih, bracket_shiftedDiagonal_superdiagonal, pow_succ']
end

theorem linearIndependent_cornerEntry_X_pow_sub (F : Type) [Field F] (R : ℕ) : LinearIndependent F
    fun i : Fin R => cornerEntryMatrix ((X : F[X]) ^ (i : ℕ) - X ^ (2 * R - (i : ℕ))) := by
  rw [Fintype.linearIndependent_iff]
  intro g hg j
  have h1 : (∑ i : Fin R, g i • cornerEntryMatrix ((X : F[X]) ^ (i : ℕ) - X ^ (2 * R - (i : ℕ)))) 0 2 =
      ∑ i : Fin R, g i • ((X : F[X]) ^ (i : ℕ) - X ^ (2 * R - (i : ℕ))) := by
    rw [Matrix.sum_apply]
    refine Finset.sum_congr rfl fun i _ => ?_
    rfl
  rw [hg] at h1
  have h2 := congrArg (fun q : F[X] => q.coeff (j : ℕ)) h1
  simp only [Matrix.zero_apply, Polynomial.coeff_zero, Polynomial.finsetSum_coeff,
    Polynomial.coeff_smul, Polynomial.coeff_sub, Polynomial.coeff_X_pow, smul_eq_mul] at h2
  rw [Finset.sum_eq_single j] at h2
  · have h3 : (j : ℕ) ≠ 2 * R - j := by have := j.2; omega
    simpa [h3] using h2.symm
  · intro b _ hb
    have h3 : (j : ℕ) ≠ b := fun h => hb (Fin.ext h.symm)
    have h4 : (j : ℕ) ≠ 2 * R - b := by have := j.2; have := b.2; omega
    simp [h3, h4]
  · simp

end

open Polynomial in
theorem independentBracketsOneBidegree_holds (l : ℕ) [Fact l.Prime] : IndependentBracketsOneBidegree l := by
  intro A _ _ u v huv R
  have hM := linearIndependent_cornerEntry_X_pow_sub (ZMod l) R
  have hcomp : (fun i : Fin R => cornerEntryMatrix ((X : (ZMod l)[X]) ^ (i : ℕ) - X ^ (2 * R - (i : ℕ)))) =
      (FreeAlgebra.lift (ZMod l) (![shiftedDiagonalMatrix X, superdiagonalMatrix 1 1] :
        Fin 2 → Matrix (Fin 3) (Fin 3) (ZMod l)[X])).toLinearMap ∘
        fun i : Fin R =>
          br ((br (FreeAlgebra.ι (ZMod l) (0 : Fin 2)))^[(i : ℕ)] (FreeAlgebra.ι (ZMod l) 1))
          ((br (FreeAlgebra.ι (ZMod l) (0 : Fin 2)))^[2 * R - (i : ℕ)]
            (FreeAlgebra.ι (ZMod l) 1)) := by
    funext i
    simp [algHom_map_bracket, algHom_map_bracket_iterate, bracket_shiftedDiagonal_iterate, bracket_superdiagonal_superdiagonal]
  rw [hcomp] at hM
  have he := LinearIndependent.of_comp _ hM
  have h2 := he.map' (FreeAlgebra.lift (ZMod l) (![u, v] : Fin 2 → A)).toLinearMap
    (LinearMap.ker_eq_bot.mpr huv)
  convert h2 using 1
  · funext i
    simp [algHom_map_bracket, algHom_map_bracket_iterate]

end AbsoluteGrothendieck.ProLSurfaceCentralSubgroup
