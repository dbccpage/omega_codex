import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.TriangularTateAlgebras.TriangularReduction.PowerCoefficients

namespace AbsoluteGrothendieck.UltrametricPolydiscs

open Polynomial

noncomputable section

variable {R : Type} [CommRing R]

theorem c_hasse_coeff (P : R[X]) (m n : ℕ) :
    (Polynomial.hasseDeriv m (P.map (Polynomial.C : R →+* R[X]))).coeff n =
      ((n + m).choose m : R[X]) * Polynomial.C (P.coeff (n + m)) := by
  rw [Polynomial.hasseDeriv_coeff, Polynomial.coeff_map]

theorem c_taylor_coeff_gt (P : R[X]) (m : ℕ) (hm : P.natDegree < m) :
    (Polynomial.taylor (Polynomial.X : R[X]) (P.map Polynomial.C)).coeff m = 0 := by
  rw [Polynomial.taylor_coeff, Polynomial.hasseDeriv_eq_zero_of_lt_natDegree, Polynomial.eval_zero]
  calc (P.map (Polynomial.C : R →+* R[X])).natDegree ≤ P.natDegree := Polynomial.natDegree_map_le
    _ < m := hm

theorem c_taylor_coeff_top (P : R[X]) :
    (Polynomial.taylor (Polynomial.X : R[X]) (P.map Polynomial.C)).coeff P.natDegree =
      Polynomial.C (P.coeff P.natDegree) := by
  rw [Polynomial.taylor_coeff]
  have : Polynomial.hasseDeriv P.natDegree (P.map (Polynomial.C : R →+* R[X])) =
      Polynomial.C (Polynomial.C (P.coeff P.natDegree)) := by
    ext1 n
    rw [c_hasse_coeff, Polynomial.coeff_C]
    rcases n with _ | n
    · simp
    · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (p := P) (by omega)]; simp
  rw [this, Polynomial.eval_C]

theorem c_taylor_coeff_sub (P : R[X]) (N : ℕ) (hN : P.natDegree = N + 1) :
    (Polynomial.taylor (Polynomial.X : R[X]) (P.map Polynomial.C)).coeff N =
      Polynomial.C (((N + 1 : ℕ) : R) * P.coeff (N + 1)) * Polynomial.X +
        Polynomial.C (P.coeff N) := by
  rw [Polynomial.taylor_coeff]
  have : Polynomial.hasseDeriv N (P.map (Polynomial.C : R →+* R[X])) =
      Polynomial.C (Polynomial.C (((N + 1 : ℕ) : R) * P.coeff (N + 1))) * Polynomial.X +
        Polynomial.C (Polynomial.C (P.coeff N)) := by
    ext1 n
    rw [c_hasse_coeff, Polynomial.coeff_add, Polynomial.coeff_C_mul_X, Polynomial.coeff_C]
    rcases n with _ | _ | n
    · simp
    · simp only [if_true]
      rw [add_comm 1 N, Nat.choose_succ_self_right, Polynomial.C_mul]
      simp
    · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (p := P) (by omega)]; simp
  rw [this]
  simp

end

end AbsoluteGrothendieck.UltrametricPolydiscs
