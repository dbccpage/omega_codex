import Gln.AnabelianGeometry.Foundations.FieldTheory.GaussJacobiSums.PolynomialCharacter

noncomputable section

namespace PadicSections
namespace G
namespace HasseDavenportLift

open Polynomial Finset

variable {F R : Type} [Field F] [CommRing R]

def mk (n : ℕ) (a : Fin n → F) : F[X] := X ^ n + ∑ i : Fin n, C (a i) * X ^ (i : ℕ)

theorem mk_monic (n : ℕ) (a : Fin n → F) : (mk n a).Monic :=
  monic_X_pow_add (degree_sum_fin_lt a)

theorem natDegree_mk (n : ℕ) (a : Fin n → F) : (mk n a).natDegree = n := by
  unfold mk
  rw [natDegree_add_eq_left_of_degree_lt, natDegree_X_pow]
  rw [degree_X_pow]; exact degree_sum_fin_lt a

theorem coeff_mk (n : ℕ) (a : Fin n → F) (i : Fin n) : (mk n a).coeff i = a i := by
  unfold mk
  rw [coeff_add, coeff_X_pow, if_neg (by omega), zero_add, finset_sum_coeff]
  simp_rw [coeff_C_mul_X_pow]
  rw [Finset.sum_eq_single i]
  · simp
  · intro j _ hj
    rw [if_neg]
    intro h; exact hj (Fin.ext h.symm)
  · simp

theorem mk_coeff {f : F[X]} (hf : f.Monic) : mk f.natDegree (fun i => f.coeff i) = f := by
  unfold mk
  conv_rhs => rw [hf.as_sum]
  rw [Fin.sum_univ_eq_sum_range (fun i => C (f.coeff i) * X ^ i)]

theorem mk_injective (n : ℕ) : Function.Injective (mk (F := F) n) := by
  intro a b h
  funext i
  rw [← coeff_mk n a i, ← coeff_mk n b i, h]

end HasseDavenportLift
end G
end PadicSections
