import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.HenselNormLifting.Defs

noncomputable section

namespace PadicSections
namespace G

open Polynomial

theorem map_hasseDeriv_comm {R S : Type} [CommRing R] [CommRing S] (φ : R →+* S) (j : ℕ)
    (p : R[X]) : (hasseDeriv j p).map φ = hasseDeriv j (p.map φ) := by
  ext n
  simp [hasseDeriv_coeff]

theorem eval_sumElim_hasseDerivativeEquation {R : Type} [CommRing R] {s g : ℕ}
    (Th : Polynomial (MvPolynomial (Fin s) R)) (i : Fin g) (j : ℕ) (c : Fin s → R)
    (a : Fin g → R) :
    MvPolynomial.eval (Sum.elim c a) (HasseDerivativeEquation Th i j) =
      (hasseDeriv j (Th.map (MvPolynomial.eval c))).eval (a i) := by
  unfold HasseDerivativeEquation
  rw [Polynomial.hom_eval₂, ← map_hasseDeriv_comm, Polynomial.eval_map]
  have e : (MvPolynomial.eval (Sum.elim c a)).comp (MvPolynomial.rename Sum.inl).toRingHom =
      MvPolynomial.eval c := by
    ext p
    · simp
    · simp
  rw [e]
  simp

theorem map_hasseDerivativeEquation {R S : Type} [CommRing R] [CommRing S] (φ : R →+* S) {s g : ℕ}
    (Th : Polynomial (MvPolynomial (Fin s) R)) (i : Fin g) (j : ℕ) :
    MvPolynomial.map φ (HasseDerivativeEquation Th i j) = HasseDerivativeEquation (Th.map (MvPolynomial.map φ)) i j := by
  unfold HasseDerivativeEquation
  rw [Polynomial.hom_eval₂, ← map_hasseDeriv_comm, Polynomial.eval₂_map, MvPolynomial.map_X]
  congr 1
  ext p
  · simp
  · simp

theorem X_sub_C_pow_dvd_of_hasseDeriv_eval_eq_zero {R : Type} [CommRing R] (p : R[X]) (a : R) (n : ℕ)
    (h : ∀ j < n, (hasseDeriv j p).eval a = 0) : (X - C a) ^ n ∣ p := by
  have hX : X ^ n ∣ taylor a p := by
    rw [X_pow_dvd_iff]
    intro d hd
    rw [taylor_coeff]
    exact h d hd
  obtain ⟨q, hq⟩ := hX
  have hp : p = taylor (-a) (taylor a p) := by
    rw [taylor_taylor, neg_add_cancel, taylor_zero]
  refine ⟨taylor (-a) q, ?_⟩
  rw [hp, hq, taylor_mul, taylor_pow, taylor_X, C_neg, ← sub_eq_add_neg]

end G
end PadicSections
