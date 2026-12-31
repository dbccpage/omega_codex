import Gln.ArtinConjecture.GaloisFields.GaloisRepresentations.AdaptedIntegralModel.Reduction
import Gln.ArtinConjecture.GaloisFields.Statements.GaloisDeformations.TwistedGroupLifts
set_option autoImplicit false
set_option linter.unusedSectionVars false
open scoped Matrix
open AutomorphyLiftingStatement ArtinGalois.Lift Polynomial
noncomputable section
namespace ArtinGaloisProofs.SchurConjugationElimination
section cpoly
variable {p : ℕ} [Fact p.Prime] {n : ℕ}

theorem charpoly_int {M : Matrix (Fin n) (Fin n) (Ql p)} (hM : Int M) (i : ℕ) : ‖M.charpoly.coeff i‖ ≤ 1 := by
  have e : M.charpoly = (toO M hM).charpoly.map (Ol p).subtype := by
    rw [← Matrix.charpoly_map, toO_map_subtype]
  rw [e, Polynomial.coeff_map]
  exact mem_padicClosureIntegers_iff_norm_le_one₂.1 ((toO M hM).charpoly.coeff i).2

theorem norm_intCast_le (z : ℤ) : ‖(z : Ql p)‖ ≤ 1 := by
  have := mem_padicClosureIntegers_iff_norm_le_one₂.1 ((z : Ol p)).2
  simpa using this

theorem red_charpoly {M : Matrix (Fin n) (Fin n) (Ql p)} (hM : Int M) (Pz : ℤ[X])
    (h : ∀ i, ‖M.charpoly.coeff i - (Pz.map (Int.castRingHom (Ql p))).coeff i‖ < 1) :
    (rdM M).charpoly = Pz.map (Int.castRingHom (kl p)) := by
  ext i
  rw [← rd_charpoly_coeff hM i, Polynomial.coeff_map, eq_intCast]
  have h1 := h i
  rw [Polynomial.coeff_map, eq_intCast] at h1
  rw [(residue_eq_iff_norm_sub_lt_one₂ (charpoly_int hM i) (norm_intCast_le _)).2 h1, rd_intCast_eq]

theorem signMatrix_int_map (u : ℤˣ) {A : Type} [CommRing A] (f : ℤ →+* A) :
    (sg n ℤ u).map f = sg n A u := by
  ext i j
  simp only [sg, Matrix.map_apply, Matrix.diagonal_apply]
  split_ifs <;> simp

theorem signMatrix_one {A : Type} [CommRing A] : sg n A 1 = 1 := by
  ext i j
  simp only [sg, Matrix.diagonal_apply, Units.val_one, Int.cast_one, ite_self]
  rfl

theorem charpoly_signMatrix_eq_map (u : ℤˣ) : (sg n (Ql p) u).charpoly = (sg n ℤ u).charpoly.map (Int.castRingHom (Ql p)) := by
  rw [← Matrix.charpoly_map, signMatrix_int_map]

theorem unip {M : Matrix (Fin n) (Fin n) (kl p)} (h : M.charpoly = (X - 1) ^ n) : (M - 1) ^ n = 0 := by
  have := Matrix.aeval_self_charpoly M
  rw [h, map_pow, map_sub, aeval_X, map_one] at this
  exact this
end cpoly
end ArtinGaloisProofs.SchurConjugationElimination
