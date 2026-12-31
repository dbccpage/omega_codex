import Gln.ArtinConjecture.AllFieldsProofs.RankInduction.PotentialDiagonalizability.Unbroken.Defs
import Gln.ArtinConjecture.AllFieldsProofs.PotentialDiagonalizability.UnbrokenEquivalence.CauchyBinet
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace ArtinAllFieldsProofs.CauchyBinetTelescopingNilpotent
open ArtinAllFieldsProofs.PotentialDiagonalisability
open scoped Matrix Classical
variable {n : ℕ} {R : Type} [CommRing R]

theorem minorsM_mul (i : ℕ) (A B : Matrix (Fin n) (Fin n) R) :
    minorsM i (A * B) = minorsM i A * minorsM i B := by
  ext s t
  rw [Matrix.mul_apply]
  show ((A * B).submatrix (s.1.orderEmbOfFin s.2) (t.1.orderEmbOfFin t.2)).det =
    ∑ u : {u : Finset (Fin n) // u.card = i}, (A.submatrix (s.1.orderEmbOfFin s.2) (u.1.orderEmbOfFin u.2)).det *
      (B.submatrix (u.1.orderEmbOfFin u.2) (t.1.orderEmbOfFin t.2)).det
  have e : (A * B).submatrix (s.1.orderEmbOfFin s.2) (t.1.orderEmbOfFin t.2) =
      A.submatrix (s.1.orderEmbOfFin s.2) id * B.submatrix id (t.1.orderEmbOfFin t.2) := by
    ext a b
    simp [Matrix.mul_apply]
  rw [e, det_mul_minors]
  rfl

theorem minorsM_one (i : ℕ) : minorsM i (1 : Matrix (Fin n) (Fin n) R) = 1 := by
  ext s t
  by_cases hst : s = t
  · subst hst
    rw [Matrix.one_apply_eq]
    show ((1 : Matrix (Fin n) (Fin n) R).submatrix (s.1.orderEmbOfFin s.2) (s.1.orderEmbOfFin s.2)).det = 1
    rw [Matrix.submatrix_one _ (s.1.orderEmbOfFin s.2).injective, Matrix.det_one]
  · rw [Matrix.one_apply_ne hst]
    obtain ⟨x, hxs, hxt⟩ : ∃ x ∈ s.1, x ∉ t.1 := by
      by_contra hcon
      push Not at hcon
      exact hst (Subtype.ext (Finset.eq_of_subset_of_card_le hcon (by rw [s.2, t.2])))
    obtain ⟨k, hk⟩ : ∃ k, s.1.orderEmbOfFin s.2 k = x := by
      have : x ∈ Set.range (s.1.orderEmbOfFin s.2) := by
        rw [Finset.range_orderEmbOfFin]
        exact hxs
      exact this
    show ((1 : Matrix (Fin n) (Fin n) R).submatrix (s.1.orderEmbOfFin s.2) (t.1.orderEmbOfFin t.2)).det = 0
    refine Matrix.det_eq_zero_of_row_eq_zero k fun j => ?_
    rw [Matrix.submatrix_apply, hk, Matrix.one_apply_ne]
    intro hx
    apply hxt
    rw [hx]
    exact Finset.orderEmbOfFin_mem t.1 t.2 j

theorem minorsM_map (i : ℕ) {R' : Type} [CommRing R'] (f : R →+* R') (A : Matrix (Fin n) (Fin n) R) :
    minorsM i (A.map f) = (minorsM i A).map f := by
  ext s t
  show ((A.map f).submatrix (s.1.orderEmbOfFin s.2) (t.1.orderEmbOfFin t.2)).det =
    f (A.submatrix (s.1.orderEmbOfFin s.2) (t.1.orderEmbOfFin t.2)).det
  rw [Matrix.submatrix_map, RingHom.map_det, RingHom.mapMatrix_apply]

theorem map_one_hom {ι : Type} [Fintype ι] [DecidableEq ι] {R' : Type} [CommRing R'] (f : R →+* R') :
    (1 : Matrix ι ι R).map f = 1 :=
  Matrix.map_one f (map_zero f) (map_one f)

theorem map_iterate_mul {ι : Type} [Fintype ι] (f : R →+* R) (k : ℕ) (A B : Matrix ι ι R) :
    (A * B).map (⇑f)^[k] = A.map (⇑f)^[k] * B.map (⇑f)^[k] := by
  rw [← RingHom.coe_pow, Matrix.map_mul]

theorem map_map_iterate {ι : Type} (f : R →+* R) (k : ℕ) (A : Matrix ι ι R) :
    (A.map f).map (⇑f)^[k] = A.map (⇑f)^[k + 1] := by
  rw [Matrix.map_map, Function.iterate_succ]

end ArtinAllFieldsProofs.CauchyBinetTelescopingNilpotent
