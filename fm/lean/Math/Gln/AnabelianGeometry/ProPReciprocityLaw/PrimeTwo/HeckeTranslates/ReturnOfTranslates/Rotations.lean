import Gln.AnabelianGeometry.ProPReciprocityLaw.PrimeTwo.HeckeTranslates.ThetaRecurrenceStatements

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.ProP.Two.Hecke.Translates
open Matrix ProP.Family ProP.Family.Varieties
open ProP.Count (Mat)
open ProP.Motives.Subvarieties (periods_eq)

variable {g : ℕ} {R S : Type} [CommRing R] [CommRing S]

def plane (g : ℕ) (c s : R) : Mat (g + g) R :=
  reindex finSumFinEquiv finSumFinEquiv (fromBlocks (c • 1) (-s • 1) (s • 1) (c • 1))

theorem plane_mul (c s c' s' : R) :
    plane g c s * plane g c' s' = plane g (c * c' - s * s') (c * s' + s * c') := by
  simp only [plane, reindex_apply, submatrix_mul_equiv, fromBlocks_multiply, smul_mul_assoc, one_mul]
  congr 2 <;> module

theorem plane_transpose (c s : R) : (plane g c s)ᵀ = plane g c (-s) := by
  simp [plane, fromBlocks_transpose]

theorem smul_plane (k c s : R) : k • plane g c s = plane g (k * c) (k * s) := by
  simp only [plane, ← mul_neg, mul_smul, ← fromBlocks_smul]
  rfl

theorem plane_one : plane g (1 : R) 0 = 1 := by simp [plane]

theorem plane_map (f : R →+* S) (c s : R) : (plane g c s).map f = plane g (f c) (f s) := by
  simp only [plane, reindex_apply, ← submatrix_map, fromBlocks_map, smul_one_eq_diagonal,
    diagonal_map f.map_zero, map_neg]

theorem transpose_mul_plane (c s : R) : (plane g c s)ᵀ * plane g c s = (c ^ 2 + s ^ 2) • 1 := by
  rw [plane_transpose, plane_mul, ← plane_one, smul_plane]
  congr 1 <;> ring

theorem rotation_eq (c s : ℤ) :
    rotation g c s = reindex finSumFinEquiv finSumFinEquiv (fromBlocks (plane g c s) 0 0 (plane g c s)) := by
  ext i j
  obtain ⟨i, rfl⟩ := (prodIndex g g).surjective i
  obtain ⟨j, rfl⟩ := (prodIndex g g).surjective j
  simp only [rotation, plane, reindex_apply, submatrix_apply, Equiv.symm_apply_apply, smul_one_eq_diagonal]
  obtain i | i := i <;> obtain j | j := j <;> obtain ⟨i | i, rfl⟩ := finSumFinEquiv.surjective i <;>
    obtain ⟨j | j, rfl⟩ := finSumFinEquiv.surjective j <;>
    simp [prodIndex, diagonal_apply, -finSumFinEquiv_apply_left, -finSumFinEquiv_apply_right]

theorem rotation_symplectic (c s : ℤ) :
    (rotation g c s)ᵀ * riemannForm ℤ _ * rotation g c s = (c ^ 2 + s ^ 2) • riemannForm ℤ (g + g) := by
  change _ = reindex finSumFinEquiv finSumFinEquiv
    ((c ^ 2 + s ^ 2) • fromBlocks (0 : Mat (g + g) ℤ) 1 (-1) (0 : Mat (g + g) ℤ))
  rw [fromBlocks_smul]
  simp [rotation_eq, riemannForm, fromBlocks_transpose, fromBlocks_multiply, transpose_mul_plane, -zsmul_eq_mul]

theorem isPeriodMatrix_rotate {U : Mat g ℚ} {Ω : Mat g ℂ} (hU : Uᵀ * U = 1) (h : IsPeriodMatrix Ω) :
    IsPeriodMatrix (rotate U Ω) := by
  refine ⟨by simp [IsSymm, rotate, h.1.eq, mul_assoc], ?_⟩
  have unit := (IsUnit.of_mul_eq_one_right _ hU).map (Rat.castHom ℝ).mapMatrix
  convert unit.posDef_star_right_conjugate_iff.2 h.2
  ext i j
  simp [rotate, mul_apply]

theorem isHom_rotation {c s : ℤ} {D : ℚ} {U : Mat (g + g) ℚ} (hU : Uᵀ * U = 1) (e : plane g (c : ℚ) s = D • U)
    (Ω : Mat (g + g) ℂ) : IsHom Ω (rotate U Ω) (rotation g c s) := by
  have cast : (plane g c s).map (Int.cast : ℤ → ℂ) = (D : ℂ) • U.map (Rat.castHom ℂ) := by
    ext i j
    simpa using congrArg (fun M : Mat _ ℚ => (M i j : ℂ)) ((plane_map (Int.castRingHom ℚ) c s).trans e)
  have orthogonal : (U.map (Rat.castHom ℂ))ᵀ * U.map (Rat.castHom ℂ) = 1 := by
    rw [← transpose_map, ← Matrix.map_mul, hU, Matrix.map_one _ (map_zero _) (map_one _)]
  rw [IsHom, rotation_eq, periods_eq, periods_eq, reindex_apply, ← submatrix_map, submatrix_mul_equiv,
    fromBlocks_map, cast, fromCols_mul_fromBlocks, rotate]
  generalize U.map (Rat.castHom ℂ) = V at orthogonal
  refine ⟨(D : ℂ) • V, ?_⟩
  change _ = ((D : ℂ) • V * fromCols Ω 1).submatrix id finSumFinEquiv.symm
  rw [mul_fromCols]
  simp [mul_assoc, orthogonal]

theorem rotate_prod_self {c s : ℚ} (h : c ^ 2 + s ^ 2 = 1) (Ω : Mat g ℂ) :
    rotate (plane g c s) (prod Ω Ω) = prod Ω Ω := by
  have commute (c s : ℂ) : plane g c s * prod Ω Ω = prod Ω Ω * plane g c s := by
    simp [plane, prod, fromBlocks_multiply]
  rw [rotate, plane_map, commute, mul_assoc, mul_eq_one_comm.1 (_ : (plane g _ _)ᵀ * _ = 1), mul_one]
  rw [transpose_mul_plane, ← map_pow, ← map_pow, ← map_add, h, map_one, one_smul]

theorem norm_div_odd_le (k : ℤ) {N : ℕ} (hN : Odd N) : ‖((k / N : ℚ) : ℚ_[2])‖ ≤ 1 := by
  simpa [Padic.norm_natCast_eq_one_iff.2 (Nat.coprime_two_left.2 hN)] using Padic.norm_int_le_one (p := 2) k

theorem isOddOrthogonal_plane : IsOddOrthogonal (plane g (3 / 5 : ℚ) (4 / 5)) where
  transpose_mul := by norm_num [transpose_mul_plane]
  norm_le i j := by
    have : plane g (3 / 5 : ℚ) (4 / 5) = (5⁻¹ : ℚ) • (plane g 3 4).map (Int.castRingHom ℚ) := by
      rw [plane_map, smul_plane]
      norm_num
    simpa [this, inv_mul_eq_div] using norm_div_odd_le (plane g 3 4 i j) (N := 5) (by decide)

theorem exists_plane_eq_pow {m : ℕ} (hm : 0 < m) : ∃ c s : ℤ, c % 5 = 3 ∧ s % 5 = 4 ∧ c ^ 2 + s ^ 2 = 25 ^ m ∧
    plane g (c : ℚ) s = (5 ^ m : ℚ) • plane g (3 / 5 : ℚ) (4 / 5) ^ m := by
  induction m, hm using Nat.le_induction with
  | base => exact ⟨3, 4, by norm_num [smul_plane]⟩
  | succ m _ ih =>
    obtain ⟨c, s, hc, hs, norm, e⟩ := ih
    refine ⟨c * 3 - s * 4, c * 4 + s * 3, by omega, by omega, by linear_combination 25 * norm, ?_⟩
    rw [pow_succ, pow_succ, ← smul_mul_smul_comm, ← e, smul_plane, plane_mul]
    norm_num

end MainClauses.AnabelianReciprocity.ProP.Two.Hecke.Translates
