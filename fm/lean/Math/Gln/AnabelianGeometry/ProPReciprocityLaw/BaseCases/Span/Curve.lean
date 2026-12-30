import Gln.AnabelianGeometry.ProPReciprocityLaw.BaseCases.CurveSteps
import Gln.AbelianVarieties.PadicPeriodBound.SiegelFamilies.Conclusion.FrameShape

set_option autoImplicit false

open scoped MatrixGroups UpperHalfPlane
open Matrix MumfordTateTateForms MumfordTateTateForms.LG MumfordTateTateForms.LG.LevelRing

noncomputable section

namespace MainClauses.AnabelianReciprocity.ProP.Seeds.Span

variable {g : ℕ}

section Blocks

variable {S S' : Type} [CommRing S] [CommRing S']

theorem block_mul (a b c d a' b' c' d' : Mat S g) : AH.blk a b c d * AH.blk a' b' c' d' =
    AH.blk (a * a' + b * c') (a * b' + b * d') (c * a' + d * c') (c * b' + d * d') := by
  simp [AH.blk, fromBlocks_multiply]

omit [CommRing S] in
theorem block_transpose (a b c d : Mat S g) : (AH.blk a b c d)ᵀ = AH.blk aᵀ cᵀ bᵀ dᵀ := by
  simp [AH.blk, fromBlocks_transpose]

theorem block_map (f : S →+* S') (a b c d : Mat S g) :
    (AH.blk a b c d).map f = AH.blk (a.map f) (b.map f) (c.map f) (d.map f) := by
  simp [AH.blk, ← submatrix_map, fromBlocks_map]

theorem block_one : AH.blk 1 0 0 1 = (1 : Mx g S) := by simp [AH.blk]

theorem standardForm_eq : StandardAlternatingMatrix₂ S g = AH.blk 0 1 (-1) 0 := rfl

theorem kronecker_eq_scalar_blocks (m : M2 S) : kr g m = AH.blk (m 0 0 • 1) (m 0 1 • 1) (m 1 0 • 1) (m 1 1 • 1) := by
  simp [kr, smul_one_eq_diagonal]

def blockRow (X Y : Mat S g) : Matrix (Fin g) (Fin (g + g)) S :=
  (fromCols X Y).submatrix id finSumFinEquiv.symm

theorem blockRow_mul (X Y a b c d : Mat S g) :
    blockRow X Y * AH.blk a b c d = blockRow (X * a + Y * c) (X * b + Y * d) := by
  simp [blockRow, AH.blk, fromCols_mul_fromBlocks]

theorem mul_blockRow (R X Y : Mat S g) : R * blockRow X Y = blockRow (R * X) (R * Y) := by
  rw [blockRow, blockRow, ← mul_fromCols]
  rfl

theorem smul_blockRow (c : S) (X Y : Mat S g) : c • blockRow X Y = blockRow (c • X) (c • Y) := by
  simpa using mul_blockRow (c • 1) X Y

def contragredient : SL(2, S) →* M2 S where
  toFun m := (m⁻¹).1ᵀ
  map_one' := by simp
  map_mul' m m' := by simp

theorem contragredient_injective : Function.Injective (contragredient (S := S)) :=
  transpose_injective.comp (Subtype.val_injective.comp inv_injective)

theorem isSymplectic_kronecker {m : M2 S} (h : m.det = 1) : IsSymplecticMatrix (kr g m) := by
  rw [det_fin_two] at h
  simp only [IsSymplecticMatrix, kronecker_eq_scalar_blocks, standardForm_eq, block_transpose, block_mul, transpose_smul, transpose_one,
    mul_zero, mul_one, mul_neg, zero_add, add_zero, Matrix.mul_smul]
  congr 1 <;> match_scalars <;> grind

end Blocks

theorem periods_eq_blockRow (Ω : Mat ℂ g) : NormalizedPeriodMatrix Ω = blockRow Ω 1 := by
  ext i j
  induction j using Fin.addCases <;>
    simp [-Fin.natAdd_eq_addNat, NormalizedPeriodMatrix, blockRow, Pi.single_apply, one_apply, eq_comm]

theorem cast_mul (L : Type) [Field L] [CharZero L] {n : ℕ} (X Y : Mat ℚ n) :
    (X * Y).map ((↑) : ℚ → L) = X.map (↑) * Y.map (↑) :=
  Matrix.map_mul (f := Rat.castHom L)

variable {A : Mat ℚ g}

theorem isSymplectic_curveBasis (hA : A.det ≠ 0) : IsSymplecticMatrix (curveBasis A) := by
  simp [IsSymplecticMatrix, curveBasis, standardForm_eq, block_transpose, block_mul, ← transpose_mul,
    nonsing_inv_mul _ hA.isUnit]

theorem curveBasis_mul_inv (hA : A.det ≠ 0) (L : Type) [Field L] [CharZero L] (X : Mx g L) :
    (curveBasis A).map ((↑) : ℚ → L) * ((curveBasis A)⁻¹.map ((↑) : ℚ → L) * X) = X := by
  rw [← mul_assoc, ← cast_mul,
    mul_nonsing_inv _ ((isUnit_iff_isUnit_det _).1 (isSymplectic_curveBasis hA).isUnit)]
  simp

theorem curveAction_rat (χ : SL(2, ℚ)) :
    curveAction A χ = (curveBasis A)⁻¹ * kr g (χ⁻¹).1ᵀ * curveBasis A := rfl

theorem isSymplectic_curveAction (hA : A.det ≠ 0) (χ : SL(2, ℚ)) : IsSymplecticMatrix (curveAction A χ) :=
  ((isSymplectic_curveBasis hA).inv.mul (isSymplectic_kronecker ((det_transpose _).trans (χ⁻¹).2))).mul (isSymplectic_curveBasis hA)

theorem exists_blockRow_mul_kronecker (χ : SL(2, ℚ)) (τ : ℍ) : ∃ c : ℂ,
    blockRow (((toReal χ • τ : ℍ) : ℂ) • (1 : Mat ℂ g)) 1 * (kr g (χ⁻¹).1ᵀ).map ((↑) : ℚ → ℂ) =
      c • blockRow ((τ : ℂ) • (1 : Mat ℂ g)) 1 := by
  have h : ((toReal χ • τ : ℍ) : ℂ) * (χ 1 0 * τ + χ 1 1) = χ 0 0 * τ + χ 0 1 := by
    simpa [UpperHalfPlane.num, UpperHalfPlane.denom] using
      (eq_div_iff (UpperHalfPlane.denom_ne_zero (toReal χ) τ)).1
        (UpperHalfPlane.coe_smul_of_det_pos (by simp) τ)
  generalize ((toReal χ • τ : ℍ) : ℂ) = σ at h ⊢
  have hcast (x : ℚ) : (x • (1 : Mat ℚ g)).map (Rat.castHom ℂ) = (x : ℂ) • 1 := by
    simp [smul_one_eq_diagonal]
  refine ⟨χ 0 0 - χ 1 0 * σ, ?_⟩
  rw [kronecker_eq_scalar_blocks, ← Rat.coe_castHom, block_map, blockRow_mul, smul_blockRow]
  simp only [hcast, Matrix.mul_smul, mul_one]
  congr 1 <;> match_scalars <;> simp [adjugate_fin_two] <;> grind

variable {K₀ : IntermediateField ℚ ℂ} {n l : ℕ} [Fact l.Prime] {Φ : Raw K₀ n g} {Y : Lin n g}
  {c : Fin g → ℕ} {v : Fin n → ℂ} (hS : Std Φ Y c) (hF : Φ.Fam l) (hA : A.det ≠ 0)
  (hv : Y v = curvePeriod A 1)
include hS hF hA hv

theorem exists_periods_eq {τ : ℂ} (hτ : τ • v ∈ Φ.T) : ∃ R : Mat ℂ g, R.det ≠ 0 ∧
    Φ.P (τ • v) = R * (blockRow (τ • (1 : Mat ℂ g)) 1 * (curveBasis A).map ((↑) : ℚ → ℂ)) := by
  obtain ⟨R, hR, hP⟩ : ∃ R : Mat ℂ g, R.det ≠ 0 ∧ Φ.P (τ • v) = R * NormalizedPeriodMatrix (Y (τ • v)) := by
    have h := Z.frame_shape ⟨((preRow K₀ n g Φ Y c l hS hF).1.dom.2.2 _ hτ).2,
      (Z.top_per Φ _).symm ▸ (hS.sieg _ hτ).2⟩ (hS.sieg _ hτ).1
    rw [Z.top_per] at h
    exact ⟨_, h.1, h.2.2.1⟩
  have hinv : Aᵀ.map ((↑) : ℚ → ℂ) * A⁻¹ᵀ.map ((↑) : ℚ → ℂ) = 1 := by
    simp [← cast_mul, ← transpose_mul, nonsing_inv_mul _ hA.isUnit]
  refine ⟨R * Aᵀ.map ((↑) : ℚ → ℂ), ?_, ?_⟩
  · rw [det_mul]
    exact mul_ne_zero hR (det_ne_zero_of_right_inverse hinv)
  · rw [hP, Matrix.mul_assoc, map_smul, hv, periods_eq_blockRow, curveBasis, ← Rat.coe_castHom,
      block_map, blockRow_mul]
    simp [mul_blockRow, curvePeriod, cast_mul, hinv]

theorem periods_mul_complexStructure (h : Complex.I • v ∈ Φ.T) :
    Φ.P (Complex.I • v) * ((curveBasis A)⁻¹ * StandardAlternatingMatrix₂ ℚ g * curveBasis A).map ((↑) : ℚ → ℂ) =
      Complex.I • Φ.P (Complex.I • v) := by
  obtain ⟨R, -, hP⟩ := exists_periods_eq hS hF hA hv h
  have hI : blockRow (Complex.I • (1 : Mat ℂ g)) 1 * (StandardAlternatingMatrix₂ ℚ g).map ((↑) : ℚ → ℂ) =
      Complex.I • blockRow (Complex.I • (1 : Mat ℂ g)) 1 := by
    rw [← Rat.coe_castHom, symplecticForm_map]
    simp [standardForm_eq, blockRow_mul, smul_blockRow, smul_smul]
  simp only [hP, cast_mul, Matrix.mul_assoc, curveBasis_mul_inv hA]
  rw [← Matrix.mul_assoc (blockRow _ _), hI, Matrix.smul_mul, Matrix.mul_smul]

theorem exists_isogeny (χ : SL(2, ℚ)) {τ : ℍ} (h : (τ : ℂ) • v ∈ Φ.T)
    (h' : ((toReal χ • τ : ℍ) : ℂ) • v ∈ Φ.T) : ∃ (ψ : Mx g ℤ) (N : ℕ), N ≠ 0 ∧
      Hom Φ ((τ : ℂ) • v) (((toReal χ • τ : ℍ) : ℂ) • v) ψ ∧ ψᵀ * StandardAlternatingMatrix₂ ℤ g * ψ = N ^ 2 • StandardAlternatingMatrix₂ ℤ g ∧
      ∀ (L : Type) [Field L] [CharZero L],
        ψ.map ((↑) : ℤ → L) = N • (curveAction A χ).map ((↑) : ℚ → L) := by
  obtain ⟨ψ, N, hN, hψ⟩ : ∃ (ψ : Mx g ℤ) (N : ℕ), N ≠ 0 ∧ ∀ (L : Type) [Field L] [CharZero L],
      ψ.map ((↑) : ℤ → L) = N • (curveAction A χ).map ((↑) : ℚ → L) := by
    refine ⟨(curveAction A χ).num, _, (curveAction A χ).den_ne_zero, fun L _ _ => ?_⟩
    ext i j
    rw [Matrix.smul_apply, map_apply, map_apply, ← (curveAction A χ).num_div_den i j]
    simp [mul_div_cancel₀, Matrix.den_ne_zero]
  refine ⟨ψ, N, hN, ?_, ?_, hψ⟩
  · obtain ⟨R, hR, hP⟩ := exists_periods_eq hS hF hA hv h
    obtain ⟨R', -, hP'⟩ := exists_periods_eq hS hF hA hv h'
    obtain ⟨c, hc⟩ := exists_blockRow_mul_kronecker (g := g) χ τ
    refine ⟨N • c • (R' * R⁻¹), ?_⟩
    change Φ.P (((toReal χ • τ : ℍ) : ℂ) • v) * ψ.map ((↑) : ℤ → ℂ) = _
    simp only [hP, hP', hψ ℂ, curveAction_rat, cast_mul, Matrix.mul_smul, Matrix.smul_mul,
      Matrix.mul_assoc, curveBasis_mul_inv hA, nonsing_inv_mul_cancel_left _ _ hR.isUnit]
    rw [← Matrix.mul_assoc (blockRow _ _), hc, Matrix.smul_mul, Matrix.mul_smul]
  · apply show Function.Injective (Int.castRingHom ℚ).mapMatrix from map_injective Int.cast_injective
    have hq : ψ.map (Int.castRingHom ℚ) = N • curveAction A χ := hψ ℚ
    simp only [map_mul, map_nsmul]
    simp only [RingHom.mapMatrix_apply, transpose_map, symplecticForm_map, hq, transpose_smul, Matrix.smul_mul,
      Matrix.mul_smul, smul_smul, sq]
    exact congrArg _ (isSymplectic_curveAction hA χ)

end MainClauses.AnabelianReciprocity.ProP.Seeds.Span
