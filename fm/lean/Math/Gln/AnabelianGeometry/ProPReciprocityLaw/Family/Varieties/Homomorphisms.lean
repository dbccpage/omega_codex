import Gln.AnabelianGeometry.ProPReciprocityLaw.Motives.SubvarietiesComplexStructure

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.ProP.Family.Varieties
open Matrix
open Motives.Subvarieties hiding isHom_mul isHom_smul

variable {a b c : ℕ} {A : Matrix (Fin a) (Fin a) ℂ} {B : Matrix (Fin b) (Fin b) ℂ}
  {C : Matrix (Fin c) (Fin c) ℂ} {φ φ' : Matrix (Fin (b + b)) (Fin (a + a)) ℤ}

def rosati {R : Type} [CommRing R] (φ : Matrix (Fin (b + b)) (Fin (a + a)) R) :
    Matrix (Fin (a + a)) (Fin (b + b)) R := -(riemannForm R a * φᵀ * riemannForm R b)

section ring
variable {R : Type} [CommRing R] (α α' : Matrix (Fin (b + b)) (Fin (a + a)) R)

theorem riemannForm_mul_rosati : riemannForm R a * rosati α = αᵀ * riemannForm R b := by
  simp [rosati, ← Matrix.mul_assoc, riemannForm_mul_self]

theorem rosati_rosati : rosati (rosati α) = α := by
  simp only [rosati, transpose_neg, transpose_mul, riemannForm_transpose, transpose_transpose,
    Matrix.mul_neg, Matrix.neg_mul, neg_neg, ← Matrix.mul_assoc, riemannForm_mul_self]
  simp [Matrix.mul_assoc, riemannForm_mul_self]

theorem rosati_one : rosati (1 : Matrix (Fin (a + a)) (Fin (a + a)) R) = 1 := by
  simp [rosati, riemannForm_mul_self]

theorem rosati_add : rosati (α + α') = rosati α + rosati α' := by
  simp only [rosati, transpose_add, Matrix.mul_add, Matrix.add_mul, neg_add]

theorem rosati_smul (r : R) : rosati (r • α) = r • rosati α := by simp [rosati]

theorem rosati_mul (β : Matrix (Fin (c + c)) (Fin (b + b)) R) : rosati (β * α) = rosati α * rosati β := by
  rw [rosati, rosati.eq_def α]
  simp only [transpose_mul, Matrix.neg_mul, Matrix.mul_assoc, riemannForm_mul_rosati]

theorem rosati_map (φ : Matrix (Fin (b + b)) (Fin (a + a)) ℤ) :
    (rosati φ).map (Int.cast : ℤ → R) = rosati (φ.map Int.cast) := by
  simp only [rosati, Matrix.map_neg _ (Int.cast_neg (R := R)), Motives.Subvarieties.intCast_mul,
    riemannForm_map, transpose_map]

end ring

theorem isHom_one (A : Matrix (Fin a) (Fin a) ℂ) : IsHom A A 1 := ⟨1, by simp⟩

theorem isHom_zero : IsHom A B 0 := ⟨0, by simp⟩

theorem isHom_mul {ψ} (hψ : IsHom B C ψ) (hφ : IsHom A B φ) : IsHom A C (ψ * φ) :=
  Motives.Subvarieties.isHom_mul hψ hφ

theorem isHom_add (h : IsHom A B φ) (h' : IsHom A B φ') : IsHom A B (φ + φ') := by
  obtain ⟨⟨L, hL⟩, L', hL'⟩ := And.intro h h'
  exact ⟨L + L', by rw [Matrix.map_add _ Int.cast_add, Matrix.mul_add, hL, hL', Matrix.add_mul]⟩

theorem isHom_sub (h : IsHom A B φ) (h' : IsHom A B φ') : IsHom A B (φ - φ') := by
  obtain ⟨⟨L, hL⟩, L', hL'⟩ := And.intro h h'
  exact ⟨L - L', by rw [Matrix.map_sub _ Int.cast_sub, Matrix.mul_sub, hL, hL', Matrix.sub_mul]⟩

theorem isHom_smul (k : ℤ) (h : IsHom A B φ) : IsHom A B (k • φ) :=
  Motives.Subvarieties.isHom_smul h k

theorem isHom_of_smul {k : ℤ} (hk : k ≠ 0) (h : IsHom A B (k • φ)) : IsHom A B φ := by
  obtain ⟨L, hL⟩ := h
  refine ⟨(k : ℂ)⁻¹ • L, ?_⟩
  rw [Matrix.smul_mul, ← hL, Motives.Subvarieties.intCast_smul, Matrix.mul_smul,
    inv_smul_smul₀ (Int.cast_ne_zero.2 hk)]

theorem isHom_rosati (hA : IsPeriodMatrix A) (hB : IsPeriodMatrix B) (h : IsHom A B φ) :
    IsHom B A (rosati φ) := by
  simpa only [rosati, riemannForm_transpose, Matrix.neg_mul] using isHom_adjoint hA hB h

open MatrixOrder in
theorem exists_sq_le_trace_rosati (hA : IsPeriodMatrix A) (hB : IsPeriodMatrix B) :
    ∃ (X : Matrix (Fin (a + a)) (Fin (a + a)) ℝ) (Y : Matrix (Fin (b + b)) (Fin (b + b)) ℝ),
      ∀ φ, IsHom A B φ → ∃ M : Matrix (Fin (b + b)) (Fin (a + a)) ℝ, φ.map Int.cast = Y * M * X ∧
        ∀ i j, M i j ^ 2 ≤ ((rosati φ * φ).trace : ℤ) := by
  have pA := posDef_riemannForm_mul hA
  obtain ⟨X, uX, hX⟩ :=
    CStarAlgebra.isStrictlyPositive_iff_eq_mul_star_self.1 pA.inv.isStrictlyPositive
  obtain ⟨Y, uY, hY⟩ := CStarAlgebra.isStrictlyPositive_iff_eq_star_mul_self.1
    (posDef_riemannForm_mul hB).isStrictlyPositive
  rw [isUnit_iff_isUnit_det] at uX uY
  rw [star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial] at hX hY
  refine ⟨X⁻¹, Y⁻¹, fun φ h => ?_⟩
  have hJ := (isHom_iff hB hA).1 (isHom_rosati hA hB h)
  have ht : (((rosati φ * φ).trace : ℤ) : ℝ) = ((rosati φ * φ).map Int.cast).trace := by simp [trace]
  rw [ht, Motives.Subvarieties.intCast_mul]
  rw [rosati_map] at hJ ⊢
  generalize φ.map (Int.cast : ℤ → ℝ) = F at hJ ⊢
  have adj : -riemannForm ℝ a * complexStructure A * rosati F = Fᵀ * (Yᵀ * Y) := by
    rw [Matrix.mul_assoc, ← hJ, ← hY]
    simp only [Matrix.neg_mul, Matrix.mul_neg, ← Matrix.mul_assoc, riemannForm_mul_rosati]
  have : rosati F = X * Xᵀ * (Fᵀ * (Yᵀ * Y)) := by
    rw [← adj, ← hX, nonsing_inv_mul_cancel_left _ _ pA.det_pos.ne'.isUnit]
  have : (rosati F * F).trace = ((Y * F * X)ᵀ * (Y * F * X)).trace := by
    simp only [this, Matrix.mul_assoc]
    rw [trace_mul_comm]
    simp only [transpose_mul, Matrix.mul_assoc]
  refine ⟨Y * F * X, ?_, fun i j => ?_⟩
  · rw [Matrix.mul_assoc Y, nonsing_inv_mul_cancel_left _ _ uY, mul_nonsing_inv_cancel_right _ _ uX]
  rw [this]
  generalize Y * F * X = M
  simp only [trace, diag, mul_apply, transpose_apply, ← sq, ← Fintype.sum_prod_type']
  exact Finset.single_le_sum (f := fun s : _ × _ => M s.2 s.1 ^ 2) (fun _ _ => sq_nonneg _)
    (Finset.mem_univ (j, i))

theorem trace_rosati_mul_pos (hA : IsPeriodMatrix A) (hB : IsPeriodMatrix B) (h : IsHom A B φ)
    (h0 : φ ≠ 0) : 0 < (rosati φ * φ).trace := by
  obtain ⟨X, Y, H⟩ := exists_sq_le_trace_rosati hA hB
  obtain ⟨M, hM, ht⟩ := H φ h
  contrapose! h0
  have : M = 0 := by
    ext i j
    exact sq_nonpos_iff _ |>.1 ((ht i j).trans (mod_cast h0))
  exact Matrix.map_injective (Int.cast_injective (α := ℝ)) (by simp [hM, this])

theorem finite_trace_rosati_le (hA : IsPeriodMatrix A) (hB : IsPeriodMatrix B) (t : ℤ) :
    {φ | IsHom A B φ ∧ (rosati φ * φ).trace ≤ t}.Finite := by
  obtain ⟨X, Y, H⟩ := exists_sq_le_trace_rosati hA hB
  have hK : IsCompact ((fun M : Matrix (Fin (b + b)) (Fin (a + a)) ℝ => Y * M * X) ''
      (Set.Icc (-√t) √t).matrix) := isCompact_Icc.matrix.image (by fun_prop)
  refine (Int.isClosedEmbedding_coe_real.matrix_map.isCompact_preimage hK).finite_of_discrete.subset ?_
  rintro φ ⟨h, hφ⟩
  obtain ⟨M, hM, ht⟩ := H φ h
  exact ⟨M, fun i j => abs_le.1 (Real.abs_le_sqrt ((ht i j).trans (mod_cast hφ))), hM.symm⟩

end MainClauses.AnabelianReciprocity.ProP.Family.Varieties
