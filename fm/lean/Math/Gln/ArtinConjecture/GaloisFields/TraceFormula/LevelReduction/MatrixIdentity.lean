import Gln.ArtinConjecture.GaloisFields.TraceFormula.LevelReduction.SectionFactorisation
set_option autoImplicit false
open MeasureTheory Matrix
open scoped ENNReal ComplexConjugate
noncomputable section
namespace ArtinGaloisProofs.StepLeftSideReduction
open ArtinGalois.EllipticWhittakerLocal

variable {F k : Type} [Field F] [NumberField F] [Field k] [NumberField k] [Algebra F k]
variable {G : Glob F k} {Q : QS G}

section M
variable {n r j : ℕ} (H : IsLevelReductionRange n r j)

theorem isUnit_det_oneAddRowMatrix (i : ℕ) (w : Fin n → Q.x.K) (hw : w ⬝ᵥ ev n i = 0) : IsUnit (oneAddRowMatrix n i w).det := by
  have h := oneAddRowMatrix_mul_oneAddRowMatrix n i w (-w) hw
  have h0 : oneAddRowMatrix n i (0 : Fin n → Q.x.K) = 1 := by simp [oneAddRowMatrix]
  rw [add_neg_cancel, h0] at h
  exact IsUnit.of_mul_eq_one (oneAddRowMatrix n i (-w)).det (by rw [← det_mul, h, det_one])

theorem mat_eq (X : Fin (j - r) × Fin r → Q.x.K) (yd : QL.TYd n r j → Q.x.K) (yk₁ yk₂ : QL.TYk n r j → Q.x.K)
    (Z₁ Z₂ : Fin r × Fin (n - (j - 1) - 1) → Q.x.K) (y₁ : Fin r → Q.x.K) (t : Fin (n - j) → Q.x.K) (a₁ g₂ : Q.x.G r) :
    (lowerUnipotentRow n r j (y₁ ᵥ* a₁.val))⁻¹ *
        ((Q.splitBlockSectionMatrix n r (j - 1) (LowerLevelSectionBlock H X yd y₁) (LowerLevelOffRowCoords H yd (sV H y₁ Z₁))
            (LowerLevelRowCoords H yd yk₁ (sV H y₁ Z₁ + t ᵥ* (uniM H yk₁).val)) (fun _ => 0) * Q.nZS n r (j - 1) Z₁ * upperLeftBlockEmbed n a₁.val)⁻¹ *
          Q.sX n r (Q.shiftedIndicatorMatrix n r (j - 1)) *
          (Q.splitBlockSectionMatrix n r (j - 1) 0 0 (LowerLevelRowCoords H 0 yk₂ (sV H (y2F (Q := Q) (fun c => X (⟨j - 1 - r, by have := H.2.1; omega⟩, c)) y₁ t) Z₂ +
              t ᵥ* (uniM H yk₂).val)) (fun _ => 0) * Q.nZS n r (j - 1) Z₂ * upperLeftBlockEmbed n g₂.val)) *
        lowerUnipotentRow n r j (y2F (Q := Q) (fun c => X (⟨j - 1 - r, by have := H.2.1; omega⟩, c)) y₁ t ᵥ* g₂.val) =
      (Q.splitBlockSectionMatrix n r j X yd yk₁ (fun _ => 0) * Q.nZS n r (j - 1) Z₁ * upperLeftBlockEmbed n a₁.val)⁻¹ * Q.sX n r (Q.shiftedIndicatorMatrix n r j) *
        (Q.splitBlockSectionMatrix n r j 0 0 yk₂ (fun _ => 0) * Q.nZS n r (j - 1) Z₂ * upperLeftBlockEmbed n g₂.val) := by
  have H' := H
  obtain ⟨h2r, hrj, hjn, hl⟩ := H'
  set ξ : Fin r → Q.x.K := fun c => X (⟨j - 1 - r, by omega⟩, c) with hξ
  set y₂ := y2F (Q := Q) ξ y₁ t with hy₂
  have p1 := P1 H X yd yk₁ Z₁ y₁ t
  have p2 := P1 H (0 : Fin (j - r) × Fin r → Q.x.K) 0 yk₂ Z₂ y₂ t
  have e1 : LowerLevelSectionBlock H (0 : Fin (j - r) × Fin r → Q.x.K) 0 y₂ = 0 := by funext q; simp [LowerLevelSectionBlock]
  have e2 : LowerLevelOffRowCoords H (0 : QL.TYd n r j → Q.x.K) (sV H y₂ Z₂) = 0 := by funext p; simp [LowerLevelOffRowCoords]
  have e3 : (y₂ - fun c => (0 : Fin (j - r) × Fin r → Q.x.K) (⟨j - 1 - r, by omega⟩, c)) = y₂ := by funext c; simp
  rw [e1, e2, e3] at p2
  have p3 := sX_eJS_mul_rowU H ξ y₁ t
  have hM1 : Q.splitBlockSectionMatrix n r (j - 1) (LowerLevelSectionBlock H X yd y₁) (LowerLevelOffRowCoords H yd (sV H y₁ Z₁))
        (LowerLevelRowCoords H yd yk₁ (sV H y₁ Z₁ + t ᵥ* (uniM H yk₁).val)) (fun _ => 0) * Q.nZS n r (j - 1) Z₁ * upperLeftBlockEmbed n a₁.val *
        lowerUnipotentRow n r j (y₁ ᵥ* a₁.val) =
      oneAddRowMatrix n (j - 1) (extendByZeroFin n (y₁ - ξ) + tE n j t) * (Q.splitBlockSectionMatrix n r j X yd yk₁ (fun _ => 0) * Q.nZS n r (j - 1) Z₁ * upperLeftBlockEmbed n a₁.val) := by
    rw [Matrix.mul_assoc _ (upperLeftBlockEmbed n a₁.val), upperLeftBlockEmbed_mul_rowUnipotent_vecMul n r j hrj hjn.le, ← Matrix.mul_assoc, p1]
    simp only [Matrix.mul_assoc]
    rfl
  have hM2 : Q.splitBlockSectionMatrix n r (j - 1) 0 0 (LowerLevelRowCoords H 0 yk₂ (sV H y₂ Z₂ + t ᵥ* (uniM H yk₂).val)) (fun _ => 0) *
        Q.nZS n r (j - 1) Z₂ * upperLeftBlockEmbed n g₂.val * lowerUnipotentRow n r j (y₂ ᵥ* g₂.val) =
      oneAddRowMatrix n (j - 1) (extendByZeroFin n y₂ + tE n j t) * (Q.splitBlockSectionMatrix n r j 0 0 yk₂ (fun _ => 0) * Q.nZS n r (j - 1) Z₂ * upperLeftBlockEmbed n g₂.val) := by
    rw [Matrix.mul_assoc _ (upperLeftBlockEmbed n g₂.val), upperLeftBlockEmbed_mul_rowUnipotent_vecMul n r j hrj hjn.le, ← Matrix.mul_assoc, p2]
    simp only [Matrix.mul_assoc]
  have hu : IsUnit (oneAddRowMatrix n (j - 1) (extendByZeroFin n (y₁ - ξ) + tE n j t)).det :=
    isUnit_det_oneAddRowMatrix (j - 1) _ (by rw [add_dotProduct, extendByZeroFin_dotProduct_basisVec n _ _ (by omega), tE_dotProduct_ev_eq_zero n j _ _ (by omega), add_zero])
  rw [show ∀ (N₁ M₁ S M₂ N₂ : Matrix (Fin n) (Fin n) Q.x.K), N₁⁻¹ * (M₁⁻¹ * S * M₂) * N₂ = (M₁ * N₁)⁻¹ * S * (M₂ * N₂)
    from fun N₁ M₁ S M₂ N₂ => by rw [Matrix.mul_inv_rev]; simp only [Matrix.mul_assoc]]
  rw [hM1, hM2, Matrix.mul_inv_rev]
  simp only [Matrix.mul_assoc]
  rw [← Matrix.mul_assoc (Q.sX n r (Q.shiftedIndicatorMatrix n r (j - 1))), p3, Matrix.mul_assoc,
    ← Matrix.mul_assoc (oneAddRowMatrix n (j - 1) (extendByZeroFin n (y₁ - ξ) + tE n j t))⁻¹, nonsing_inv_mul _ hu, Matrix.one_mul]

end M
end ArtinGaloisProofs.StepLeftSideReduction
