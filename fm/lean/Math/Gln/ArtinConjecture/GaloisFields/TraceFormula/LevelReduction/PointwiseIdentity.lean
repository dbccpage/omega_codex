import Gln.ArtinConjecture.GaloisFields.TraceFormula.LevelReduction.CharacterIdentity
set_option autoImplicit false
open MeasureTheory Matrix
open scoped ENNReal ComplexConjugate
noncomputable section
namespace ArtinGaloisProofs.StepLeftSideReduction
open ArtinGalois.EllipticWhittakerLocal

variable {F k : Type} [Field F] [NumberField F] [Field k] [NumberField k] [Algebra F k]
variable {G : Glob F k} (Q : QS G)

section X
variable {n r j : ℕ} (H : IsLevelReductionRange n r j)

set_option maxHeartbeats 800000 in
theorem point (h : j - 1 + r - n + 1 + 1 = j + r - n + 1) (U : QL.Tri (j - 1 + r - n + 1) → Q.x.K) (g₁ g₂ : Q.x.G r)
    (Φ : Matrix (Fin n) (Fin n) Q.x.K → ℂ) (η : (Fin r → Q.x.K) × (Fin r → Q.x.K) → ℂ) (q₁ : MixedParameterSpace Q n r j)
    (y : RowVectorPair Q n r j) :
    η (LeftSidePushforwardPoint Q H (Sig Q H (a1G Q U g₁) g₂ (SR Q H (q₁, y)))).2 *
      (Φ ((lowerUnipotentRow n r j (LeftSidePushforwardPoint Q H (Sig Q H (a1G Q U g₁) g₂ (SR Q H (q₁, y)))).2.1)⁻¹ *
        ((Q.factoredUnipotentSection n r (j - 1) (LeftSidePushforwardPoint Q H (Sig Q H (a1G Q U g₁) g₂ (SR Q H (q₁, y)))).1.1
            (LeftSidePushforwardPoint Q H (Sig Q H (a1G Q U g₁) g₂ (SR Q H (q₁, y)))).1.2.1
            (LeftSidePushforwardPoint Q H (Sig Q H (a1G Q U g₁) g₂ (SR Q H (q₁, y)))).1.2.2.1.1
            (LeftSidePushforwardPoint Q H (Sig Q H (a1G Q U g₁) g₂ (SR Q H (q₁, y)))).1.2.2.1.2 *
          upperLeftBlockEmbed n (Q.upperLeftEmbedSplit (j - 1 + r - n + 1) r (Q.uT U) * g₁.val))⁻¹ * Q.sX n r (Q.shiftedIndicatorMatrix n r (j - 1)) *
          (Q.factoredUnipotentSection n r (j - 1) 0 0 (LeftSidePushforwardPoint Q H (Sig Q H (a1G Q U g₁) g₂ (SR Q H (q₁, y)))).1.2.2.2.1
            (LeftSidePushforwardPoint Q H (Sig Q H (a1G Q U g₁) g₂ (SR Q H (q₁, y)))).1.2.2.2.2 * upperLeftBlockEmbed n g₂.val)) *
          lowerUnipotentRow n r j (LeftSidePushforwardPoint Q H (Sig Q H (a1G Q U g₁) g₂ (SR Q H (q₁, y)))).2.2) *
        (conj (Q.splitOrbitalSuperdiagonalCharacter (Q.factoredUnipotentSection n r (j - 1) (LeftSidePushforwardPoint Q H (Sig Q H (a1G Q U g₁) g₂ (SR Q H (q₁, y)))).1.1
            (LeftSidePushforwardPoint Q H (Sig Q H (a1G Q U g₁) g₂ (SR Q H (q₁, y)))).1.2.1
            (LeftSidePushforwardPoint Q H (Sig Q H (a1G Q U g₁) g₂ (SR Q H (q₁, y)))).1.2.2.1.1
            (LeftSidePushforwardPoint Q H (Sig Q H (a1G Q U g₁) g₂ (SR Q H (q₁, y)))).1.2.2.1.2)) *
          Q.splitOrbitalSuperdiagonalCharacter (Q.factoredUnipotentSection n r (j - 1) 0 0 (LeftSidePushforwardPoint Q H (Sig Q H (a1G Q U g₁) g₂ (SR Q H (q₁, y)))).1.2.2.2.1
            (LeftSidePushforwardPoint Q H (Sig Q H (a1G Q U g₁) g₂ (SR Q H (q₁, y)))).1.2.2.2.2))) =
    MixedIntegrand Q n r j Φ g₁.val g₂.val (extendByZeroColumn Q h U) q₁ *
      (η (y.1 ᵥ* (Q.upperLeftEmbedSplit (j - 1 + r - n + 1) r (Q.uT U) * g₁.val),
        (fun c => y.1 c - lastRow Q q₁.1 c - (if c.val + 1 = j + r - n then 2 * Q.dv else 0) +
          (if h : j + r - n ≤ c.val then 2 * Q.dv * y.2 ⟨c.val - (j + r - n), by omega⟩ else 0)) ᵥ* g₂.val) *
      (Q.D.ψ (-(∑ i, y.1 i * firstColumn Q q₁.2.2.1.2 i) + ∑ i, (y.1 i - lastRow Q q₁.1 i -
          (if i.val + 1 = j + r - n then 2 * Q.dv else 0) +
        (if h : j + r - n ≤ i.val then 2 * Q.dv * y.2 ⟨i.val - (j + r - n), by omega⟩ else 0)) * firstColumn Q q₁.2.2.2.2 i) : ℂ)) := by
  have H' := H
  obtain ⟨h2r, hrj, hjn, hl⟩ := H'
  obtain ⟨X, yd, ⟨yk₁, Z₁⟩, yk₂, Z₂⟩ := q₁
  obtain ⟨y₁, t⟩ := y
  rw [pt_eq H]
  dsimp only
  have ea : (a1G Q U g₁).val = Q.upperLeftEmbedSplit (j - 1 + r - n + 1) r (Q.uT U) * g₁.val := rfl
  have hm := mat_eq H X yd yk₁ yk₂ Z₁ Z₂ y₁ t (a1G Q U g₁) g₂
  rw [ea] at hm
  rw [ea]
  simp only [QS.factoredUnipotentSection]
  rw [hm]
  have e1 : LowerLevelSectionBlock H (0 : Fin (j - r) × Fin r → Q.x.K) 0 (y2F (Q := Q) (fun c => X (⟨j - 1 - r, by omega⟩, c)) y₁ t) = 0 := by
    funext q; simp [LowerLevelSectionBlock]
  have e2 : LowerLevelOffRowCoords H (0 : QL.TYd n r j → Q.x.K) (sV H (y2F (Q := Q) (fun c => X (⟨j - 1 - r, by omega⟩, c)) y₁ t) Z₂) = 0 := by
    funext p; simp [LowerLevelOffRowCoords]
  have hA2 := superdiagChar_splitBlockSectionMatrix_pred_eq_mul H (0 : Fin (j - r) × Fin r → Q.x.K) 0 yk₂ (y2F (Q := Q) (fun c => X (⟨j - 1 - r, by omega⟩, c)) y₁ t)
    (sV H (y2F (Q := Q) (fun c => X (⟨j - 1 - r, by omega⟩, c)) y₁ t) Z₂) (t ᵥ* (uniM H yk₂).val)
  rw [e1, e2] at hA2
  rw [← QS.factoredUnipotentSection, ← QS.factoredUnipotentSection, superdiagChar_factoredUnipotentSection n r (j - 1) (by omega), superdiagChar_factoredUnipotentSection n r (j - 1) (by omega)]
  rw [superdiagChar_splitBlockSectionMatrix_pred_eq_mul H X yd yk₁ y₁, hA2, vecMul_unipotent_apply_zero₂ H t yk₁ (by omega), vecMul_unipotent_apply_zero₂ H t yk₂ (by omega), char_eq]
  have hl0 : lastRow Q X = fun c => X (⟨j - 1 - r, by omega⟩, c) := by
    funext c; simp only [lastRow]; rw [dif_pos (by omega)]
    exact congrArg (fun a => X (a, c)) (Fin.ext (by simp; omega))
  have hc1 : ∀ Z : Fin r × Fin (n - (j - 1) - 1) → Q.x.K, firstColumn Q Z = fun i => Z (i, ⟨0, by omega⟩) := by
    intro Z; funext i; simp only [firstColumn]; rw [dif_pos (by omega)]
  simp only [MixedIntegrand, upperLeftEmbedSplit_extU (Q := Q) h U, hl0, hc1, sV]
  unfold y2F
  ring

end X
end ArtinGaloisProofs.StepLeftSideReduction
