import Gln.ArtinConjecture.GaloisFields.TraceFormula.LevelReduction.CornerEmbedding
set_option autoImplicit false
open MeasureTheory Matrix
open scoped ENNReal ComplexConjugate
noncomputable section
namespace ArtinGaloisProofs.StepLeftSideReduction
open ArtinGalois.EllipticWhittakerLocal

variable {F k : Type} [Field F] [NumberField F] [Field k] [NumberField k] [Algebra F k]
variable {G : Glob F k} {Q : QS G}

section V
variable {n r j : ℕ} (H : IsLevelReductionRange n r j)

set_option maxHeartbeats 800000 in
theorem pt_eq (a₁ g₂ : Q.x.G r) (q : MixedParameterSpace Q n r j × RowVectorPair Q n r j) :
    LeftSidePushforwardPoint Q H (Sig Q H a₁ g₂ (SR Q H q)) =
      ((LowerLevelSectionBlock H q.1.1 q.1.2.1 q.2.1, (LowerLevelOffRowCoords H q.1.2.1 (sV H q.2.1 q.1.2.2.1.2),
        ((LowerLevelRowCoords H q.1.2.1 q.1.2.2.1.1 (sV H q.2.1 q.1.2.2.1.2 + q.2.2 ᵥ* (uniM H q.1.2.2.1.1).val), q.1.2.2.1.2),
         (LowerLevelRowCoords H 0 q.1.2.2.2.1 (sV H (y2F (Q := Q) (fun c => q.1.1 (⟨j - 1 - r, by have := H.2.1; omega⟩, c)) q.2.1 q.2.2)
            q.1.2.2.2.2 + q.2.2 ᵥ* (uniM H q.1.2.2.2.1).val), q.1.2.2.2.2)))),
       (q.2.1 ᵥ* a₁.val, y2F (Q := Q) (fun c => q.1.1 (⟨j - 1 - r, by have := H.2.1; omega⟩, c)) q.2.1 q.2.2 ᵥ* g₂.val)) := by
  have H' := H
  obtain ⟨h2r, hrj, hjn, hl⟩ := H'
  obtain ⟨⟨X, yd, ⟨yk₁, Z₁⟩, yk₂, Z₂⟩, y₁, t⟩ := q
  have hξ : (splitE (K := Q.x.K) (levelLastRowSumEquiv H) X).2 = fun c => X (⟨j - 1 - r, by omega⟩, c) := by
    funext c; rw [splitE_apply]; rfl
  have hx : y2F (Q := Q) (fun c => X (⟨j - 1 - r, by omega⟩, c)) y₁ t ᵥ* g₂.val ᵥ* (g₂⁻¹).val =
      y2F (Q := Q) (fun c => X (⟨j - 1 - r, by omega⟩, c)) y₁ t := by
    rw [Matrix.vecMul_vecMul, ← Units.val_mul, mul_inv_cancel, Units.val_one, Matrix.vecMul_one]
  refine Prod.ext (Prod.ext ?_ (Prod.ext ?_ (Prod.ext (Prod.ext ?_ rfl) (Prod.ext ?_ rfl)))) (Prod.ext rfl ?_)
  · funext p
    show (splitE (K := Q.x.K) (levelLastRowSumEquiv H) X).1 p + -(colY H (shY H _ (splitE (K := Q.x.K) (deltaIndexLevelEquiv H) yd).1) p.1 * y₁ p.2) = _
    rw [splitE_apply, splitE_apply]
    simp only [LowerLevelSectionBlock, colY, shY, Fin.val_mk]
    rw [dif_neg (by omega)]
    simp only [add_zero]
    rw [sub_eq_add_neg]
    rfl
  · funext p
    show shY H _ (splitE (K := Q.x.K) (deltaIndexLevelEquiv H) yd).1 p = _
    rw [splitE_apply]
    rfl
  · funext p
    show (splitE (K := Q.x.K) (baseIndexLevelEquiv H)).symm (yk₁, (splitE (K := Q.x.K) (deltaIndexLevelEquiv H) yd).2 + _) p = _
    rw [splitE_symm_apply, splitE_apply]
    simp only [LowerLevelRowCoords, baseIndexLevelEquiv, tykLevelSplitEquiv, Equiv.coe_fn_symm_mk]
    split_ifs with hp
    · simp only [Sum.elim_inr, Pi.add_apply]
      congr 1
      exact sub_congr _ _ _ (by simp [deltaIndexLevelEquiv, tydLevelSplitEquiv]; omega) (by have := p.2; simp [deltaIndexLevelEquiv, tydLevelSplitEquiv] at *; omega)
    · rfl
  · funext p
    show (splitE (K := Q.x.K) (baseIndexLevelEquiv H)).symm (yk₂, _) p = _
    rw [splitE_symm_apply]
    simp only [LowerLevelRowCoords, baseIndexLevelEquiv, tykLevelSplitEquiv, Equiv.coe_fn_symm_mk]
    split_ifs with hp
    · simp only [Sum.elim_inr, Pi.add_apply, Pi.zero_apply, zero_add, Sig, core1, f1, f2, f3, SR]
      rw [hξ, hx, add_comm]
    · rfl
  · show y2F (Q := Q) (splitE (K := Q.x.K) (levelLastRowSumEquiv H) X).2 y₁ t ᵥ* g₂.val =
      y2F (Q := Q) (fun c => X (⟨j - 1 - r, by omega⟩, c)) y₁ t ᵥ* g₂.val
    rw [hξ]

end V
end ArtinGaloisProofs.StepLeftSideReduction
