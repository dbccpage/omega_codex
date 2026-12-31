import Gln.ArtinConjecture.GaloisFields.TraceFormula.OrbitBoundedness.SecondBlockInverse
set_option autoImplicit false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option maxHeartbeats 800000
open NumberField IsDedekindDomain MeasureTheory Matrix Filter
open scoped Classical ComplexConjugate Topology
noncomputable section
namespace ArtinGaloisProofs.OrbitMatrixBounds
open ArtinGalois.EllipticWhittakerLocal LocalCorrespondence LocalCorrespondence.LF ArtinGaloisProofs.SplitOrbitalJointIntegrability
variable {F k : Type} [Field F] [NumberField F] [Field k] [NumberField k] [Algebra F k]
variable {G : ArtinGalois.EllipticWhittakerLocal.Glob F k} (Q : QS G)

theorem B_rows (n r j : ℕ) (hn : 2 * r < n) (hj : r ≤ j) (hjn : j < n) (a₂ : Matrix (Fin r) (Fin r) Q.x.K)
    (p : SplitSectionParameters Q n r j) (N : Matrix (Fin n) (Fin n) Q.x.K) (i : Fin n) (hi : j ≤ i.val) (c : Fin n) :
    (Q.splitBlockSectionMatrix n r j 0 0 p.2.2.2.1 (fun _ => 0) * N) i c = (SectionRightFactor Q n r j a₂ p * N) i c := by
  rw [SectionRightFactor, QS.factoredUnipotentSection, Matrix.mul_assoc, Matrix.mul_assoc, Matrix.mul_apply, Matrix.mul_apply]
  refine Finset.sum_congr rfl fun t _ => ?_
  by_cases ht : t.val < r
  · rw [Y_zero_lt Q n r j hn hj hjn _ i t (by omega), zero_mul, zero_mul]
  · have h1 : ∀ c', Q.nZS n r j p.2.2.2.2 t c' = if t = c' then 1 else 0 := fun c' => by
      simp only [QS.nZS, Matrix.of_apply]
      split_ifs <;> first | rfl | (exfalso; omega) | (exfalso; simp only [Fin.ext_iff] at *; omega) | simp_all
    have h2 : ∀ c', upperLeftBlockEmbed n a₂ t c' = if t = c' then 1 else 0 := fun c' => by
      simp only [upperLeftBlockEmbed, Matrix.of_apply]
      split_ifs <;> first | rfl | (exfalso; omega) | (exfalso; simp only [Fin.ext_iff] at *; omega) | simp_all
    rw [mul_apply_of_row_eq_single h1 c, mul_apply_of_row_eq_single h2 c]

theorem key (n r j : ℕ) (hn : 2 * r < n) (hj : r ≤ j) (hjn : j < n) (a₁ a₂ : Matrix (Fin r) (Fin r) Q.x.K)
    (h1 : IsUnit a₁.det) (h2 : IsUnit a₂.det) (U : QL.Tri (j + r - n + 1) → Q.x.K) (p : SplitSectionParameters Q n r j)
    (i c : Fin n) (hi : j ≤ i.val) (hc : c.val < r) :
    (Q.splitBlockSectionMatrix n r j 0 0 p.2.2.2.1 (fun _ => 0) * ((sM Q n r j a₁ a₂ U p)⁻¹ * upperLeftBlockEmbed n a₁⁻¹)) i c =
      -(2 * Q.dv * Q.e.f (Q.shiftedIndicatorMatrix n r j ⟨i.val - r, by omega⟩ ⟨c.val, hc⟩)) := by
  have hrn : r ≤ n := by omega
  have hA : IsUnit (SectionLeftFactor Q n r j a₁ U p).det := by
    rw [det_sectionLeftFactor Q n r j hrn hj]; exact isUnit_iff_ne_zero.2 (det_upperLeftBlockEmbed_ne_zero hrn _ h1)
  have hB : IsUnit (SectionRightFactor Q n r j a₂ p).det := by
    rw [SectionRightFactor, det_mul, factoredUnipotentSection_det Q n r j hj, one_mul]; exact isUnit_iff_ne_zero.2 (det_upperLeftBlockEmbed_ne_zero hrn _ h2)
  have e1 : SectionRightFactor Q n r j a₂ p * (sM Q n r j a₁ a₂ U p)⁻¹ = (Q.sX n r (Q.shiftedIndicatorMatrix n r j))⁻¹ * SectionLeftFactor Q n r j a₁ U p := by
    rw [sM, Matrix.mul_inv_rev, Matrix.mul_inv_rev, Matrix.nonsing_inv_nonsing_inv _ hA, ← Matrix.mul_assoc,
      Matrix.mul_nonsing_inv _ hB, Matrix.one_mul]
  have e2 : SectionLeftFactor Q n r j a₁ U p * upperLeftBlockEmbed n a₁⁻¹ =
      Q.factoredUnipotentSection n r j p.1 p.2.1 p.2.2.1.1 p.2.2.1.2 * upperLeftBlockEmbed n (Q.upperLeftEmbedSplit (j + r - n + 1) r (Q.uT U)) := by
    rw [SectionLeftFactor, Matrix.mul_assoc, ← upperLeftBlockEmbed_mul₄ hrn, Matrix.mul_assoc, Matrix.mul_nonsing_inv _ h1, Matrix.mul_one]
  rw [← Matrix.mul_assoc, rowEq (B_rows Q n r j hn hj hjn a₂ p _ i hi) c, e1, Matrix.mul_assoc, e2, lowerLeftUnipotent_inv,
    Matrix.mul_apply, Finset.sum_eq_single c]
  · have hic : i ≠ c := fun e => by subst e; omega
    rw [G_top Q n r j hj _ _ _ _ _ c c hc hc, E_diag]
    simp only [Tm, Matrix.of_apply, if_neg hic, dif_pos (And.intro (by omega : r ≤ i.val) hc), mul_one]
  · intro t _ htc
    by_cases hti : t = i
    · subst hti; rw [G_low Q n r j hj _ _ _ _ _ t c hi hc, mul_zero]
    · by_cases ht : t.val < r
      · rw [G_top Q n r j hj _ _ _ _ _ t c ht hc]
        simp only [Tm, Matrix.of_apply, if_neg (Ne.symm hti), dif_pos (And.intro (by omega : r ≤ i.val) ht), QS.shiftedIndicatorMatrix]
        split_ifs with he
        · rw [E_off Q r (j + r - n + 1) _ ⟨t.val, ht⟩ ⟨c.val, hc⟩ (by simp only [Fin.val_mk] at he ⊢; omega)
            (fun e => htc (Fin.ext (by simpa using congrArg Fin.val e))), mul_zero]
        · rw [map_zero, mul_zero, neg_zero, zero_mul]
      · have hh : ¬ (r ≤ i.val ∧ t.val < r) := fun h => ht h.2
        simp only [Tm, Matrix.of_apply, if_neg (Ne.symm hti), dif_neg hh, zero_mul]
  · simp

end ArtinGaloisProofs.OrbitMatrixBounds
