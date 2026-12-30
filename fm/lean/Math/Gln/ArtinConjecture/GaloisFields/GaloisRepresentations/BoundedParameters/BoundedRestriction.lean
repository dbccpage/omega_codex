import Gln.ArtinConjecture.GaloisFields.Statements.RamifiedPlaces.LocalLanglandsHypotheses
set_option autoImplicit false
open NumberField
noncomputable section
namespace ArtinGaloisProofs.locCons

theorem isRestriction_of_iso {x y : LocalCorrespondence.LF} {n : ℕ} {j : LocalCorrespondence.Ext x y} {V V' : LocalCorrespondence.WD x n} {U : LocalCorrespondence.WD y n}
    (hR : ArtinGalois.SupportRestrictionCharacters.IsResS j V U) (hI : LocalCorrespondence.WD.Iso V' V) : ArtinGalois.SupportRestrictionCharacters.IsResS j V' U := by
  obtain ⟨X, hX⟩ := hR
  obtain ⟨Y, -, hY⟩ := hI
  refine ⟨X * Y, fun w' w hw => ?_⟩
  rw [Units.val_mul, ← Matrix.mul_assoc, hX w' w hw, Matrix.mul_assoc, hY w, Matrix.mul_assoc]

theorem entry_bd {n : ℕ} (P A Q : Matrix (Fin n) (Fin n) ℂ) (C : ℝ) (hA : ∀ i j, ‖A i j‖ ≤ C) (i j : Fin n) :
    ‖(P * A * Q) i j‖ ≤ (∑ k, ∑ l, ‖P i k‖ * ‖Q l j‖) * C := by
  simp only [Matrix.mul_apply]
  calc ‖∑ l, (∑ k, P i k * A k l) * Q l j‖ ≤ ∑ l, ‖(∑ k, P i k * A k l) * Q l j‖ := norm_sum_le _ _
    _ ≤ ∑ l, (∑ k, ‖P i k‖ * C) * ‖Q l j‖ := by
        gcongr with l
        rw [norm_mul]
        refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
        calc ‖∑ k, P i k * A k l‖ ≤ ∑ k, ‖P i k * A k l‖ := norm_sum_le _ _
          _ ≤ ∑ k, ‖P i k‖ * C := by
              gcongr with k
              rw [norm_mul]
              exact mul_le_mul_of_nonneg_left (hA k l) (norm_nonneg _)
    _ = (∑ k, ∑ l, ‖P i k‖ * ‖Q l j‖) * C := by
        simp only [Finset.sum_mul]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => ?_
        ring

theorem bdd_res {x y : LocalCorrespondence.LF} {n : ℕ} {j : LocalCorrespondence.Ext x y} {V : LocalCorrespondence.WD x n} {U : LocalCorrespondence.WD y n}
    (hV : ArtinGalois.BoundedStepLemmas.HasBoundedWeilImage V) (hIm : ∀ w' : y.W, ∃ w : x.W, j.Im w' w) (hR : ArtinGalois.SupportRestrictionCharacters.IsResS j V U) :
    ArtinGalois.BoundedStepLemmas.HasBoundedWeilImage U := by
  obtain ⟨C, hC⟩ := hV
  obtain ⟨X, hX⟩ := hR
  refine ⟨(∑ i, ∑ j, (∑ k, ∑ l, ‖X.val i k‖ * ‖(X⁻¹ : GL (Fin n) ℂ).val l j‖)) * max C (0 : ℝ), fun w' i i' => ?_⟩
  obtain ⟨w, hw⟩ := hIm w'
  have hU : U.ρ w' = X.val * V.ρ w * (X⁻¹ : GL (Fin n) ℂ).val := by
    rw [← hX w' w hw, Matrix.mul_assoc, ← Units.val_mul, mul_inv_cancel, Units.val_one, Matrix.mul_one]
  rw [hU]
  have hC0 : (0 : ℝ) ≤ max C 0 := le_max_right _ _
  refine (entry_bd _ _ _ (max C 0) (fun a b => (hC w a b).trans (le_max_left _ _)) i i').trans ?_
  refine mul_le_mul_of_nonneg_right ?_ hC0
  have h1 := Finset.single_le_sum (f := fun b => ∑ k, ∑ l, ‖X.val i k‖ * ‖(X⁻¹ : GL (Fin n) ℂ).val l b‖)
      (fun b _ => by positivity) (Finset.mem_univ i')
  have h2 := Finset.single_le_sum (f := fun a => ∑ b, ∑ k, ∑ l, ‖X.val a k‖ * ‖(X⁻¹ : GL (Fin n) ℂ).val l b‖)
      (fun a _ => by positivity) (Finset.mem_univ i)
  exact h1.trans h2

end ArtinGaloisProofs.locCons
