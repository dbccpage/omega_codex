import Gln.ArtinConjecture.GaloisFields.GaloisRepresentations.WeilDeligneRestriction.SumOfCharacters
set_option autoImplicit false
open NumberField
noncomputable section
namespace ArtinGaloisProofs.locY

theorem span_cols {x : LocalCorrespondence.LF} {n : ℕ} (U : LocalCorrespondence.WD x n)
    (J : Fin 1 → Matrix (Fin n) (Fin 1) ℂ)
    (hspan : ⨆ i, ⨆ w, (U.ρ w * J i).mulVecLin.range = ⊤) :
    Submodule.span ℂ (Set.range fun g : x.W => fun i => (U.ρ g * J 0) i 0) = ⊤ := by
  rw [eq_top_iff, ← hspan]
  refine iSup_le fun i => iSup_le fun w => ?_
  rw [Matrix.range_mulVecLin, Submodule.span_le]
  rintro _ ⟨c, rfl⟩
  rw [Subsingleton.elim i 0, Subsingleton.elim c 0]
  exact Submodule.subset_span ⟨w, rfl⟩

theorem mackey {x y y' : LocalCorrespondence.LF} {n : ℕ} (j : LocalCorrespondence.Ext x y) (j' : LocalCorrespondence.Ext x y') (U : LocalCorrespondence.WD x n) (χ : LocalCorrespondence.WD y' 1)
    (hInd : LocalCorrespondence.WD.IsInd (fun _ : Fin 1 => j') (fun _ => χ) U)
    (hNorm : ArtinGalois.DeepPlaceCyclicExtension.NormalExt j)
    (hLift : ∀ w' w, j.Im w' w → ∃ w'', j'.Im w'' w)
    (hEx : ∀ w' : y.W, ∃ w, j.Im w' w)
    (U' : LocalCorrespondence.WD y n) (hR : LocalCorrespondence.WD.IsRes j U U') : ArtinGalois.SupportRestrictionCharacters.IsSumOfCharacters U' := by
  obtain ⟨-, J, hspan, hJ⟩ := hInd
  have hJ0 : ∀ w'' w, j'.Im w'' w → U.ρ w * J 0 = J 0 * χ.ρ w'' := fun w'' w h => (hJ 0).2 w'' w h
  obtain ⟨b, hb⟩ := exists_indep _ (span_cols U J hspan)
  let X : Matrix (Fin n) (Fin n) ℂ := Matrix.of fun i a => (U.ρ (b a) * J 0) i 0
  have hcol : X.col = (fun g : x.W => fun i => (U.ρ g * J 0) i 0) ∘ b := rfl
  have hU : IsUnit X := Matrix.linearIndependent_cols_iff_isUnit.1 (hcol ▸ hb)
  obtain ⟨Y, hYN, hYρ⟩ := hR
  refine isSumOfCharacters_of_diag U' (Y * hU.unit) fun w' => ?_
  obtain ⟨w, hw⟩ := hEx w'
  have key : ∀ a, ∃ c : ℂ, ∀ i, (U.ρ w * (U.ρ (b a) * J 0)) i 0 = (U.ρ (b a) * J 0) i 0 * c := fun a => by
    obtain ⟨w₁, hw₁⟩ := hNorm w' w (b a)⁻¹ hw
    rw [inv_inv] at hw₁
    obtain ⟨w'', hw''⟩ := hLift w₁ _ hw₁
    have e := hJ0 w'' _ hw''
    refine ⟨χ.ρ w'' 0 0, fun i => ?_⟩
    have e2 : U.ρ w * (U.ρ (b a) * J 0) = U.ρ (b a) * (U.ρ ((b a)⁻¹ * w * b a) * J 0) := by
      rw [map_mul, map_mul]
      simp only [← Matrix.mul_assoc]
      rw [← map_mul U.ρ (b a) (b a)⁻¹, mul_inv_cancel, map_one, Matrix.one_mul]
    have e3 : ((U.ρ (b a) * J 0 : Matrix (Fin n) (Fin 1) ℂ) * (χ.ρ w'' : Matrix (Fin 1) (Fin 1) ℂ)) i 0 =
        (U.ρ (b a) * J 0) i 0 * χ.ρ w'' 0 0 := by
      rw [Matrix.mul_apply, Fin.sum_univ_one]
    rw [e2, e, ← Matrix.mul_assoc]
    exact e3
  choose c hc using key
  refine ⟨c, ?_⟩
  rw [Units.val_mul, ← mul_assoc, hYρ w' w hw, mul_assoc, mul_assoc]
  congr 1
  ext i a
  rw [IsUnit.unit_spec, Matrix.mul_diagonal]
  have := hc a i
  simp only [Matrix.mul_apply] at this ⊢
  simpa [X, Matrix.mul_apply] using this

end ArtinGaloisProofs.locY
