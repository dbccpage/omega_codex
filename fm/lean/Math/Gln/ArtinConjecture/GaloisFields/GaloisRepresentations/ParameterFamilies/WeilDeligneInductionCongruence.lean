import Gln.ArtinConjecture.GaloisFields.Statements.LocalConstants.Propositions
set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
open NumberField IsDedekindDomain
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.ParameterInductionRestriction
open LocalCorrespondence (lf WD)
open Matrix

section iso
variable {x y : LocalCorrespondence.LF} {n m : ℕ}

theorem conj_symm {X : GL (Fin n) ℂ} {A B : Matrix (Fin n) (Fin n) ℂ} (h : A * X.val = X.val * B) :
    B * X⁻¹.val = X⁻¹.val * A := by
  rw [← Units.mul_right_inj X, ← mul_assoc, ← h, mul_assoc, X.mul_inv, mul_one, ← mul_assoc, X.mul_inv, one_mul]

theorem iso_symm {V U : WD x n} (h : V.Iso U) : U.Iso V := by
  obtain ⟨X, hN, hr⟩ := h
  exact ⟨X⁻¹, conj_symm hN, fun w => conj_symm (hr w)⟩

theorem res_congr' {e : LocalCorrespondence.Ext x y} {V V' : WD x n} {U U' : WD y n} (hV : V.Iso V') (hU : U.Iso U')
    (h : WD.IsRes e V U) : WD.IsRes e V' U' := by
  obtain ⟨A, aN, ar⟩ := hU
  obtain ⟨B, bN, br⟩ := iso_symm hV
  obtain ⟨X, xN, xr⟩ := h
  refine ⟨A * X * B, ?_, fun w' w hw => ?_⟩
  · simp only [Units.val_mul, ← mul_assoc]
    rw [aN, mul_assoc A.val, xN]
    simp only [mul_assoc]
    rw [bN]
  · simp only [Units.val_mul, ← mul_assoc]
    rw [ar, mul_assoc A.val, xr w' w hw]
    simp only [mul_assoc]
    rw [br]

theorem res_congr {e : LocalCorrespondence.Ext x y} {V V' : WD x n} {U U' : WD y n} (hV : V.Iso V') (hU : U.Iso U') :
    WD.IsRes e V U ↔ WD.IsRes e V' U' :=
  ⟨res_congr' hV hU, res_congr' (iso_symm hV) (iso_symm hU)⟩

variable {ι : Type} [Fintype ι] {z : ι → LocalCorrespondence.LF} {e : ∀ i, LocalCorrespondence.Ext x (z i)}

theorem range_conj {k : ℕ} (X : GL (Fin k) ℂ) {l : ℕ} (A : Matrix (Fin l) (Fin k) ℂ) :
    LinearMap.range (A * X.val).mulVecLin = LinearMap.range A.mulVecLin := by
  rw [Matrix.mulVecLin_mul, LinearMap.range_comp_of_range_eq_top]
  rw [LinearMap.range_eq_top]
  intro v
  exact ⟨X⁻¹.val *ᵥ v, by simp [Matrix.mulVecLin_apply, Matrix.mulVec_mulVec]⟩

theorem ind_congr' {V V' : ∀ i, WD (z i) m} {U U' : WD x n} (hV : ∀ i, (V i).Iso (V' i)) (hU : U.Iso U')
    (h : WD.IsInd e V U) : WD.IsInd e V' U' := by
  obtain ⟨Y, yN, yr⟩ := hU
  choose X xN xr using fun i => iso_symm (hV i)
  obtain ⟨hn, j, hspan, hj⟩ := h
  refine ⟨hn, fun i => Y.val * j i * (X i).val, ?_, fun i => ⟨?_, fun w' w hw => ?_⟩⟩
  · have e1 : ∀ i w, U'.ρ w * (Y.val * j i * (X i).val) = Y.val * (U.ρ w * j i) * (X i).val := fun i w => by
      rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, yr w, Matrix.mul_assoc Y.val]
    simp only [e1, range_conj, Matrix.mulVecLin_mul Y.val, LinearMap.range_comp, ← Submodule.map_iSup, hspan,
      Submodule.map_top]
    rw [LinearMap.range_eq_top]
    intro v
    exact ⟨Y⁻¹.val *ᵥ v, by simp [Matrix.mulVecLin_apply, Matrix.mulVec_mulVec]⟩
  · rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, yN, Matrix.mul_assoc Y.val, (hj i).1]
    simp only [Matrix.mul_assoc]
    rw [xN i]
  · rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, yr w, Matrix.mul_assoc Y.val, (hj i).2 w' w hw]
    simp only [Matrix.mul_assoc]
    rw [xr i]

theorem ind_congr {V V' : ∀ i, WD (z i) m} {U U' : WD x n} (hV : ∀ i, (V i).Iso (V' i)) (hU : U.Iso U') :
    WD.IsInd e V U ↔ WD.IsInd e V' U' :=
  ⟨ind_congr' hV hU, ind_congr' (fun i => iso_symm (hV i)) (iso_symm hU)⟩

theorem ind_reindex {κ : Type} [Fintype κ] {u : κ → LocalCorrespondence.LF} {f : ∀ k, LocalCorrespondence.Ext x (u k)} (σ : ι ≃ κ)
    {V : ∀ k, WD (u k) m} {U : WD x n} (h : WD.IsInd f V U) :
    WD.IsInd (fun i => f (σ i)) (fun i => V (σ i)) U := by
  obtain ⟨hn, j, hspan, hj⟩ := h
  refine ⟨hn.trans (σ.sum_comp fun k => (f k).deg * m).symm, fun i => j (σ i), ?_, fun i => hj (σ i)⟩
  rw [σ.iSup_comp (g := fun k => ⨆ w, LinearMap.range (U.ρ w * j k).mulVecLin)]
  exact hspan

end iso

end ArtinGaloisProofs.ParameterInductionRestriction
