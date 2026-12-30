import Gln.ArtinConjecture.GaloisFields.LFunctions.LocalConverse.IrreducibleTensorInvariants
import Gln.Functoriality.Statements.PadicGroups.LocalLanglands.Part03
import Gln.Functoriality.Statements.PadicGroups.LocalLanglands.Part02
import Gln.Functoriality.Statements.Assembly.LocalLanglands.Main
set_option autoImplicit false
open LocalCorrespondence LocalCorrespondence.LF Matrix
noncomputable section
namespace ArtinGaloisProofs.LocalConverseTensorDual
variable {x : LF} {n m : ℕ}

theorem exists_isTensor_weilDeligne (V : WD x n) (W : WD x m) : ∃ U : WD x (n * m), V.IsTensorProductWD W U := by
  obtain ⟨M⟩ := LocalCorrespondence.Fin0.modelNonempty_holds x
  exact ⟨WeilDeligneDictionary.WeilDeligneTensorProduct.U0 M V W, (WeilDeligneDictionary.Fin1.parameterTensorCompat_holds x M n m _ V W _).2 (WeilDeligneDictionary.WeilDeligneTensorProduct.par_U0 _ _ _)⟩

theorem dual_ex (V : WD x n) : ∃ U : WD x n, V.IsDual U := by
  obtain ⟨M⟩ := LocalCorrespondence.Fin0.modelNonempty_holds x
  exact ⟨WeilDeligneDictionary.WeilDeligneDualParameter.dualWeilDeligne V, (WeilDeligneDictionary.Fin1.pDual x M n V _).2 (WeilDeligneDictionary.WeilDeligneDualParameter.par_dualWD_eq_dualP _ _)⟩

theorem isTensor_of_iso_left {l : ℕ} {V V' : WD x n} {W : WD x m} {U : WD x l} (hV : V.Iso V') (h : V.IsTensorProductWD W U) :
    V'.IsTensorProductWD W U := by
  obtain ⟨X, hN, hρ⟩ := hV
  obtain ⟨hl, t, hs, ht⟩ := h
  have key : ∀ A B : Mat n, A * X.val = X.val * B →
      ∀ a, (↑X⁻¹ : Mat n) *ᵥ (A *ᵥ a) = B *ᵥ ((↑X⁻¹ : Mat n) *ᵥ a) := by
    intro A B e a
    simp only [Matrix.mulVec_mulVec]
    congr 1
    calc (↑X⁻¹ : Mat n) * A = ↑X⁻¹ * (A * X.val) * ↑X⁻¹ := by simp [mul_assoc]
      _ = _ := by rw [e, ← mul_assoc (↑X⁻¹ : Mat n), Units.inv_mul, one_mul]
  refine ⟨hl, t.comp (Matrix.mulVecLin (↑X⁻¹ : Mat n)), ?_, fun a b => ⟨?_, fun w => ?_⟩⟩
  · rw [← hs]
    congr 1
    ext c
    constructor
    · rintro ⟨a, b, rfl⟩; exact ⟨_, b, rfl⟩
    · rintro ⟨a, b, rfl⟩; exact ⟨X.val *ᵥ a, b, by simp [Matrix.mulVec_mulVec]⟩
  · simp only [LinearMap.comp_apply, Matrix.mulVecLin_apply]
    rw [key _ _ hN, (ht _ _).1]
  · simp only [LinearMap.comp_apply, Matrix.mulVecLin_apply]
    rw [key _ _ (hρ w), (ht _ _).2 w]

theorem iso_irr {V V' : WD x n} (h : V.Iso V') (h' : V'.Irr) : V.Irr := by
  obtain ⟨X, -, hρ⟩ := h
  refine ⟨h'.1, fun S hS => ?_⟩
  have inj : Function.Injective (Matrix.mulVecLin X.val) := fun a b e => by
    have := congrArg ((↑X⁻¹ : Mat n) *ᵥ ·) e
    simpa [Matrix.mulVec_mulVec] using this
  have sur : Function.Surjective (Matrix.mulVecLin X.val) := LinearMap.injective_iff_surjective.1 inj
  have := h'.2 (S.map (Matrix.mulVecLin X.val)) (by
    rintro w _ ⟨a, ha, rfl⟩
    refine ⟨_, hS w a ha, ?_⟩
    simp only [Matrix.mulVecLin_apply, Matrix.mulVec_mulVec, hρ w])
  rcases this with e | e
  · left; exact Submodule.map_injective_of_injective inj (by rw [e, Submodule.map_bot])
  · right; exact Submodule.map_injective_of_injective inj (by rw [e, Submodule.map_top, LinearMap.range_eq_top.2 sur])

theorem sc_generic (D : Ms x) (σ : Irr x n) (hn : 0 < n) (hs : σ.SC) : σ.Generic :=
  (LocalCorrespondence.generic_induced_data_holds.gen x n σ D.ψ D.cont D.ne).2
    (LocalHarmonicAnalysis.Ja.sc_gen D.cont D.ne ⟨hn, LocalCorrespondence.generic_induced_data_holds.good x n σ, (LocalCorrespondence.generic_induced_data_holds.sc x n σ).1 hs⟩)

theorem iso_symm {V U : WD x n} (h : V.Iso U) : U.Iso V := by
  obtain ⟨X, hN, hρ⟩ := h
  have key : ∀ A B : Mat n, A * X.val = X.val * B → B * (↑X⁻¹ : Mat n) = ↑X⁻¹ * A := by
    intro A B e
    calc B * (↑X⁻¹ : Mat n) = ↑X⁻¹ * (X.val * B) * ↑X⁻¹ := by simp [← mul_assoc]
      _ = _ := by rw [← e]; simp [mul_assoc]
  exact ⟨X⁻¹, key _ _ hN, fun w => key _ _ (hρ w)⟩

theorem iso_trans {V U W : WD x n} (h : V.Iso U) (h' : U.Iso W) : V.Iso W := by
  obtain ⟨X, hN, hρ⟩ := h
  obtain ⟨Y, hN', hρ'⟩ := h'
  refine ⟨Y * X, ?_, fun w => ?_⟩
  · rw [Units.val_mul, ← mul_assoc, hN', mul_assoc, hN, mul_assoc]
  · rw [Units.val_mul, ← mul_assoc, hρ' w, mul_assoc, hρ w, mul_assoc]

theorem locConv (hC : LocalCorrespondence.Checks) : ArtinGalois.LocalGlobalCompatibilityInputs.LocConv := by
  intro a ε r hL x D n V V' Φ h2 hV hV' hΦ _ hγ
  have R := hL.2.2
  obtain ⟨σ, hσ⟩ := R.surj x n V
  obtain ⟨σ', hσ'⟩ := R.surj x n V'
  have hsc := (R.sc x n σ (by omega)).2 (iso_irr hσ hV)
  have hsc' := (R.sc x n σ' (by omega)).2 (iso_irr hσ' hV')
  have C := hC.2.2.2.2
  refine iso_trans (iso_symm hσ) (iso_trans ((R.inj x n σ σ').1 ?_) hσ')
  refine (C x D n σ hsc).2 σ' h2 hsc' fun m τ hm0 hm hτ => ?_
  have gτ := sc_generic D τ hm0 hτ
  have gσ := sc_generic D σ (by omega) hsc
  have gσ' := sc_generic D σ' (by omega) hsc'
  obtain ⟨U, hU⟩ := exists_isTensor_weilDeligne (r x n σ) (r x m τ)
  obtain ⟨U', hU'⟩ := exists_isTensor_weilDeligne (r x n σ') (r x m τ)
  obtain ⟨Ud, hUd⟩ := dual_ex U
  obtain ⟨Ud', hUd'⟩ := dual_ex U'
  have le := R.pair x D n m σ τ U Ud Φ hm0 gσ gτ hU hUd hΦ
  have le' := R.pair x D n m σ' τ U' Ud' Φ hm0 gσ' gτ hU' hUd' hΦ
  have tU := isTensor_of_iso_left hσ hU
  have tU' := isTensor_of_iso_left hσ' hU'
  have l1 : U.WeilDeligneLFactorInv Φ = 1 := funext (inverseLFactor_eq_one_of_inv_eq_bot U Φ (tensor_inv_eq_bot_of_irreducible_of_lt hV hm tU Φ hΦ))
  have l2 : Ud.WeilDeligneLFactorInv Φ = 1 := funext (inverseLFactor_eq_one_of_inv_eq_bot Ud Φ (dual_inv hV hm tU hUd Φ hΦ))
  have l3 : U'.WeilDeligneLFactorInv Φ = 1 := funext (inverseLFactor_eq_one_of_inv_eq_bot U' Φ (tensor_inv_eq_bot_of_irreducible_of_lt hV' hm tU' Φ hΦ))
  have l4 : Ud'.WeilDeligneLFactorInv Φ = 1 := funext (inverseLFactor_eq_one_of_inv_eq_bot Ud' Φ (dual_inv hV' hm tU' hUd' Φ hΦ))
  have he : U.eps ε Φ D.ψ = U'.eps ε Φ D.ψ := funext fun s => by
    have := hγ m (r x m τ) U U' Ud Ud' hm ((R.sc x m τ hm0).1 hτ) tU tU' hUd hUd' s
    simpa [l1, l2, l3, l4] using this
  rw [l1, l2] at le
  rw [l3, l4, ← he] at le'
  exact ⟨_, le, le'⟩

end ArtinGaloisProofs.LocalConverseTensorDual

theorem ArtinGalois.ComparisonReductions.nLocConv_holds : ArtinGalois.ComparisonReductions.NLocConv := by
  unfold ArtinGalois.ComparisonReductions.NLocConv ArtinGalois.LocalConstantReductions.NLocConv
  intro _ _ _ hC
  exact ArtinGaloisProofs.LocalConverseTensorDual.locConv hC
