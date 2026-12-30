import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.SupercuspidalWeights.MemberForms
set_option autoImplicit false
namespace ArtinGaloisProofs.PureDataAtPlaces

theorem wd_dual_iso {x : LocalCorrespondence.LF} {n : ℕ} {V U U' : LocalCorrespondence.WD x n} (h : V.IsDual U) (h' : V.IsDual U') : U.Iso U' := by
  obtain ⟨B, hN, hρ⟩ := h
  obtain ⟨B', hN', hρ'⟩ := h'
  refine ⟨B'⁻¹ * B, ?_, fun w => ?_⟩
  · have e1 : (B : Matrix (Fin n) (Fin n) ℂ) * U.N = -(Matrix.transpose V.N * B) := by rw [hN, neg_neg]
    have e2 : U'.N = -((↑B'⁻¹ : Matrix (Fin n) (Fin n) ℂ) * (Matrix.transpose V.N * B')) := by
      rw [hN', mul_neg, neg_neg, ← mul_assoc, ← Units.val_mul, inv_mul_cancel, Units.val_one, one_mul]
    rw [Units.val_mul, mul_assoc, e1, e2]
    simp only [neg_mul, mul_neg, neg_inj, mul_assoc]
    rw [← mul_assoc (B' : Matrix (Fin n) (Fin n) ℂ), ← Units.val_mul, mul_inv_cancel, Units.val_one, one_mul]
  · set P' := Matrix.transpose (V.ρ w⁻¹)
    have hPP : P' * Matrix.transpose (V.ρ w) = 1 := by
      rw [← Matrix.transpose_mul, ← map_mul, mul_inv_cancel, map_one, Matrix.transpose_one]
    have e1 : (B : Matrix (Fin n) (Fin n) ℂ) * U.ρ w = P' * B := by
      have := congrArg (P' * ·) (hρ w)
      simpa only [← mul_assoc, hPP, one_mul] using this
    have e2 : (B' : Matrix (Fin n) (Fin n) ℂ) * U'.ρ w = P' * B' := by
      have := congrArg (P' * ·) (hρ' w)
      simpa only [← mul_assoc, hPP, one_mul] using this
    have e3 : U'.ρ w = ↑B'⁻¹ * (P' * B') := by
      rw [← e2, ← mul_assoc, ← Units.val_mul, inv_mul_cancel, Units.val_one, one_mul]
    rw [Units.val_mul, mul_assoc _ (B : Matrix (Fin n) (Fin n) ℂ), e1, e3]
    simp only [mul_assoc]
    rw [← mul_assoc (B' : Matrix (Fin n) (Fin n) ℂ), ← Units.val_mul, mul_inv_cancel, Units.val_one, one_mul]

theorem dual_uniq (hT : ArtinGalois.AutomorphicAnalyticInputs.Tree) {x : LocalCorrespondence.LF} {n : ℕ} {σ τ τ' : LocalCorrespondence.Irr x n} (h : σ.IsDual τ) (h' : σ.IsDual τ') :
    τ.Iso τ' := by
  obtain ⟨a, ε, r, hL⟩ := hT.llc.2.2.1
  have hI := hL.2.2
  exact (hI.inj x n τ τ').2 (wd_dual_iso (hI.dual x n σ τ h) (hI.dual x n σ τ' h'))

theorem loc_iso (hT : ArtinGalois.AutomorphicAnalyticInputs.Tree) {F : Type} [Field F] [NumberField F] (f : RamanujanSelberg.Form F) (w : RamanujanSelberg.Pl F)
    {σ σ' : LocalCorrespondence.Irr (LocalCorrespondence.lf w) f.n} (hl : ArtinGalois.Aut.Loc w f.φ σ) (hl' : ArtinGalois.Aut.Loc w f.φ σ') : σ.Iso σ' := by
  obtain ⟨a, ε, r, hL⟩ := hT.llc.2.2.1
  exact ((hT.compF a ε r hL F f hl.1).1 w).2 σ σ' hl hl'

end ArtinGaloisProofs.PureDataAtPlaces
