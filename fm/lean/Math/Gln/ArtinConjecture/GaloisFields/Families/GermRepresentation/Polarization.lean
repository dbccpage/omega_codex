import Gln.ArtinConjecture.GaloisFields.Families.GermRepresentation.PolarizationReindexing
set_option autoImplicit false
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing ArtinGalois.Loc ArtinGalois.Lift ArtinGalois.Newton
open scoped Matrix
noncomputable section

theorem ArtinGalois.JG.impAt_pol_holds : ArtinGalois.JG.ImpAt_pol := by
  unfold ArtinGalois.JG.ImpAt_pol
  intro U V A _ _ _ hJ π hπ ρ hρ c' hc'
  letI : Algebra U.M.Y.𝕋 A := (π.toRingHom.comp (V.j.comp (V.g.comp U.M.e.toRingHom))).toAlgebra
  obtain ⟨ρY, hY, r, hres, hrep, ⟨κ, _, πκ, jκ, hs, hi, hc, hseed⟩, P, hP⟩ := hρ
  have : IsArtinianRing A := by
    have := hJ.fin
    exact IsArtinianRing.of_finite U.S.E A
  obtain ⟨Q, hQ, polarization_condition⟩ := ArtinGaloisProofs.GermPolarization.lift_polarized_of_determinant (U.hasRho.d ρY hY) πκ jκ hs hi hc r hseed hres _
    (ArtinGaloisProofs.GermPolarization.gam_F U hc') (ArtinGaloisProofs.GermPolarization.gam_E U hc')
  obtain ⟨u, rfl⟩ := hQ
  have hQ1 : (u.val).submatrix (ArtinGaloisProofs.GermPolarization.ix U.B.p) (ArtinGaloisProofs.GermPolarization.ix U.B.p) *
      ((u⁻¹).val).submatrix (ArtinGaloisProofs.GermPolarization.ix U.B.p) (ArtinGaloisProofs.GermPolarization.ix U.B.p) = 1 := by
    rw [← ArtinGaloisProofs.GermPolarization.sub_mul', Units.mul_inv, ArtinGaloisProofs.GermPolarization.sub_one']
  have hQ2 : ((u⁻¹).val).submatrix (ArtinGaloisProofs.GermPolarization.ix U.B.p) (ArtinGaloisProofs.GermPolarization.ix U.B.p) *
      (u.val).submatrix (ArtinGaloisProofs.GermPolarization.ix U.B.p) (ArtinGaloisProofs.GermPolarization.ix U.B.p) = 1 := by
    rw [← ArtinGaloisProofs.GermPolarization.sub_mul', Units.inv_mul, ArtinGaloisProofs.GermPolarization.sub_one']
  refine ⟨P * (⟨_, _, hQ1, hQ2⟩ : GL (Fin U.B.p) A) * inverseTranspose₆ P⁻¹, fun g hg => ?_⟩
  have hm := ArtinGaloisProofs.GermPolarization.ofSeq_mem_kF_of_mem_GU U hg
  have hm' := ArtinGaloisProofs.GermPolarization.ofSeq_conj_mem_kF_of_mem_GU U hc' hg
  refine ArtinGaloisProofs.GermPolarization.step P _ _ ((r ⟨_, hm'⟩).submatrix (ArtinGaloisProofs.GermPolarization.ix U.B.p) (ArtinGaloisProofs.GermPolarization.ix U.B.p))
    ((r (⟨_, hm⟩⁻¹)).submatrix (ArtinGaloisProofs.GermPolarization.ix U.B.p) (ArtinGaloisProofs.GermPolarization.ix U.B.p)) hQ1 hQ2 (ρ g) _ (hP _ hm') ?_ ?_
  · apply ArtinGaloisProofs.GermPolarization.inv_val_eq
    rw [hP _ hm]
    have h1 : (r ⟨_, hm⟩).submatrix (ArtinGaloisProofs.GermPolarization.ix U.B.p) (ArtinGaloisProofs.GermPolarization.ix U.B.p) *
        (r (⟨_, hm⟩⁻¹)).submatrix (ArtinGaloisProofs.GermPolarization.ix U.B.p) (ArtinGaloisProofs.GermPolarization.ix U.B.p) = 1 := by
      rw [← ArtinGaloisProofs.GermPolarization.sub_mul', ← map_mul, mul_inv_cancel, map_one, ArtinGaloisProofs.GermPolarization.sub_one']
    have h2 : (P⁻¹).val * P.val = 1 := Units.inv_mul P
    change P.val * (r ⟨_, hm⟩).submatrix (ArtinGaloisProofs.GermPolarization.ix U.B.p) (ArtinGaloisProofs.GermPolarization.ix U.B.p) * (P⁻¹).val *
      (P.val * (r (⟨_, hm⟩⁻¹)).submatrix (ArtinGaloisProofs.GermPolarization.ix U.B.p) (ArtinGaloisProofs.GermPolarization.ix U.B.p) * (P⁻¹).val) = 1
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc (P⁻¹).val P.val, h2, Matrix.one_mul, ← Matrix.mul_assoc _ _ (P⁻¹).val, h1,
      Matrix.one_mul, Units.mul_inv]
  · rw [← ArtinGaloisProofs.GermPolarization.sub_mul', polarization_condition ⟨_, hm⟩ ⟨_, hm'⟩ (ArtinGaloisProofs.GermPolarization.conj_seq U hc' g), ArtinGaloisProofs.GermPolarization.sub_mul',
      Matrix.transpose_submatrix]
