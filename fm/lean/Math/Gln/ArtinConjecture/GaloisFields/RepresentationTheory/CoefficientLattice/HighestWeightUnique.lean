import Gln.ArtinConjecture.GaloisFields.RepresentationTheory.CoefficientLattice.FieldTransport
set_option autoImplicit false
open Matrix
noncomputable section

theorem ArtinGalois.CoefficientLatticeShape.hWUniq_holds : ArtinGalois.CoefficientLatticeShape.HighestWeightUniquePadic := by
  unfold ArtinGalois.CoefficientLatticeShape.HighestWeightUniquePadic
  intro p _ N d d' a ξ ξ' h h'
  obtain ⟨s⟩ := ArtinGaloisProofs.CoefficientLatticeFieldTransport.exists_iso p
  obtain ⟨T, T', hTT', hT'T, hT⟩ :=
    UnitaryBaseChange.ClozelConjugateForm.hwu N d d' a _ _ (ArtinGaloisProofs.CoefficientLatticeFieldTransport.isHW_tr_of_isHW s h) (ArtinGaloisProofs.CoefficientLatticeFieldTransport.isHW_tr_of_isHW s h')
  have key : ∀ g, ArtinGaloisProofs.CoefficientLatticeFieldTransport.tr s ξ g * T' = T' * ArtinGaloisProofs.CoefficientLatticeFieldTransport.tr s ξ' g := fun g => by
    calc ArtinGaloisProofs.CoefficientLatticeFieldTransport.tr s ξ g * T' = T' * T * ArtinGaloisProofs.CoefficientLatticeFieldTransport.tr s ξ g * T' := by rw [hT'T, Matrix.one_mul]
      _ = T' * (T * ArtinGaloisProofs.CoefficientLatticeFieldTransport.tr s ξ g) * T' := by simp only [Matrix.mul_assoc]
      _ = T' * ArtinGaloisProofs.CoefficientLatticeFieldTransport.tr s ξ' g * (T * T') := by rw [hT g]; simp only [Matrix.mul_assoc]
      _ = T' * ArtinGaloisProofs.CoefficientLatticeFieldTransport.tr s ξ' g := by rw [hTT', Matrix.mul_one]
  have back : ∀ {m : ℕ} (M : Matrix (Fin m) (Fin m) ℂ_[p]), (M.map s).map s.symm = M := fun M => by
    ext i j; simp
  refine ⟨T'.map s.symm, T.map s.symm, ?_, ?_, fun g => ?_⟩
  · rw [show T'.map s.symm * T.map s.symm = (T'.map s.symm.toRingHom) * (T.map s.symm.toRingHom) from rfl,
      ← Matrix.map_mul, hT'T]
    exact Matrix.map_one _ (map_zero _) (map_one _)
  · rw [show T.map s.symm * T'.map s.symm = (T.map s.symm.toRingHom) * (T'.map s.symm.toRingHom) from rfl,
      ← Matrix.map_mul, hTT']
    exact Matrix.map_one _ (map_zero _) (map_one _)
  · have e := congrArg (fun M => M.map s.symm.toRingHom) (key (GeneralLinearGroup.map s.toRingHom g))
    simp only [Matrix.map_mul, ArtinGaloisProofs.CoefficientLatticeFieldTransport.tr_apply, ArtinGaloisProofs.CoefficientLatticeFieldTransport.map_map_gl] at e
    rw [show ((ξ g).map s).map s.symm.toRingHom = ξ g from back _,
      show ((ξ' g).map s).map s.symm.toRingHom = ξ' g from back _] at e
    exact e
