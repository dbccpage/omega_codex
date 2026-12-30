import Gln.ArtinConjecture.GaloisFields.NumberFields.DecompositionGroups.Stabilizer
set_option autoImplicit false
set_option linter.style.haveILetI false
open NumberField DworkFamily.St
open LocalCorrespondence (lf)

theorem ArtinGalois.CharacterRestrictionTraces.decComm_holds : ArtinGalois.CharacterRestrictionTraces.DecComm := by
  unfold ArtinGalois.CharacterRestrictionTraces.DecComm
  intro F L _ _ h _ hgal u hu i hi g g₁ γ δ hγ hδ
  letI := ArtinGalois.alg h
  haveI := hgal
  have hal : ∀ x : F, ((algebraMap F L x : L) : Qb) = (x : Qb) := fun _ => rfl
  have hγF := ArtinGaloisProofs.decComm.fixF hi hγ
  have hδF := ArtinGaloisProofs.decComm.fixF hi hδ
  haveI := ArtinGaloisProofs.decComm.primeOfEmbedding_isPrime₃ (L := L) u i
  have hP := ArtinGaloisProofs.decComm.primeOfEmbedding_under (L := L) h hi
  haveI : (ArtinGaloisProofs.decComm.PI (L := L) u i).LiesOver u.asIdeal := ⟨hP.symm⟩
  haveI : (ArtinGaloisProofs.decComm.PI (L := L) u i).IsMaximal :=
    Ring.DimensionLEOne.maximalOfPrime (Ideal.ne_bot_of_liesOver_of_ne_bot u.ne_bot _) inferInstance
  have ha := ArtinGaloisProofs.decComm.R_stab hal u i γ hγF g hγ
  have hb := ArtinGaloisProofs.decComm.R_stab hal u i δ hδF g₁ hδ
  have hc := ArtinGaloisProofs.decComm.commutator_mem_inertia₂ h u.asIdeal _ hP _ _ ha hb
  have h1 := ArtinGaloisProofs.decComm.inertia_eq_one₂ h hgal u hu _ hP _ hc
  have hcF : γ * δ * γ⁻¹ * δ⁻¹ ∈ F.fixingSubgroup :=
    mul_mem (mul_mem (mul_mem hγF hδF) (inv_mem hγF)) (inv_mem hδF)
  apply (ArtinGaloisProofs.CyclicStepCharacters.R_eq_one hal ⟨_, hcF⟩).1
  rw [show (⟨γ * δ * γ⁻¹ * δ⁻¹, hcF⟩ : F.fixingSubgroup) =
      ⟨γ, hγF⟩ * ⟨δ, hδF⟩ * (⟨γ, hγF⟩ : F.fixingSubgroup)⁻¹ * (⟨δ, hδF⟩ : F.fixingSubgroup)⁻¹ from rfl,
    map_mul, map_mul, map_mul, map_inv, map_inv]
  exact h1
