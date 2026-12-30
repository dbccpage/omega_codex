import Gln.ArtinConjecture.GaloisFields.HeckeAlgebras.OperatorExistence.UniformizerRatio
import Gln.ArtinConjecture.GaloisFields.Statements.CochainOperators.ClosedForms
set_option autoImplicit false
open scoped Classical
noncomputable section
open ArtinGalois.Fam ArtinGaloisProofs.DoubleCosetSumOperator

theorem ArtinGalois.Fam.sphericalHeckeOperatorsExistAllBases_holds : ArtinGalois.Fam.SphericalHeckeOperatorsExistAllBases := by
  intro B D c W0 n 𝔞 cc _ w hw
  have hρ := coefficientModuleRep_triv hw c W0 𝔞 cc
  refine ⟨fun i _ _ => ?_, ?_⟩
  · obtain ⟨ψ, hψ⟩ := exists_isDoubleCosetOperatorOnReps (U := LevelSubgroup D n cc) (ρ := coefficientModuleRep D c W0 n 𝔞 cc)
      (Good := fun t => ∃ π, IsUnif π ∧ IsLocAt D w (Matrix.diagonal fun j => if j.val < i then π else 1) t)
      (SupportedAtPlaceSubgroup D w) hρ (fun t ⟨_, _, ht⟩ => mem_supportedAtPlaceSubgroup_iff.2 ht.2)
      (fun t t' ⟨π, hπ, ht⟩ ⟨π', hπ', ht'⟩ => ratio_mem hw (fun π (j : Fin D.N) => if j.val < i then π else 1)
        (fun π π' h h' j => by
          by_cases hj : j.val < i
          · simp only [hj, if_true]; exact ⟨unif_ne h, unif_ratio h h'⟩
          · simp [hj])
        hπ hπ' ht ht')
    exact ⟨ψ, fun π hπ t ht => hψ t ⟨π, hπ, ht⟩⟩
  · obtain ⟨ψ, hψ⟩ := exists_isDoubleCosetOperatorOnReps (U := LevelSubgroup D n cc) (ρ := coefficientModuleRep D c W0 n 𝔞 cc)
      (Good := fun t => ∃ π, IsUnif π ∧ IsLocAt D w (Matrix.diagonal fun _ => π⁻¹) t)
      (SupportedAtPlaceSubgroup D w) hρ (fun t ⟨_, _, ht⟩ => mem_supportedAtPlaceSubgroup_iff.2 ht.2)
      (fun t t' ⟨π, hπ, ht⟩ ⟨π', hπ', ht'⟩ => ratio_mem hw (fun π (_ : Fin D.N) => π⁻¹)
        (fun π π' h h' _ => ⟨inv_ne_zero (unif_ne h), by rw [inv_inv, mul_comm]; exact unif_ratio h' h⟩)
        hπ hπ' ht ht')
    exact ⟨ψ, fun π hπ t ht => hψ t ⟨π, hπ, ht⟩⟩
