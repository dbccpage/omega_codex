import Gln.ArtinConjecture.GaloisFields.HeckeAlgebras.AuxiliaryOperators.Compatibility
set_option autoImplicit false
open scoped Classical
noncomputable section
open ArtinGalois.Fam ArtinGaloisProofs.AuxiliaryPlaceOperator CategoryTheory

theorem ArtinGaloisProofs.AuxiliaryPlaceOperator.positiveOperatorsExist_of (hEU : EUnif) (hRO : ResOne) {B : Base} : PositiveOperatorsExist (B := B) := by
  intro D c W0 n 𝔞 cc hop w0 hw0
  have key : ∀ k : ℕ, ∃ ψ, IsPosK D (LevelSubgroup D n cc) (coefficientModuleRep D c W0 n 𝔞 cc) w0 k (positiveMonoidAction D c W0 n 𝔞) ψ := by
    intro k
    by_cases hex : ∃ t, Good D w0 k t
    · obtain ⟨t0, ht0⟩ := hex
      obtain ⟨ψ, hψ⟩ := exists_isDoubleCosetOperator_of_compatible (cmp hEU hRO hop hw0 k ht0)
      refine ⟨ψ, fun n' j hj e he t ht => ?_⟩
      rw [t_unique hEU ⟨n', j, hj, e, he, ht⟩ ht0]
      exact hψ
    · exact ⟨𝟙 _, fun n' j hj e he t ht => absurd ⟨t, n', j, hj, e, he, ht⟩ hex⟩
  exact ⟨fun i hi => (key i).imp fun ψ h => ⟨hi, h⟩, fun i hi => (key _).imp fun ψ h => ⟨hi, h⟩, key _⟩

theorem ArtinGalois.Fam.positiveOperatorsOfResidueDegreeOne_holds : ArtinGalois.Fam.PositiveOperatorsOfResidueDegreeOne := fun hEU hRO B => ArtinGaloisProofs.AuxiliaryPlaceOperator.positiveOperatorsExist_of hEU hRO (B := B)
