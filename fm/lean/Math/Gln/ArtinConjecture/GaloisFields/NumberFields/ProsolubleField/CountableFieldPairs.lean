import Gln.ArtinConjecture.GaloisFields.NumberFields.ProsolubleField.DiagonalEnumeration

set_option autoImplicit false

open DworkFamily.St ArtinGalois.Data

noncomputable section
namespace ArtinGaloisProofs.b1_omega

instance countable_algebraicNumbers : Countable Qb := by
  have h := Algebraic.countable ℚ Qb
  have : {x : Qb | IsAlgebraic ℚ x} = Set.univ := Set.eq_univ_of_forall fun x => Algebra.IsAlgebraic.isAlgebraic x
  rw [this] at h
  exact Set.countable_univ_iff.mp h

theorem fd_eq_adjoin (K : Fld) [FiniteDimensional ℚ K] : ∃ s : Finset Qb, IntermediateField.adjoin ℚ (s : Set Qb) = K :=
  IntermediateField.essFiniteType_iff.mp inferInstance

theorem fieldPairEnumeration_holds : FieldPairEnumeration := by
  obtain ⟨f, hf⟩ := exists_surjective_nat (Finset Qb × Finset Qb)
  refine ⟨fun k => (IntermediateField.adjoin ℚ ((f k).1 : Set Qb), IntermediateField.adjoin ℚ ((f k).2 : Set Qb)), ?_⟩
  intro F' F'' h1 h2
  obtain ⟨s, hs⟩ := fd_eq_adjoin F'
  obtain ⟨s', hs'⟩ := fd_eq_adjoin F''
  obtain ⟨k, hk⟩ := hf (s, s')
  exact ⟨k, by simp [hk, hs, hs']⟩

end ArtinGaloisProofs.b1_omega
