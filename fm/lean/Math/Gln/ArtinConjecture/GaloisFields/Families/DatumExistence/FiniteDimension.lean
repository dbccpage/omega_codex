import Gln.ArtinConjecture.GaloisFields.Families.DatumExistence.SamePlace
set_option autoImplicit false
open NumberField
open DworkFamily.St (Fld Qb Zb AbsGaloisRat Gal)
open ArtinGalois.Data
noncomputable section
namespace ArtinGaloisProofs.F0_join

instance galQb : IsGalois ℚ Qb := { to_isSeparable := inferInstance, to_normal := IsAlgClosure.normal ℚ Qb }

theorem le_of_gal {A B : Fld} (h : Gal B ≤ Gal A) : A ≤ B := by
  intro x hx
  rw [← InfiniteGalois.fixedField_fixingSubgroup B]
  rw [IntermediateField.mem_fixedField_iff]
  intro g hg
  exact (h hg) ⟨x, hx⟩

theorem fd_of_le {A B : Fld} (h : A ≤ B) [FiniteDimensional ℚ B] : FiniteDimensional ℚ A :=
  Module.Finite.of_injective (IntermediateField.inclusion h).toLinearMap (IntermediateField.inclusion h).injective

section
variable {p : ℕ} [Fact p.Prime] {d1 : I1} {d2 : I2 d1} {d3 : I3 p d1 d2} {d4 : I4 d3} {d5 : I5 d4}

theorem field_le_overfield_datum (d6 : I6 d5) : d6.M ≤ d6.Mt := by
  apply le_of_gal
  intro g hg
  rw [d6.hMt] at hg
  rw [d6.hM]
  exact ⟨hg.1, hg.2.1⟩

theorem finiteDimensional_Mt₄ (d6 : I6 d5) (h : d6.Claims) : FiniteDimensional ℚ d6.Mt := h.1.1.2.1

theorem fd_M (d6 : I6 d5) (h : d6.Claims) : FiniteDimensional ℚ d6.M := by
  have := finiteDimensional_Mt₄ d6 h
  exact fd_of_le (field_le_overfield_datum d6)
end

end ArtinGaloisProofs.F0_join
