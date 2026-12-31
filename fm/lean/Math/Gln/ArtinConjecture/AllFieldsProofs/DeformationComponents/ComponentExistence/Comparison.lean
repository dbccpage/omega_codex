import Gln.ArtinConjecture.AllFieldsProofs.DeformationComponents.Statements.ComponentExistence
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace ArtinAllFieldsProofs.CrystallinePath
variable {p : ℕ} [Fact p.Prime]

theorem componentExistence_comparison : ST.localFieldGlobalPresentation (p := p) := by
  intro 𝒦 _
  let j : DworkFamily.St.Qb →+* PadicAlgCl p := (IsAlgClosed.lift : DworkFamily.St.Qb →ₐ[ℚ] PadicAlgCl p).toRingHom
  obtain ⟨P, hP, hp, h⟩ := (PadicHodge.trans p).ind j
  obtain ⟨k, -, fd, eq⟩ := (PadicHodge.trans p).exact P j ⊥ h inferInstance 𝒦.fixingSubgroup
    (by rw [((PadicHodge.trans p).op P j ⊥ h inferInstance).2.1]; simp [SetLike.le_def, CharactersWithLocalConditions.Gal]) 𝒦.fixingSubgroup_isOpen
  exact ⟨k, P, j, ⟨fd, hP, hp⟩, h, eq⟩

end ArtinAllFieldsProofs.CrystallinePath
