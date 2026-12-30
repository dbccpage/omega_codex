import Gln.ArtinConjecture.AllFieldsProofs.HomologicalAlgebra.HomologicalDimension.Statement

set_option autoImplicit false

theorem ArtinAllFieldsProofs.Dim.awayOne_holds : ArtinAllFieldsProofs.Dim.AwayOne := by
  unfold ArtinAllFieldsProofs.Dim.AwayOne
  intro N
  have hu : IsUnit ((1 : ℕ) : ℤ) := by simp
  let e : ℤ ≃ₐ[ℤ] Localization.Away ((1 : ℕ) : ℤ) :=
    IsLocalization.atUnits ℤ (Submonoid.powers ((1 : ℕ) : ℤ))
      (by rintro x ⟨k, rfl⟩; exact hu.pow k)
  refine ⟨Matrix.GeneralLinearGroup.map (n := Fin N) e.symm.toRingEquiv.toRingHom, ?_⟩
  intro a b h
  apply Matrix.GeneralLinearGroup.ext
  intro i j
  have h2 := congrArg (fun x : GL (Fin N) ℤ => (x : Matrix (Fin N) (Fin N) ℤ) i j) h
  exact e.symm.toRingEquiv.injective h2
