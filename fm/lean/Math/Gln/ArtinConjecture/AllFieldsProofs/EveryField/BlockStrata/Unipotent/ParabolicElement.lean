import Gln.ArtinConjecture.AllFieldsProofs.EveryField.BlockStrata.DefsKey
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
open scoped Classical
namespace ArtinAllFieldsProofs.StrataBlockAnnihilation
open CategoryTheory ArtinAllFields.Ch ArtinAllFields.Cx ArtinAllFields.EF.Sh

variable {N : ℕ} {K : Type} [Field K] [NumberField K]

theorem exists_z (k : ℕ) (u : Kˣ) : ∃ z : ArtinAllFields.Ch.par (EndAndLeviPositions.stp N K k), IsBlockScalarElement k u (z : GeneralLinearOver K N) := by
  let d : Fin N → K := fun i => if i.1 < k then (u : K) else 1
  let e : Fin N → K := fun i => if i.1 < k then ((u⁻¹ : Kˣ) : K) else 1
  have de : ∀ i, d i * e i = 1 := fun i => by
    simp only [d, e]; split_ifs <;> simp
  have ed : ∀ i, e i * d i = 1 := fun i => by rw [mul_comm]; exact de i
  let z : GeneralLinearOver K N := ⟨Matrix.diagonal d, Matrix.diagonal e, by simp [de], by simp [ed]⟩
  refine ⟨⟨z, ?_⟩, fun i j => rfl⟩
  show Submodule.map (Matrix.diagonal d).mulVecLin (EndAndLeviPositions.stp N K k) = EndAndLeviPositions.stp N K k
  apply le_antisymm
  · rintro _ ⟨x, hx, rfl⟩
    simp only [EndAndLeviPositions.stp, SetLike.mem_coe, Submodule.mem_pi, Submodule.mem_bot] at hx ⊢
    intro i hi
    simp [Matrix.mulVec_diagonal, hx i hi]
  · intro x hx
    refine ⟨fun i => e i * x i, ?_, ?_⟩
    · simp only [EndAndLeviPositions.stp, SetLike.mem_coe, Submodule.mem_pi, Submodule.mem_bot] at hx ⊢
      intro i hi
      simp [hx i hi]
    · funext i
      simp [Matrix.mulVec_diagonal, ← mul_assoc, de i]

end ArtinAllFieldsProofs.StrataBlockAnnihilation
