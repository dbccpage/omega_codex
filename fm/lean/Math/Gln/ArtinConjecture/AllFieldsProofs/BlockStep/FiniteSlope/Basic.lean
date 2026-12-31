import Gln.ArtinConjecture.AllFieldsProofs.BlockStep.FiniteSlope.Defs
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace ArtinAllFieldsProofs.FiniteSlopeHomology
open CategoryTheory ArtinAllFields.CyclicPatchedModules ArtinAllFields.EF.Sh ArtinAllFields.EF.BlockStep₂ IsLocalRing HomologicalComplex


variable {A : Type} [CommRing A]

theorem cyc_map {X Y : ArtinAllFields.OperatorCalculus.Cx A} (f : X ⟶ Y) {𝔟 : Ideal A} {i : ℤ} {v : X.X i} (h : v ∈ cyc X 𝔟 i) :
    (f.f i).hom v ∈ cyc Y 𝔟 i := by
  simp only [cyc, Submodule.mem_comap] at h ⊢
  rw [← hom_dif]
  exact small_map (f.f (i + 1)).hom h

theorem map_mem_boundaries {X Y : ArtinAllFields.OperatorCalculus.Cx A} (f : X ⟶ Y) {𝔟 : Ideal A} {i : ℤ} {v : X.X i} (h : v ∈ boundary₂ X 𝔟 i) :
    (f.f i).hom v ∈ boundary₂ Y 𝔟 i := by
  simp only [boundary₂] at h ⊢
  obtain ⟨x, ⟨y, rfl⟩, w, hw, rfl⟩ := Submodule.mem_sup.1 h
  rw [map_add, hom_dif]
  exact Submodule.add_mem_sup ⟨_, rfl⟩ (small_map (f.f i).hom hw)

theorem carries_apply {𝔄 : Type*} {X Y : ArtinAllFields.OperatorCalculus.Cx A} {f : X ⟶ Y} {a : 𝔄 → (X ⟶ X)} {b : 𝔄 → (Y ⟶ Y)}
    (h : Carries f a b) (t : 𝔄) (i : ℤ) (v : X.X i) : ((b t).f i).hom ((f.f i).hom v) = (f.f i).hom (((a t).f i).hom v) := by
  have := congrArg (fun φ : X ⟶ Y => (φ.f i).hom v) (h t)
  simpa using this.symm


end ArtinAllFieldsProofs.FiniteSlopeHomology
