import Gln.ArtinConjecture.AllFieldsProofs.HomologicalAlgebra.PermutationResolutions.Defs

set_option autoImplicit false

namespace ArtinAllFieldsLemmas.PermutationActionBound

open TensorProduct
open ArtinAllFieldsProofs.Dim

theorem core {Γ : Type} [Group Γ] (hS : ActShift) (hP : PermutationModuleBound) (hT : ActTensor)
    (D : ℕ) (P : Subgroup Γ → Prop) (hres : HasStabResolution Γ D P)
    (A : Type) [AddCommGroup A] (ρ : Representation ℤ Γ A) (b0 : ℕ)
    (hH : ∀ H : Subgroup Γ, P H → Vanishes (ρ.comp H.subtype) b0) :
    Vanishes ρ (b0 + D) := by
  obtain ⟨X, ρX, hstab, hempty, d, ε, hd, hε, hsurj, hr0, hr⟩ := hres
  obtain ⟨hsurjT, hr0T, hrT⟩ := hT (fun i => X i →₀ ℤ) d ε A hsurj hr0 hr
  refine hS Γ D b0 (fun i => (X i →₀ ℤ) ⊗[ℤ] A) (fun i => (permRep (ρX i)).tprod ρ)
    (fun i => LinearMap.rTensor A (d i)) A ρ
    ((TensorProduct.lid ℤ A).toLinearMap.comp (LinearMap.rTensor A ε)) ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · intro i g
    refine TensorProduct.ext' fun c a => ?_
    show d i (Finsupp.mapDomain (ρX (i + 1) g) c) ⊗ₜ[ℤ] ρ g a
      = Finsupp.mapDomain (ρX i g) (d i c) ⊗ₜ[ℤ] ρ g a
    rw [hd]
  · intro g
    refine TensorProduct.ext' fun c a => ?_
    show ε (Finsupp.mapDomain (ρX 0 g) c) • ρ g a = ρ g (ε c • a)
    rw [hε, map_zsmul]
  · exact (TensorProduct.lid ℤ A).surjective.comp hsurjT
  · exact hr0T.trans (LinearEquiv.ker_comp (TensorProduct.lid ℤ A) (LinearMap.rTensor A ε)).symm
  · exact hrT
  · intro i hi
    have : IsEmpty (X i) := hempty i hi
    refine ⟨fun x y => ?_⟩
    have h : ∀ z : (X i →₀ ℤ) ⊗[ℤ] A, z = 0 := by
      intro z
      induction z using TensorProduct.induction_on with
      | zero => rfl
      | tmul c a => rw [Subsingleton.elim c 0, TensorProduct.zero_tmul]
      | add u v hu hv => rw [hu, hv, add_zero]
    rw [h x, h y]
  · intro i
    exact hP Γ (X i) A (ρX i) ρ b0 fun x => hH _ (hstab i x)

end ArtinAllFieldsLemmas.PermutationActionBound

theorem ArtinAllFieldsProofs.Dim.coreJoin_holds : ArtinAllFieldsProofs.Dim.CoreJoin := by
  unfold ArtinAllFieldsProofs.Dim.CoreJoin ArtinAllFieldsProofs.Dim.ResolutionDimensionBound
  intro hS hP hT Γ _ D P hres A _ ρ b0 hH
  exact ArtinAllFieldsLemmas.PermutationActionBound.core hS hP hT D P hres A ρ b0 hH
