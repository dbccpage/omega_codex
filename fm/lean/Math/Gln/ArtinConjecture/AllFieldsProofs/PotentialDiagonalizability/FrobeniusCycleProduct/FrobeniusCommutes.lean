import Gln.ArtinConjecture.AllFieldsProofs.PotentialDiagonalizability.FrobeniusCycleProduct.Defs
set_option autoImplicit false
noncomputable section
namespace ThetaMeasures.Left
open PadicHodge ArtinAllFieldsProofs.PotentialDiagonalisability
open scoped TensorProduct Matrix Classical
variable {p : ℕ} [Fact p.Prime]


theorem phi_comm {E : PadicCoeffField p} [FiniteDimensional ℚ_[p] E] (G : BmaxPlusWithCoefficients p (OE E) →+* EichlerShimuraIwahori.BQ p)
    (hGφ : ∀ z, G ((mφ p _).B z) = coeffTensorMap (Qp p) (φB (p := p)) (G z)) (y : IntegersTensorAinf E) :
    G (rB p _ (toR (inc (le_refl E)) (tensorAinfFrobenius E y))) = coeffTensorMap (Qp p) (φB (p := p)) (G (rB p _ (toR (inc (le_refl E)) y))) :=
  by
  have h : (mφ p _).R (toR (inc (le_refl E)) y) = toR (inc (le_refl E)) (tensorAinfFrobenius E y) := by
    induction y using TensorProduct.induction_on with
    | zero => simp only [map_zero]
    | tmul a b =>
      change (mφ p _).R ((mx (inc (le_refl E))).R (algebraMap _ _ (a ⊗ₜ[ℤ_[p]] b))) =
        (mx (inc (le_refl E))).R (algebraMap _ _ (a ⊗ₜ[ℤ_[p]] φA b))
      rw [Mor.R_tmul, Mor.R_tmul, Mor.R_tmul]
      rfl
    | add a b ha hb => rw [map_add, map_add, map_add, map_add, ha, hb]
  rw [← hGφ, Mor.morphism_map_toBmax, h]
end ThetaMeasures.Left
