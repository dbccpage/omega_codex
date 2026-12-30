import Gln.ArtinConjecture.AllFieldsProofs.PotentialDiagonalizability.FrobeniusCycleProduct.Defs
set_option autoImplicit false
noncomputable section
namespace ThetaMeasures.Left
open PadicHodge ArtinAllFieldsProofs.PotentialDiagonalisability
open scoped TensorProduct Matrix Classical
variable {p : ℕ} [Fact p.Prime]


theorem coeff {E : PadicCoeffField p} [FiniteDimensional ℚ_[p] E] (G : BmaxPlusWithCoefficients p (OE E) →+* EichlerShimuraIwahori.BQ p)
    (hGa : ∀ a, G (rB p _ (aR p _ a)) = algebraMap (Qp p) _ a) (a : OE E) :
    G (rB p _ (toR (inc (le_refl E)) (algebraMap (OE E) (IntegersTensorAinf E) a))) = algebraMap (Qp p) (EichlerShimuraIwahori.BQ p) (a : Qp p) := by
  have h : toR (inc (le_refl E)) (algebraMap (OE E) (IntegersTensorAinf E) a) = aR p (OE E) a :=
    ((mx (inc (le_refl E))).morphism_map_coeff a).trans (congrArg (aR p (OE E)) (Subtype.ext rfl))
  rw [h]
  exact hGa a
end ThetaMeasures.Left
