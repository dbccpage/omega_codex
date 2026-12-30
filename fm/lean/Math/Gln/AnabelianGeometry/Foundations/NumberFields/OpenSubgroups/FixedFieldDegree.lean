import Mathlib
import Gln.AnabelianGeometry.Foundations.Valuations.ReesIzumi.Statement

noncomputable section

namespace PadicSections
namespace G
namespace RealQuadraticModularity

theorem isGalois_rat_closure : IsGalois ℚ (HE.Cl ℚ) :=
  @IsAlgClosure.isGalois ℚ (AlgebraicClosure ℚ) _ _ _ (AlgebraicClosure.instIsAlgClosure ℚ) _

theorem fixingSubgroup_Fx_of_isOpen (W : Subgroup (HE.GK ℚ)) (hW : IsOpen (W : Set (HE.GK ℚ))) :
    (Fx W).fixingSubgroup = W := by
  have : IsGalois ℚ (HE.Cl ℚ) := isGalois_rat_closure
  exact InfiniteGalois.fixingSubgroup_fixedField (k := ℚ) (K := HE.Cl ℚ) ⟨W, W.isClosed_of_isOpen hW⟩

theorem finiteDimensional_Fx_of_isOpen (W : Subgroup (HE.GK ℚ)) (hW : IsOpen (W : Set (HE.GK ℚ))) :
    FiniteDimensional ℚ (Fx W) := by
  have : IsGalois ℚ (HE.Cl ℚ) := isGalois_rat_closure
  refine (InfiniteGalois.isOpen_iff_finite (Fx W)).mp ?_
  rw [fixingSubgroup_Fx_of_isOpen W hW]
  exact hW

theorem numberField_Fx_of_isOpen (W : Subgroup (HE.GK ℚ)) (hW : IsOpen (W : Set (HE.GK ℚ))) :
    NumberField (Fx W) := by
  have := finiteDimensional_Fx_of_isOpen W hW
  exact ⟨⟩

theorem finrank_Fx_eq_index (W : Subgroup (HE.GK ℚ)) (hW : IsOpen (W : Set (HE.GK ℚ))) :
    Module.finrank ℚ (Fx W) = W.index := by
  have : IsGalois ℚ (HE.Cl ℚ) := isGalois_rat_closure
  have := finiteDimensional_Fx_of_isOpen W hW
  have := IntermediateField.finrank_eq_fixingSubgroup_index (F := ℚ) (E' := HE.Cl ℚ) (Fx W)
  rw [fixingSubgroup_Fx_of_isOpen W hW] at this
  exact this

end RealQuadraticModularity
end G
end PadicSections
