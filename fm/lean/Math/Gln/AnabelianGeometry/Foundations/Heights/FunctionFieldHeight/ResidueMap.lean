import Mathlib
import Gln.AnabelianGeometry.Foundations.Heights.FunctionFieldHeight.Statements
import Gln.AnabelianGeometry.Foundations.Families.ExponentCalculus.PlaceValues
import Gln.AnabelianGeometry.Foundations.Curves.FrobeniusSemilinearMaps.ExactOrders

noncomputable section

open Classical

namespace PadicSections.G.ZarhinThetaJacobians

open PadicSections.B PadicSections.G.ThetaVarieties

def ConstantsToResidueField {k F : Type} [Field k] [Field F] [Algebra k F] (V : HPlace k F) :
    k →+* IsLocalRing.ResidueField V.1 :=
  (IsLocalRing.residue V.1).comp ((algebraMap k F).codRestrict V.1.toSubring V.2.1)

theorem residueMap_bijective_of_isAlgClosed {k F : Type} [Field k] [IsAlgClosed k] [Field F] [Algebra k F] (hF : IsFunField k F)
    (V : HPlace k F) : Function.Bijective (ConstantsToResidueField V) := by
  refine ⟨(ConstantsToResidueField V).injective, fun r => ?_⟩
  obtain ⟨u, rfl⟩ := IsLocalRing.residue_surjective r
  obtain ⟨c, hc⟩ := InverseFrobeniusLinearOrders.exists_const_valuation_sub_lt_one_of_deg_one₂ V (HR.PointExtensionValues.place_deg_eq_one_of_isAlgClosed hF V) u.1 u.2
  refine ⟨c, ?_⟩
  show IsLocalRing.residue V.1 _ = IsLocalRing.residue V.1 u
  rw [← sub_eq_zero, ← map_sub, IsLocalRing.residue_eq_zero_iff, ValuationSubring.valuation_lt_one_iff]
  have : ((((algebraMap k F).codRestrict V.1.toSubring V.2.1) c - u : V.1) : F) =
      -((u : F) - algebraMap k F c) := by
    simp
  rw [show V.1.valuation (((((algebraMap k F).codRestrict V.1.toSubring V.2.1) c - u : V.1)) : F) =
    V.1.valuation (-((u : F) - algebraMap k F c)) from congrArg _ this, Valuation.map_neg]
  exact hc

def PlaceResidueMap {k Ω : Type} [Field k] [IsAlgClosed k] [Field Ω] [Algebra k Ω]
    {F : IntermediateField k Ω} (hF : IsFunField k F) (V : HPlace k F) : V.1 →+* Ω :=
  (algebraMap k Ω).comp (((RingEquiv.ofBijective _ (residueMap_bijective_of_isAlgClosed hF V)).symm : _ ≃+* k).toRingHom.comp
    (IsLocalRing.residue V.1))

theorem placeResidueMap_const {k Ω : Type} [Field k] [IsAlgClosed k] [Field Ω] [Algebra k Ω]
    {F : IntermediateField k Ω} (hF : IsFunField k F) (V : HPlace k F) (d : k) :
    PlaceResidueMap hF V (((algebraMap k F).codRestrict V.1.toSubring V.2.1) d) = algebraMap k Ω d := by
  unfold PlaceResidueMap
  simp only [RingHom.coe_comp, Function.comp_apply, RingEquiv.toRingHom_eq_coe, RingHom.coe_coe]
  congr 1
  apply (RingEquiv.ofBijective _ (residueMap_bijective_of_isAlgClosed hF V)).injective
  simp only [RingEquiv.apply_symm_apply, RingEquiv.ofBijective_apply]
  rfl

theorem placeResidueMap_zero {k Ω : Type} [Field k] [IsAlgClosed k] [Field Ω] [Algebra k Ω]
    {F : IntermediateField k Ω} (hF : IsFunField k F) (V : HPlace k F) (u : V.1)
    (hu : V.1.valuation (u : F) < 1) : PlaceResidueMap hF V u = 0 := by
  unfold PlaceResidueMap
  have : IsLocalRing.residue V.1 u = 0 := by
    rw [IsLocalRing.residue_eq_zero_iff, ValuationSubring.valuation_lt_one_iff]; exact hu
  simp [this]

end PadicSections.G.ZarhinThetaJacobians
