import Mathlib
import Gln.AnabelianGeometry.Foundations.Families.ArtinSchreier.GenericCurveStatement
import Gln.AnabelianGeometry.Foundations.Curves.ArtinSchreierCurve.FamilyPolynomial
import Gln.AnabelianGeometry.Foundations.Curves.ArtinSchreierCurve.FunctionField

noncomputable section

namespace PadicSections
namespace G
open Polynomial

section
variable (p : ℕ) [Fact p.Prime] (F : Type) [Field F] [Fintype F] [CharP F p]
  [Fact (Irreducible (artinSchreierRatFuncPoly (RatFuncClosure F) p (binomialFamilyPoly (Fintype.card F - 1) (HE.ratFuncVariableInClosure (F := F)))))]

theorem binomialFamilyPoly_map_galois (g : HE.GK (RatFunc F)) :
    (binomialFamilyPoly (Fintype.card F - 1) (HE.ratFuncVariableInClosure (F := F))).map (g : RatFuncClosure F →+* RatFuncClosure F) = binomialFamilyPoly (Fintype.card F - 1) (HE.ratFuncVariableInClosure (F := F)) :=
  map_X_pow_two_mul_add_C_mul_X_pow _ _ (g.commutes RatFunc.X) _

def genericCurveCoeffEnd (g : HE.GK (RatFunc F)) :
    AdjoinRoot (artinSchreierRatFuncPoly (RatFuncClosure F) p (binomialFamilyPoly (Fintype.card F - 1) (HE.ratFuncVariableInClosure (F := F)))) →+* AdjoinRoot (artinSchreierRatFuncPoly (RatFuncClosure F) p (binomialFamilyPoly (Fintype.card F - 1) (HE.ratFuncVariableInClosure (F := F)))) :=
  artinSchreierCoeffEnd (p := p) (g : RatFuncClosure F →+* RatFuncClosure F) (binomialFamilyPoly_map_galois F g)

theorem genericCurveCoeffEnd_mul (g h : HE.GK (RatFunc F)) :
    genericCurveCoeffEnd p F (g * h) = (genericCurveCoeffEnd p F g).comp (genericCurveCoeffEnd p F h) := by
  have e : ((g * h : HE.GK (RatFunc F)) : RatFuncClosure F →+* RatFuncClosure F) =
      (g : RatFuncClosure F →+* RatFuncClosure F).comp (h : RatFuncClosure F →+* RatFuncClosure F) := RingHom.ext fun _ => rfl
  unfold genericCurveCoeffEnd
  rw [artinSchreierCoeffEnd_congr _ _ e _ (e ▸ binomialFamilyPoly_map_galois F (g * h)), artinSchreierCoeffEnd_comp]

theorem genericCurveCoeffEnd_one : genericCurveCoeffEnd p F 1 = RingHom.id _ := by
  have e : ((1 : HE.GK (RatFunc F)) : RatFuncClosure F →+* RatFuncClosure F) = RingHom.id _ := RingHom.ext fun _ => rfl
  unfold genericCurveCoeffEnd
  rw [artinSchreierCoeffEnd_congr _ _ e _ (Polynomial.map_id), artinSchreierCoeffEnd_id]

def genericCurveCoeffAction : HE.GK (RatFunc F) →* RingAut (AdjoinRoot (artinSchreierRatFuncPoly (RatFuncClosure F) p (binomialFamilyPoly (Fintype.card F - 1) (HE.ratFuncVariableInClosure (F := F))))) where
  toFun g := RingEquiv.ofRingHom (genericCurveCoeffEnd p F g) (genericCurveCoeffEnd p F g⁻¹)
    (by rw [← genericCurveCoeffEnd_mul, mul_inv_cancel, genericCurveCoeffEnd_one])
    (by rw [← genericCurveCoeffEnd_mul, inv_mul_cancel, genericCurveCoeffEnd_one])
  map_one' := RingEquiv.ext fun x => by
    show genericCurveCoeffEnd p F 1 x = x
    rw [genericCurveCoeffEnd_one]; rfl
  map_mul' g h := RingEquiv.ext fun x => by
    show genericCurveCoeffEnd p F (g * h) x = genericCurveCoeffEnd p F g (genericCurveCoeffEnd p F h x)
    rw [genericCurveCoeffEnd_mul]; rfl

theorem genericCurveCoeffAction_apply (g : HE.GK (RatFunc F)) (x) :
    genericCurveCoeffAction p F g x = genericCurveCoeffEnd p F g x := rfl

end

end G
end PadicSections

namespace PadicSections
namespace G
open Polynomial PadicSections.B

theorem genericArtinSchreierCurveExists_holds : GenericArtinSchreierCurveExists := by
  intro p hp hp2 F _ _ _ hF
  have : Fact p.Prime := ⟨hp⟩
  have : Fact (Irreducible (artinSchreierRatFuncPoly (RatFuncClosure F) p (binomialFamilyPoly (Fintype.card F - 1) (HE.ratFuncVariableInClosure (F := F))))) :=
    ⟨irreducible_artinSchreier_binomialFamilyPoly p hp hp2 _ _ (by rw [hF]) _⟩
  refine ⟨AdjoinRoot (artinSchreierRatFuncPoly (RatFuncClosure F) p (binomialFamilyPoly (Fintype.card F - 1) (HE.ratFuncVariableInClosure (F := F)))),
    inferInstance, inferInstance, artinSchreierZ _ p _, artinSchreierY _ p _, genericCurveCoeffAction p F,
    scaleShiftAction p F (HE.ratFuncVariableInClosure (F := F)), ?_⟩
  refine ⟨isFunField_artinSchreierAdjoinRoot hp.two_le, exists_isGenus_artinSchreierAdjoinRoot hp.two_le, ?_, fun a => mem_adjoin_artinSchreierZ_artinSchreierY a,
    ?_, ?_, ?_, ?_⟩
  · rw [artinSchreierY_pow_sub_self, of_algebraMap_eq_aeval_artinSchreierZ]
    unfold binomialFamilyPoly
    rw [map_add, map_mul, aeval_C, aeval_X_pow, aeval_X_pow]
  · intro g c; exact artinSchreierCoeffEnd_C _ (binomialFamilyPoly_map_galois F g) c
  · intro g; exact ⟨artinSchreierCoeffEnd_z _ (binomialFamilyPoly_map_galois F g), artinSchreierCoeffEnd_y _ (binomialFamilyPoly_map_galois F g)⟩
  · intro g h x
    have hgζ : (g : RatFuncClosure F →+* RatFuncClosure F) (algebraMap F (RatFuncClosure F) (h.2 : F)) = algebraMap F (RatFuncClosure F) (h.2 : F) := by
      change g (algebraMap F (RatFuncClosure F) (h.2 : F)) = _
      rw [IsScalarTower.algebraMap_apply F (RatFunc F) (RatFuncClosure F)]
      exact g.commutes _
    exact RingHom.congr_fun (artinSchreierCoeffEnd_kap _ (binomialFamilyPoly_map_galois F g) _ (algebraMap_unit_ne_zero F h.2) hgζ
      (binomialFamilyPoly_comp_unit_mul_X F _ h.2) _) x
  · intro h
    exact ⟨artinSchreierScaleShiftEnd_z _ (algebraMap_unit_ne_zero F h.2) (binomialFamilyPoly_comp_unit_mul_X F _ h.2) _,
      artinSchreierScaleShiftEnd_y _ (algebraMap_unit_ne_zero F h.2) (binomialFamilyPoly_comp_unit_mul_X F _ h.2) _⟩

end G
end PadicSections
