import Mathlib
import Gln.AnabelianGeometry.Foundations.Families.ArtinSchreierCharTwo.GroupAction

noncomputable section

namespace PadicSections
namespace G

open Polynomial PadicSections.B

section
variable (F : Type) [Field F] [Fintype F] [CharP F 2] (c d : F) (hd : d ≠ 0)

theorem inversion_fixes_kloostermanRatFunc :
    ratFuncInversionHom (kloostermanGenericParam F c d) (affineParam_ne_zero F c d hd) (kloostermanRatFunc (kloostermanGenericParam F c d)) = kloostermanRatFunc (kloostermanGenericParam F c d) :=
  ratFuncInversionHom_kloostermanRatFunc _ _

def kloostermanInvolution : kloostermanGenericField F c d ≃ₐ[RatFuncClosure F] kloostermanGenericField F c d :=
  AlgEquiv.ofRingEquiv (f := RingEquiv.ofRingHom
      (artinSchreierInversionHom (p := 2) _ (affineParam_ne_zero F c d hd) (inversion_fixes_kloostermanRatFunc F c d hd))
      (artinSchreierInversionHom (p := 2) _ (affineParam_ne_zero F c d hd) (inversion_fixes_kloostermanRatFunc F c d hd))
      (artinSchreierInversionHom_inversion_identity _ _ _) (artinSchreierInversionHom_inversion_identity _ _ _))
    (fun x => artinSchreierInversionHom_C (p := 2) _ (affineParam_ne_zero F c d hd) (inversion_fixes_kloostermanRatFunc F c d hd) x)

theorem kloostermanInvolution_apply (x : kloostermanGenericField F c d) :
    kloostermanInvolution F c d hd x = artinSchreierInversionHom (p := 2) _ (affineParam_ne_zero F c d hd) (inversion_fixes_kloostermanRatFunc F c d hd) x := rfl

theorem kloostermanInvolution_comp_deckHom (hF : Fintype.card F = 64) [Fact (Irreducible (artinSchreierPolyRatFunc (RatFuncClosure F) 2 (kloostermanRatFunc (kloostermanGenericParam F c d))))]
    (h h' : ShiftScaleGroup 2 F) (e1 : h'.1 = h.1) (e2 : h'.2 = h.2⁻¹) :
    (artinSchreierInversionHom (p := 2) _ (affineParam_ne_zero F c d hd) (inversion_fixes_kloostermanRatFunc F c d hd)).comp (kloostermanDeckHom F hF c d h) =
      (kloostermanDeckHom F hF c d h').comp (artinSchreierInversionHom (p := 2) _ (affineParam_ne_zero F c d hd) (inversion_fixes_kloostermanRatFunc F c d hd)) := by
  have e : algebraMap F (RatFuncClosure F) ((h'.2 : F) ^ 3) = (algebraMap F (RatFuncClosure F) ((h.2 : F) ^ 3))⁻¹ := by
    rw [e2, Units.val_inv_eq_inv_val, inv_pow, map_inv₀]
  have hf' : ratFuncScaleX (algebraMap F (RatFuncClosure F) ((h.2 : F) ^ 3))⁻¹ (inv_ne_zero (algebraMap_unit_cube_ne_zero F h.2))
      (kloostermanRatFunc (kloostermanGenericParam F c d)) = kloostermanRatFunc (kloostermanGenericParam F c d) :=
    kloostermanRatFunc_th _ _ _ (by rw [inv_pow, algebraMap_unit_cube_pow_twentyOne F hF h.2, inv_one])
  unfold kloostermanDeckHom
  rw [artinSchreierScaleShiftHom_eq _ _ e (algebraMap_unit_cube_ne_zero F h'.2) (inv_ne_zero (algebraMap_unit_cube_ne_zero F h.2)) _ hf' _
    (Multiplicative.toAdd h.1).val (by rw [e1])]
  exact artinSchreierInversionHom_kap _ _ _ _ _ _ hf' _

end

theorem of_kloostermanRatFunc_eq {K : Type} [Field K] {p : ℕ} (a : K) [Fact (Irreducible (artinSchreierPolyRatFunc K p (kloostermanRatFunc a)))] :
    AdjoinRoot.of (artinSchreierPolyRatFunc K p (kloostermanRatFunc a)) (kloostermanRatFunc a) =
      artinSchreierCoordZ K p (kloostermanRatFunc a) ^ 21 + (algebraMap K (AdjoinRoot (artinSchreierPolyRatFunc K p (kloostermanRatFunc a))) a / artinSchreierCoordZ K p (kloostermanRatFunc a)) ^ 21 :=
  calc _ = AdjoinRoot.of (artinSchreierPolyRatFunc K p (kloostermanRatFunc a))
        (RatFunc.X ^ 21 + (algebraMap K (RatFunc K) a / RatFunc.X) ^ 21) := rfl
    _ = _ := by rw [map_add, map_pow, map_pow, map_div₀]; rfl

theorem kloostermanGenericCurveExists_holds : KloostermanGenericCurveExists := by
  intro F _ _ _ hF c d hd
  have : Fact (Irreducible (artinSchreierPolyRatFunc (RatFuncClosure F) 2 (kloostermanRatFunc (kloostermanGenericParam F c d)))) := ⟨irreducible_artinSchreierPoly_kloosterman _⟩
  have hch := charP_artinSchreier_adjoinRoot (K := RatFuncClosure F) (p := 2) (f := kloostermanRatFunc (kloostermanGenericParam F c d))
  have ha := affineParam_ne_zero F c d hd
  have hio := inversion_fixes_kloostermanRatFunc F c d hd
  refine ⟨kloostermanGenericField F c d, inferInstance, inferInstance, artinSchreierCoordZ _ 2 _, artinSchreierCoordY _ 2 _, kloostermanGaloisAction F c d,
    kloostermanDeckAction F hF c d, kloostermanInvolution F c d hd, ?_⟩
  refine ⟨isFunField_artinSchreier le_rfl, exists_isGenus_artinSchreier le_rfl, ?_, ?_, fun a => mem_adjoin_artinSchreierCoords a, ?_, ?_, ?_, ?_, ?_, ?_,
    ?_, ?_⟩
  · unfold artinSchreierCoordZ
    exact (_root_.map_ne_zero (AdjoinRoot.of (artinSchreierPolyRatFunc (RatFuncClosure F) 2 (kloostermanRatFunc (kloostermanGenericParam F c d))))).2 RatFunc.X_ne_zero
  · have h := artinSchreierCoordY_pow_sub (K := RatFuncClosure F) (p := 2) (f := kloostermanRatFunc (kloostermanGenericParam F c d))
    rw [CharTwo.sub_eq_add] at h
    rw [h, of_kloostermanRatFunc_eq]
  · intro g c'; exact artinSchreierCoeffHom_C _ (galois_fixes_kloostermanRatFunc F c d g) c'
  · intro g; exact ⟨artinSchreierCoeffHom_z _ (galois_fixes_kloostermanRatFunc F c d g), artinSchreierCoeffHom_y _ (galois_fixes_kloostermanRatFunc F c d g)⟩
  · intro g h x
    exact RingHom.congr_fun (artinSchreierCoeffHom_kap _ (galois_fixes_kloostermanRatFunc F c d g) _ (algebraMap_unit_cube_ne_zero F h.2)
      (galois_fixes_baseField F _ g) (scaling_fixes_kloostermanRatFunc F hF c d h.2) _) x
  · intro g x
    exact RingHom.congr_fun (artinSchreierCoeffHom_inversion_compat _ (galois_fixes_kloostermanRatFunc F c d g) _ ha (galois_fixes_affineParam F c d g) hio) x
  · intro h
    exact ⟨artinSchreierScaleShiftHom_z _ (algebraMap_unit_cube_ne_zero F h.2) (scaling_fixes_kloostermanRatFunc F hF c d h.2) _,
      artinSchreierScaleShiftHom_y _ (algebraMap_unit_cube_ne_zero F h.2) (scaling_fixes_kloostermanRatFunc F hF c d h.2) _⟩
  · intro h x
    exact RingHom.congr_fun (kloostermanInvolution_comp_deckHom F c d hd hF h (h.1, h.2⁻¹) rfl rfl) x
  · exact artinSchreierInversionHom_z _ ha hio
  · exact artinSchreierInversionHom_y _ ha hio

end G
end PadicSections
