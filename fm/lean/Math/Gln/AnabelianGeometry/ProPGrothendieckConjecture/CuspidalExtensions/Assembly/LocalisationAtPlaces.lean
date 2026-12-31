import Gln.AnabelianGeometry.ProPGrothendieckConjecture.CuspidalExtensions.Assembly.MovingCuspExistence
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.CuspidalExtensions.Extensions.Part02
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.CuspidalExtensions.Extensions.FibreProduct
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.CuspidalExtensions.SurfaceGroups.Part02
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.CuspidalExtensions.Curves.ConstantsInClosure
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.CuspidalExtensions.Extensions.FiniteLevels
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.CuspidalExtensions.Curves.MarkedExtension
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.CuspidalExtensions.CuspConjugacy.Part02
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.CuspidalExtensions.Curves.Part01
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.CuspidalExtensions.Curves.Part04
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.CuspidalExtensions.Curves.Part02

namespace ProPGrothendieck.CuspidalExtension
open ProPGrothendieck.MeasureValuedCocycles NumberField
theorem GE_holds : GenericPointCusp := GE_of placeValuationRingLemma_holds surfaceGroups_EO_holds unitriangular_CU_holds
theorem markedExtension_GD_holds : FunctionFieldExtensionLemma := markedExtension_GD_of_GP_NC_EO_CU existsConstantFieldExtension_holds placeValuationRingLemma_holds surfaceGroups_EO_holds unitriangular_CU_holds
theorem cuspConjugacy_KJ_holds : FunctionFieldExtensionLemma1 := cuspConjugacy_KJ_of_GS_CI_CU addedCuspUniqueness_GS_holds CI_holds unitriangular_CU_holds
theorem curves_GZ_holds : CurveKernelActsTrivially := curves_GZ_of_KI_KJ_NC movingCuspExistence_KI_holds cuspConjugacy_KJ_holds placeValuationRingLemma_holds
theorem functionFieldExtensionLemma3_holds : FunctionFieldExtensionLemma3 := functionFieldExtensionLemma3_of_curveKernelActsTrivially markedExtension_GD_holds curves_GZ_holds (curves_DT_of_CU unitriangular_CU_holds)
theorem curve_next_floor_holds : CurveOverPNextLevel := xt_of_xa_xu_gm_dv exists_movingCusp_numberField movingCusp_unique_holds functionFieldExtensionLemma3_holds (curves_DV_of_CU unitriangular_CU_holds)
theorem curve_near_place_of_weights_holds : WeightsZeroOneGiveLocalCurve := cuspidal_extension_fibre_product
theorem Lc_of_top {p : ℕ} [Fact p.Prime] {g n : ℕ} {B F E : Type} [Group B] [TopologicalSpace B] [Group F] [TopologicalSpace F] [Group E] [TopologicalSpace E]
    {χ : B →* ℤ_[p]ˣ} (M : Mx χ g n F E) {K Ω : Type} [Field K] [NumberField K] [Field Ω] [Algebra K Ω] [IsAlgClosure K Ω] (ρ : B →* Ω ≃ₐ[K] Ω) (h : IsImageOfCurveGroupOver M ⊤) : Lc M ρ := fun v _ _ => by
  obtain ⟨w, hw, e⟩ := gal_over K Ω v
  exact ⟨w, ⊤, hw, e, by simp, h⟩
end ProPGrothendieck.CuspidalExtension
