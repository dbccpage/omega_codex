import Mathlib
import Gln.AnabelianGeometry.Foundations.CurvesGoodReduction.KummerTheory.Statements
import Gln.AnabelianGeometry.Foundations.CurvesGoodReduction.KummerTheory.ConstantExtension
import Gln.AnabelianGeometry.Foundations.CurvesGoodReduction.KummerTheory.PlacesCharZero
import Gln.AnabelianGeometry.Foundations.Curves.FundamentalGroups.MaximalProPExtension.FixedField
import Gln.AnabelianGeometry.Foundations.Curves.FundamentalGroups.KummerTheory.RootsInExtension
import Gln.AnabelianGeometry.Foundations.Curves.FundamentalGroups.KummerTheory.Kernel
import Gln.AnabelianGeometry.Foundations.Curves.FundamentalGroups.KummerTheory.KummerGenerator
import Gln.AnabelianGeometry.Foundations.Curves.FundamentalGroups.KummerTheory.OrderOfPower
import Gln.AnabelianGeometry.Foundations.Curves.FundamentalGroups.MaximalProPExtension.PlacesAbove
import Gln.AnabelianGeometry.Foundations.Curves.FundamentalGroups.MaximalProPExtension.SimpleTransitivity
import Gln.AnabelianGeometry.Foundations.Curves.FundamentalGroups.MaximalProPExtension.Unramified
import Gln.AnabelianGeometry.Foundations.Curves.Valuations.GaloisExtensions.Transitivity

noncomputable section

namespace PadicSections
namespace V

open PadicSections.K

theorem charZero_algebraicClosure_numberField {L : Type} [Field L] [NumberField L] : CharZero (AlgebraicClosure L) :=
  charZero_of_injective_algebraMap (algebraMap L (AlgebraicClosure L)).injective

section
variable {L FL F E : Type} [Field L] [NumberField L] [Field FL] [Field F] [Field E] [Algebra L FL]
  [Algebra (AlgebraicClosure L) F] [Algebra FL F] [Algebra F E]

theorem tower_isGalois₃ (hT : TowHyp L FL F E) : IsGalois F E := by
  have := charZero_algebraicClosure_numberField (L := L)
  have : CharZero F := charZero_of_injective_algebraMap (algebraMap (AlgebraicClosure L) F).injective
  exact S3Base.isGalois_of inferInstance hT.closedE hT.alg

theorem tower_place_unramified (hT : TowHyp L FL F E) (p : ℕ) (V : B.HPlace (AlgebraicClosure L) F)
    (W : ValuationSubring (S3M (AlgebraicClosure L) F E p)) (hW : W ∈ S3Above (E := E) p V)
    (a : S3M (AlgebraicClosure L) F E p) :
    ∃ b : F, W.valuation a = W.valuation (algebraMap F (S3M (AlgebraicClosure L) F E p) b) := by
  have hFF := isFunField_tower_constantExtension hT
  have := charZero_algebraicClosure_numberField (L := L)
  have : IsGalois F E := tower_isGalois₃ hT
  have : Algebra.IsAlgebraic F E := hT.alg
  obtain ⟨t, ht⟩ := exists_isUnif_of_isFunField₅ hFF V
  have hval : ∀ c : F, c ≠ 0 → ∃ k : ℤ, V.1.valuation c = V.1.valuation t ^ k := by
    intro c hc
    obtain ⟨D, hDc⟩ := exists_isDivOf_of_isAlgClosed hFF c hc
    exact ⟨D V, hDc V t ht⟩
  obtain ⟨WE, hWE⟩ := PlaceExtensionExistence.ext_exists (F := S3M (AlgebraicClosure L) F E p) (K := E) W
  have hov := PlacesSimplyTransitive.over_of hW hWE
  have hWE' : ∀ c : F, algebraMap F E c ∈ WE ↔ c ∈ V.1 := by
    intro c
    rw [IsScalarTower.algebraMap_apply F (S3M (AlgebraicClosure L) F E p) E]
    exact (hWE _).trans (hW c)
  have hA := ArchimedeanValueGroup.arch V.1 WE hWE' t hval
  obtain ⟨b, hb⟩ := S3ValI.arch valuationSubringsConjugate_holds₂ F E inferInstance WE (algebraMap _ E a) hA (fun κ hκ =>
    (IntermediateField.mem_fixedField_iff _ _).1 a.2 κ (S3Base.stab_le p hov hκ))
  refine ⟨b, ?_⟩
  rw [← PlacesSimplyTransitive.val_eq_iff W WE hWE, ← IsScalarTower.algebraMap_apply]
  exact hb

end

theorem kummerRootMemTower_holds : KummerRootMemTower := by
  intro L FL F E _ _ _ _ _ _ _ _ _ hT p hp k h D hh hD w hw
  have hFF := isFunField_tower_constantExtension hT
  have := charZero_algebraicClosure_numberField (L := L)
  exact KummerRootMembership.kummer_root_mem_proP_extension p hp hT.alg (exists_isUnif_of_isFunField₅ hFF) (place_deg_eq_one_of_isAlgClosed₅ hFF) k h D hh hD w hw

theorem kummerRootFixedIffPrincipal_holds : KummerRootFixedIffPrincipal₂ := by
  intro L FL F E _ _ _ _ _ _ _ _ _ hT p hp k h D w hh hD hw
  have hFF := isFunField_tower_constantExtension hT
  have := charZero_algebraicClosure_numberField (L := L)
  have : IsGalois F E := tower_isGalois₃ hT
  exact KummerKernelProP.inKummerKernel_of p hp (mem_range_algebraMap_of_inL_zero hFF) k h D w hh hD hw

theorem kummerCharacterSurjective_holds : ContinuousCharacterIsKummerCharacter := by
  intro L FL F E _ _ _ _ _ _ _ _ _ hT p hp k ζ hζ φ hφ
  have hFF := isFunField_tower_constantExtension hT
  have := charZero_algebraicClosure_numberField (L := L)
  have : IsGalois F E := tower_isGalois₃ hT
  have hG : IsGalois F (S3M (AlgebraicClosure L) F E p) :=
    S3Base.galois (Om := AlgebraicClosure L) (F := F) (E := E) p
  have hn : p ^ k ≠ 0 := pow_ne_zero _ hp.ne_zero
  have : NeZero (p ^ k) := ⟨hn⟩
  have hz : (algebraMap (AlgebraicClosure L) F ζ) ^ (p ^ k) = 1 := by
    rw [← map_pow, hζ.pow_eq_one, map_one]
  obtain ⟨w, hw0, hw⟩ := KummerGeneratorOfCharacter.kummer_root (M := S3M (AlgebraicClosure L) F E p) (p ^ k)
    (algebraMap (AlgebraicClosure L) F ζ) hz φ hφ
  obtain ⟨h, hh⟩ := KummerGeneratorOfCharacter.pow_mem (M := S3M (AlgebraicClosure L) F E p) (p ^ k)
    (algebraMap (AlgebraicClosure L) F ζ) hz (fun σ => (Multiplicative.toAdd (φ σ)).val) w hw
  have hh0 : h ≠ 0 := by
    rintro rfl
    rw [map_zero] at hh
    exact hw0 ((pow_eq_zero_iff hn).1 hh)
  obtain ⟨D0, hD0⟩ := exists_isDivOf_of_isAlgClosed hFF h hh0
  obtain ⟨D, hDD⟩ := OrderOfKummerPower.div_of_dvd (p ^ k) h D0 hD0 (fun V t ht => by
    obtain ⟨W, hW⟩ := PlaceExtensionExistence.ext_exists (K := S3M (AlgebraicClosure L) F E p) V.1
    exact OrderOfKummerPower.dvd_ord (p ^ k) hn h w hh hh0 V W hW (tower_place_unramified hT p V W hW)
      (fun b hb => exists_isDivOf_of_isAlgClosed hFF b hb) D0 hD0 t ht)
  refine ⟨h, D, w, hh0, hDD, hh, fun σ => ?_⟩
  unfold ConstantInTowerField
  rw [hw σ, map_pow (algebraMap (AlgebraicClosure L) F)]

end V
end PadicSections

end
