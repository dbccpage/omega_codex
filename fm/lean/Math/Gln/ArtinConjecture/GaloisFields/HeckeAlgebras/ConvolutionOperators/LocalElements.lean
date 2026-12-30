import Gln.ArtinConjecture.GaloisFields.HeckeAlgebras.ConvolutionOperators.ActionMultiplicative
import Gln.ArtinConjecture.GaloisFields.Families.RestrictionCorestriction.LevelAction
import Gln.ArtinConjecture.GaloisFields.Families.RestrictionCorestriction.LocalRepresentatives
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.deprecated false
set_option maxHeartbeats 800000
open CategoryTheory
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.ConvolutionBiinvariantFunctions
open ArtinGalois.Fam

variable {B : Base} {D : Datum B} {c : Coef B} {W0 : BasicWeightData D} {n : ℕ} {𝔞 : Ideal (LevelWeightDiamondAlgebra D c 0)} {cc : ℕ}

variable (D) in
def LevelAgreementMonoid (cc : ℕ) : Set (FiniteAdelicGL₁₁ D) :=
  {x | ∃ u ∈ LevelSubgroup D 0 cc, (∀ w, D.LiesAbovePlaceSet₂ D.P w → atW D w x = atW D w u) ∧ pPart D x = pPart D u}

theorem positiveMonoidAction_congr {x u : FiniteAdelicGL₁₁ D} (h1 : ∀ w, D.LiesAbovePlaceSet₂ D.P w → atW D w x = atW D w u) (h2 : pPart D x = pPart D u) :
    positiveMonoidAction D c W0 n (bI D c n 𝔞) x = positiveMonoidAction D c W0 n (bI D c n 𝔞) u := by
  have hneb : inverseNebentypus D c 0 𝔞 x = inverseNebentypus D c 0 𝔞 u := ArtinGaloisProofs.LocalLevelHeckeOperator.inverseNebentypus_congr D c 0 𝔞 fun w hw => by
    rcases hw with hw | hw
    · exact h1 w hw
    · rw [ArtinGaloisProofs.ResCorCochainOperators.rn0] at hw; exact absurd hw (fun ⟨_, h, _⟩ => h)
  have hs : (Ideal.Quotient.mk (bI D c n 𝔞) (algebraMap (WeightIwasawaAlgebra D c) (LevelWeightDiamondAlgebra D c n) ((ArtinSoluble.Iwasawa.of (A := c.O)) (normDetCharacter D x)⁻¹) *
      LevelWeightDiamondAlgebra.of D c (logUnitPartLeviLowerBlockDet D n x)⁻¹)) = Ideal.Quotient.mk (bI D c n 𝔞) (algebraMap (WeightIwasawaAlgebra D c) (LevelWeightDiamondAlgebra D c n)
      ((ArtinSoluble.Iwasawa.of (A := c.O)) (normDetCharacter D u)⁻¹) * LevelWeightDiamondAlgebra.of D c (logUnitPartLeviLowerBlockDet D n u)⁻¹) :=
    (ArtinGaloisProofs.ResCorCochainOperators.quotientComparison_bijective D c n 𝔞).1 (by rw [ArtinGaloisProofs.ResCorCochainOperators.phiB_mk_algebraMap_iwasawa, ArtinGaloisProofs.ResCorCochainOperators.phiB_mk_algebraMap_iwasawa, hneb])
  unfold positiveMonoidAction
  rw [hs, h2]

section acts
variable (H0 : TwIsAct (DescendedBasicLattice c W0) (LevelWeightDiamondAlgebra D c 0 ⧸ 𝔞) (fun u : LevelSubgroup D 0 cc => pPart D u.1) (fun u => inverseNebentypus D c 0 𝔞 u.1))
include H0

theorem positiveMonoidAction_mul_eq_comp {u v : FiniteAdelicGL₁₁ D} (hu : u ∈ LevelSubgroup D 0 cc) (hv : v ∈ LevelSubgroup D 0 cc) :
    positiveMonoidAction D c W0 n (bI D c n 𝔞) (u * v) = positiveMonoidAction D c W0 n (bI D c n 𝔞) u ∘ₗ positiveMonoidAction D c W0 n (bI D c n 𝔞) v := by
  refine LinearMap.ext fun y => (ArtinGaloisProofs.ResCorCochainOperators.eM D c W0 n 𝔞).injective ?_
  have e1 : ArtinGaloisProofs.ResCorCochainOperators.eM D c W0 n 𝔞 (positiveMonoidAction D c W0 n (bI D c n 𝔞) (u * v) y) =
      coefficientModuleRep D c W0 0 𝔞 cc ⟨u * v, (LevelSubgroup D 0 cc).mul_mem hu hv⟩ (ArtinGaloisProofs.ResCorCochainOperators.eM D c W0 n 𝔞 y) :=
    ArtinGaloisProofs.ResCorCochainOperators.eM_positiveMonoidAction H0 ⟨u * v, _⟩ y
  have e2 : ∀ (z : FiniteAdelicGL₁₁ D) (hz : z ∈ LevelSubgroup D 0 cc) y', ArtinGaloisProofs.ResCorCochainOperators.eM D c W0 n 𝔞 (positiveMonoidAction D c W0 n (bI D c n 𝔞) z y') =
      coefficientModuleRep D c W0 0 𝔞 cc ⟨z, hz⟩ (ArtinGaloisProofs.ResCorCochainOperators.eM D c W0 n 𝔞 y') := fun z hz y' => ArtinGaloisProofs.ResCorCochainOperators.eM_positiveMonoidAction H0 ⟨z, hz⟩ y'
  rw [e1, LinearMap.comp_apply, e2 u hu, e2 v hv,
    show (⟨u * v, (LevelSubgroup D 0 cc).mul_mem hu hv⟩ : LevelSubgroup D 0 cc) = ⟨u, hu⟩ * ⟨v, hv⟩ from rfl, map_mul]
  rfl

theorem monoidAction_levelAgreementMonoid (Hn : TwIsAct (DescendedBasicLattice c W0) (LevelWeightDiamondAlgebra D c n ⧸ bI D c n 𝔞) (fun u : LevelSubgroup D n cc => pPart D u.1)
      (fun u => inverseNebentypus D c n (bI D c n 𝔞) u.1)) :
    IsAdmissibleConvolutionMonoid (LevelSubgroup D n cc) (coefficientModuleRep D c W0 n (bI D c n 𝔞) cc) (positiveMonoidAction D c W0 n (bI D c n 𝔞)) (LevelAgreementMonoid D cc) := by
  refine ⟨fun u hu => ⟨u, ArtinGaloisProofs.ResCorCochainOperators.levelSubgroup_le₂ hu, fun _ _ => rfl, rfl⟩, ?_, ?_, ?_⟩
  · rintro x ⟨u, hu, hx1, hx2⟩ y ⟨v, hv, hy1, hy2⟩
    refine ⟨u * v, (LevelSubgroup D 0 cc).mul_mem hu hv, fun w hw => by rw [map_mul, map_mul, hx1 w hw, hy1 w hw], ?_⟩
    funext w
    show atW D w.1 (x * y) = atW D w.1 (u * v)
    rw [map_mul, map_mul]
    exact congrArg₂ (· * ·) (congrFun hx2 w) (congrFun hy2 w)
  · rintro x ⟨u, hu, hx1, hx2⟩ y ⟨v, hv, hy1, hy2⟩
    have hxy1 : ∀ w, D.LiesAbovePlaceSet₂ D.P w → atW D w (x * y) = atW D w (u * v) := fun w hw => by
      rw [map_mul, map_mul, hx1 w hw, hy1 w hw]
    have hxy2 : pPart D (x * y) = pPart D (u * v) := by
      funext w
      show atW D w.1 (x * y) = atW D w.1 (u * v)
      rw [map_mul, map_mul]
      exact congrArg₂ (· * ·) (congrFun hx2 w) (congrFun hy2 w)
    rw [positiveMonoidAction_congr hxy1 hxy2, positiveMonoidAction_congr hx1 hx2, positiveMonoidAction_congr hy1 hy2]
    exact positiveMonoidAction_mul_eq_comp H0 hu hv
  · intro u
    refine LinearMap.ext fun y => (ArtinGaloisProofs.ResCorCochainOperators.eM D c W0 n 𝔞).injective ?_
    have e1 : ArtinGaloisProofs.ResCorCochainOperators.eM D c W0 n 𝔞 (positiveMonoidAction D c W0 n (bI D c n 𝔞) u.1 y) =
        coefficientModuleRep D c W0 0 𝔞 cc ⟨u.1, ArtinGaloisProofs.ResCorCochainOperators.levelSubgroup_le₂ u.2⟩ (ArtinGaloisProofs.ResCorCochainOperators.eM D c W0 n 𝔞 y) :=
      ArtinGaloisProofs.ResCorCochainOperators.eM_positiveMonoidAction H0 ⟨u.1, _⟩ y
    rw [e1, ArtinGaloisProofs.ResCorCochainOperators.act_c H0 Hn]

end acts

theorem loc_S {w : RamanujanSelberg.Pl D.K} (hw : D.LiesAbovePlaceSet₂ (D.AuxiliaryPlaceSet₂ n) w) {a : Matrix (Fin D.N) (Fin D.N) (w.adicCompletion D.K)} {t : FiniteAdelicGL₁₁ D}
    (ht : IsLocAt D w a t) : t ∈ LevelAgreementMonoid D cc := by
  refine ⟨1, (LevelSubgroup D 0 cc).one_mem, fun w' hw' => ?_, ?_⟩
  · rw [map_one]
    exact ht.2 w' fun e => ArtinGaloisProofs.ResCorCochainOperators.p_not_rn hw' (by rw [e]; exact hw)
  · funext w'
    show atW D w'.1 t = atW D w'.1 1
    rw [map_one]
    exact ht.2 w'.1 fun e => ArtinGaloisProofs.LevelGaloisStability.p_not_mem (D := D) (n := n) (by rw [e]; exact hw) w'.2

end ArtinGaloisProofs.ConvolutionBiinvariantFunctions
