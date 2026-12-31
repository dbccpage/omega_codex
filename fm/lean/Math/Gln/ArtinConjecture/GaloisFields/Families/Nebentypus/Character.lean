import Gln.ArtinConjecture.GaloisFields.Statements.CochainOperators.NebentypusCharacters
set_option autoImplicit false
open NumberField IsDedekindDomain
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.NebentypusUnitProduct
open ArtinGalois.Fam

theorem units_prod {G H Q : Type*} [Group G] [Group H] [CommMonoid Q] (f : G →* Qˣ) (g : H →* Qˣ)
    {a b c : G} {a' b' c' : H} (h : f c = f a * f b) (h' : c' = a' * b') :
    f c⁻¹ * g c'⁻¹ = (f a⁻¹ * g a'⁻¹) * (f b⁻¹ * g b'⁻¹) := by
  subst h'
  simp only [map_inv, h, map_mul, mul_inv]
  exact mul_mul_mul_comm _ _ _ _

variable {B : Base} (D : Datum B) (c : Coef B) (n : ℕ) (𝔞 : Ideal (LevelWeightDiamondAlgebra D c n))

def weightGroupCharacter : WeightGroup D →* (LevelWeightDiamondAlgebra D c n ⧸ 𝔞)ˣ :=
  (Units.map (Ideal.Quotient.mk 𝔞).toMonoidHom).comp
    ((Units.map (algebraMap (WeightIwasawaAlgebra D c) (LevelWeightDiamondAlgebra D c n)).toMonoidHom).comp ((ArtinSoluble.Iwasawa.of (A := c.O)).toHomUnits))

def auxiliaryPlacesCharacter : DiamondGroupModPow D n →* (LevelWeightDiamondAlgebra D c n ⧸ 𝔞)ˣ :=
  (Units.map (Ideal.Quotient.mk 𝔞).toMonoidHom).comp
    (MonoidHom.toHomUnits (M := LevelWeightDiamondAlgebra D c n) (MonoidAlgebra.of (WeightIwasawaAlgebra D c) (DiamondGroupModPow D n)))

theorem inverseNebentypus_eq (u : FiniteAdelicGL₁₁ D) :
    inverseNebentypus D c n 𝔞 u = weightGroupCharacter D c n 𝔞 (normDetCharacter D u)⁻¹ * auxiliaryPlacesCharacter D c n 𝔞 (logLowerBlockDet D n u)⁻¹ :=
  map_mul (Units.map (Ideal.Quotient.mk 𝔞).toMonoidHom) _ _

theorem weightGroupCharacter_val (x : WeightGroup D) : ((weightGroupCharacter D c n 𝔞 x : (LevelWeightDiamondAlgebra D c n ⧸ 𝔞)ˣ) : LevelWeightDiamondAlgebra D c n ⧸ 𝔞) =
    Ideal.Quotient.mk 𝔞 (algebraMap (WeightIwasawaAlgebra D c) (LevelWeightDiamondAlgebra D c n) ((ArtinSoluble.Iwasawa.of (A := c.O)) x)) := rfl

end ArtinGaloisProofs.NebentypusUnitProduct

namespace ArtinGalois.Fam

theorem nebentypusHomOfNormDetLogDet_holds : NebentypusHomOfNormDetLogDet := by
  intro hW hL B D c n 𝔞 h𝔞
  obtain ⟨c0, hc⟩ := hW B D c n 𝔞 h𝔞
  refine ⟨max c0 1, fun cc hcc => ?_⟩
  obtain ⟨w1, wm⟩ := hc cc (le_of_max_le_left hcc)
  obtain ⟨l1, lm⟩ := hL B D n cc (le_of_max_le_right hcc)
  refine ⟨?_, fun u hu v hv => ?_⟩
  · have h1 : ArtinGaloisProofs.NebentypusUnitProduct.weightGroupCharacter D c n 𝔞 (normDetCharacter D 1) = 1 := Units.ext w1
    rw [ArtinGaloisProofs.NebentypusUnitProduct.inverseNebentypus_eq, map_inv, h1, l1, inv_one, inv_one, map_one, one_mul]
  · rw [ArtinGaloisProofs.NebentypusUnitProduct.inverseNebentypus_eq, ArtinGaloisProofs.NebentypusUnitProduct.inverseNebentypus_eq, ArtinGaloisProofs.NebentypusUnitProduct.inverseNebentypus_eq]
    exact ArtinGaloisProofs.NebentypusUnitProduct.units_prod _ _ (Units.ext (wm u hu v hv)) (lm u hu v hv)

end ArtinGalois.Fam
