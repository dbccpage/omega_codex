import Gln.ArtinConjecture.GaloisFields.Statements.LevelComparison.Hypotheses
import Gln.ArtinConjecture.GaloisFields.HeckeAlgebras.OperatorExistence.SupportRepresentatives
set_option autoImplicit false
open CategoryTheory
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.ResCorCochainOperators
open ArtinGalois.Fam
variable {B : Base} (D : Datum B) (c : Coef B)

instance dn0_sub : Subsingleton (DiamondGroupModPow D 0) := by
  have : Subsingleton (ZMod (B.p ^ 0)) := by rw [pow_zero]; infer_instance
  change Subsingleton (Multiplicative (Fin D.r → ZMod (B.p ^ 0)))
  infer_instance

lemma of0 (d : DiamondGroupModPow D 0) : LevelWeightDiamondAlgebra.of D c d = 1 := by
  rw [Subsingleton.elim d 1]; exact map_one (MonoidAlgebra.of (WeightIwasawaAlgebra D c) (DiamondGroupModPow D 0))

lemma lift_single {n : ℕ} (d : DiamondGroupModPow D n) (b : WeightIwasawaAlgebra D c) :
    MonoidAlgebra.liftNCRingHom (RingHom.id (WeightIwasawaAlgebra D c)) (1 : DiamondGroupModPow D n →* WeightIwasawaAlgebra D c) (fun _ _ => Commute.one_right _)
      (MonoidAlgebra.single d b) = b := by
  rw [MonoidAlgebra.liftNCRingHom_single]; simp

lemma alg_single {n : ℕ} (b : WeightIwasawaAlgebra D c) : algebraMap (WeightIwasawaAlgebra D c) (LevelWeightDiamondAlgebra D c n) b = MonoidAlgebra.single 1 b := rfl

lemma toLevelZeroQuotient_of {n : ℕ} (𝔞 : Ideal (LevelWeightDiamondAlgebra D c 0)) (d : DiamondGroupModPow D n) : toLevelZeroQuotient n 𝔞 (LevelWeightDiamondAlgebra.of D c d) = 1 := by
  show Ideal.Quotient.mk 𝔞 (algebraMap (WeightIwasawaAlgebra D c) (LevelWeightDiamondAlgebra D c 0) (MonoidAlgebra.liftNCRingHom (RingHom.id (WeightIwasawaAlgebra D c))
    (1 : DiamondGroupModPow D n →* WeightIwasawaAlgebra D c) (fun _ _ => Commute.one_right _) (MonoidAlgebra.single d 1))) = 1
  rw [lift_single, map_one, map_one]

lemma toLevelZeroQuotient_algebraMap {n : ℕ} (𝔞 : Ideal (LevelWeightDiamondAlgebra D c 0)) (s : WeightIwasawaAlgebra D c) :
    toLevelZeroQuotient n 𝔞 (algebraMap (WeightIwasawaAlgebra D c) (LevelWeightDiamondAlgebra D c n) s) = Ideal.Quotient.mk 𝔞 (algebraMap (WeightIwasawaAlgebra D c) (LevelWeightDiamondAlgebra D c 0) s) := by
  show Ideal.Quotient.mk 𝔞 (algebraMap (WeightIwasawaAlgebra D c) (LevelWeightDiamondAlgebra D c 0) (MonoidAlgebra.liftNCRingHom (RingHom.id (WeightIwasawaAlgebra D c))
    (1 : DiamondGroupModPow D n →* WeightIwasawaAlgebra D c) (fun _ _ => Commute.one_right _) (MonoidAlgebra.single 1 s))) = _
  rw [lift_single]

noncomputable def levelZeroToWeightAlgebra : LevelWeightDiamondAlgebra D c 0 →+* WeightIwasawaAlgebra D c :=
  MonoidAlgebra.liftNCRingHom (RingHom.id _) (1 : DiamondGroupModPow D 0 →* WeightIwasawaAlgebra D c) fun _ _ => Commute.one_right _

lemma s0_eq (x : LevelWeightDiamondAlgebra D c 0) : algebraMap (WeightIwasawaAlgebra D c) (LevelWeightDiamondAlgebra D c 0) (levelZeroToWeightAlgebra D c x) = x := by
  have : (algebraMap (WeightIwasawaAlgebra D c) (LevelWeightDiamondAlgebra D c 0)).comp (levelZeroToWeightAlgebra D c) = RingHom.id _ := by
    refine MonoidAlgebra.ringHom_ext (fun b => ?_) (fun g => ?_)
    · show algebraMap (WeightIwasawaAlgebra D c) (LevelWeightDiamondAlgebra D c 0) (levelZeroToWeightAlgebra D c (MonoidAlgebra.single 1 b)) = MonoidAlgebra.single 1 b
      have h : levelZeroToWeightAlgebra D c (MonoidAlgebra.single 1 b) = b := lift_single D c (n := 0) 1 b
      rw [h]; rfl
    · rw [Subsingleton.elim g 1]
      show algebraMap (WeightIwasawaAlgebra D c) (LevelWeightDiamondAlgebra D c 0) (levelZeroToWeightAlgebra D c (MonoidAlgebra.single 1 1)) = MonoidAlgebra.single 1 1
      have h : levelZeroToWeightAlgebra D c (MonoidAlgebra.single 1 1) = 1 := lift_single D c (n := 0) 1 1
      rw [h]; rfl
  exact congrArg (fun f => f x) this

lemma toLevelZeroQuotient_surjective (n : ℕ) (𝔞 : Ideal (LevelWeightDiamondAlgebra D c 0)) : Function.Surjective (toLevelZeroQuotient (c := c) n 𝔞) := by
  intro y
  obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective y
  exact ⟨algebraMap (WeightIwasawaAlgebra D c) (LevelWeightDiamondAlgebra D c n) (levelZeroToWeightAlgebra D c x), by rw [toLevelZeroQuotient_algebraMap, s0_eq]⟩

lemma quotientComparison_bijective (n : ℕ) (𝔞 : Ideal (LevelWeightDiamondAlgebra D c 0)) : Function.Bijective (quotientToLevelZeroQuotient D c n 𝔞) :=
  ⟨RingHom.kerLift_injective _, fun y => by
    obtain ⟨x, rfl⟩ := toLevelZeroQuotient_surjective D c n 𝔞 y
    exact ⟨Ideal.Quotient.mk _ x, rfl⟩⟩

variable {D c}

lemma quotientComparison_mk {n : ℕ} {𝔞 : Ideal (LevelWeightDiamondAlgebra D c 0)} (x : LevelWeightDiamondAlgebra D c n) :
    quotientToLevelZeroQuotient D c n 𝔞 (Ideal.Quotient.mk _ x) = toLevelZeroQuotient n 𝔞 x := rfl

lemma quotientComparison_algebraMap {n : ℕ} {𝔞 : Ideal (LevelWeightDiamondAlgebra D c 0)} (o : c.O) :
    quotientToLevelZeroQuotient D c n 𝔞 (algebraMap c.O (LevelWeightDiamondAlgebra D c n ⧸ bI D c n 𝔞) o) = algebraMap c.O (LevelWeightDiamondAlgebra D c 0 ⧸ 𝔞) o := by
  show toLevelZeroQuotient n 𝔞 (algebraMap (WeightIwasawaAlgebra D c) (LevelWeightDiamondAlgebra D c n) (algebraMap c.O (WeightIwasawaAlgebra D c) o)) = _
  rw [toLevelZeroQuotient_algebraMap]; rfl

lemma phiB_inverseNebentypus {n : ℕ} {𝔞 : Ideal (LevelWeightDiamondAlgebra D c 0)} (u : FiniteAdelicGL₁₁ D) :
    quotientToLevelZeroQuotient D c n 𝔞 ((inverseNebentypus D c n (bI D c n 𝔞) u : (LevelWeightDiamondAlgebra D c n ⧸ bI D c n 𝔞)ˣ) : LevelWeightDiamondAlgebra D c n ⧸ bI D c n 𝔞) =
      ((inverseNebentypus D c 0 𝔞 u : (LevelWeightDiamondAlgebra D c 0 ⧸ 𝔞)ˣ) : LevelWeightDiamondAlgebra D c 0 ⧸ 𝔞) := by
  simp only [inverseNebentypus, Units.val_mul, Units.coe_map, quotientComparison_mk]
  simp only [RingHom.toMonoidHom_eq_coe, MonoidHom.coe_coe, quotientComparison_mk, map_mul, toLevelZeroQuotient_algebraMap]
  congr 1
  erw [MonoidHom.coe_toHomUnits, MonoidHom.coe_toHomUnits]
  exact (toLevelZeroQuotient_of D c 𝔞 (logLowerBlockDet D n u)⁻¹).trans
    ((congrArg (Ideal.Quotient.mk 𝔞) (of0 D c (logLowerBlockDet D 0 u)⁻¹)).trans (map_one _)).symm

lemma phiB_mk_algebraMap_iwasawa {n : ℕ} {𝔞 : Ideal (LevelWeightDiamondAlgebra D c 0)} (x : FiniteAdelicGL₁₁ D) :
    quotientToLevelZeroQuotient D c n 𝔞 (Ideal.Quotient.mk _ (algebraMap (WeightIwasawaAlgebra D c) (LevelWeightDiamondAlgebra D c n) ((ArtinSoluble.Iwasawa.of (A := c.O)) (normDetCharacter D x)⁻¹) *
      LevelWeightDiamondAlgebra.of D c (logUnitPartLeviLowerBlockDet D n x)⁻¹)) = ((inverseNebentypus D c 0 𝔞 x : (LevelWeightDiamondAlgebra D c 0 ⧸ 𝔞)ˣ) : LevelWeightDiamondAlgebra D c 0 ⧸ 𝔞) := by
  rw [quotientComparison_mk, map_mul, toLevelZeroQuotient_algebraMap, toLevelZeroQuotient_of, mul_one]
  simp only [inverseNebentypus, Units.val_mul, Units.coe_map]
  simp only [RingHom.toMonoidHom_eq_coe, MonoidHom.coe_coe, map_mul]
  erw [MonoidHom.coe_toHomUnits, MonoidHom.coe_toHomUnits]
  refine (mul_one _).symm.trans (congrArg _ ?_)
  exact ((congrArg (Ideal.Quotient.mk 𝔞) (of0 D c (logLowerBlockDet D 0 x)⁻¹)).trans (map_one _)).symm

variable (D c)
def eR (n : ℕ) (𝔞 : Ideal (LevelWeightDiamondAlgebra D c 0)) : (LevelWeightDiamondAlgebra D c n ⧸ bI D c n 𝔞) ≃ₗ[c.O] (LevelWeightDiamondAlgebra D c 0 ⧸ 𝔞) :=
  LinearEquiv.ofBijective
    { toFun := quotientToLevelZeroQuotient D c n 𝔞, map_add' := map_add _, map_smul' := fun o x => by
        rw [Algebra.smul_def, map_mul, quotientComparison_algebraMap, ← Algebra.smul_def]; rfl }
    (quotientComparison_bijective D c n 𝔞)

def eM (W0 : BasicWeightData D) (n : ℕ) (𝔞 : Ideal (LevelWeightDiamondAlgebra D c 0)) : LatticeCoefficientModule D c W0 n (bI D c n 𝔞) ≃ₗ[c.O] LatticeCoefficientModule D c W0 0 𝔞 :=
  TensorProduct.congr (eR D c n 𝔞) (LinearEquiv.refl c.O _)
variable {D c}

lemma eM_tmul {W0 : BasicWeightData D} {n : ℕ} {𝔞 : Ideal (LevelWeightDiamondAlgebra D c 0)} (a : LevelWeightDiamondAlgebra D c n ⧸ bI D c n 𝔞) (v : DescendedBasicLattice c W0) :
    eM D c W0 n 𝔞 (a ⊗ₜ v) = quotientToLevelZeroQuotient D c n 𝔞 a ⊗ₜ v := rfl

lemma eM_smul {W0 : BasicWeightData D} {n : ℕ} {𝔞 : Ideal (LevelWeightDiamondAlgebra D c 0)} (r : LevelWeightDiamondAlgebra D c n ⧸ bI D c n 𝔞) (x : LatticeCoefficientModule D c W0 n (bI D c n 𝔞)) :
    eM D c W0 n 𝔞 (r • x) = quotientToLevelZeroQuotient D c n 𝔞 r • eM D c W0 n 𝔞 x := by
  induction x using TensorProduct.induction_on with
  | zero => simp
  | tmul a v => rw [TensorProduct.smul_tmul', eM_tmul, eM_tmul, TensorProduct.smul_tmul', smul_eq_mul, smul_eq_mul, map_mul]
  | add x y hx hy => rw [smul_add, map_add, map_add, hx, hy, smul_add]

lemma coefficientComparison_baseChange {W0 : BasicWeightData D} {n : ℕ} {𝔞 : Ideal (LevelWeightDiamondAlgebra D c 0)} (L : DescendedBasicLattice c W0 →ₗ[c.O] DescendedBasicLattice c W0) (x : LatticeCoefficientModule D c W0 n (bI D c n 𝔞)) :
    eM D c W0 n 𝔞 (LinearMap.baseChange _ L x) = LinearMap.baseChange _ L (eM D c W0 n 𝔞 x) := by
  induction x using TensorProduct.induction_on with
  | zero => simp
  | tmul a v => rw [LinearMap.baseChange_tmul, eM_tmul, eM_tmul, LinearMap.baseChange_tmul]
  | add x y hx hy => rw [map_add, map_add, hx, hy, map_add, map_add]

end ArtinGaloisProofs.ResCorCochainOperators
