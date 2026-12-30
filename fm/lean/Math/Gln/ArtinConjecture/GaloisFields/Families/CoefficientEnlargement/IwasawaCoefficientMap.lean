import Gln.ArtinConjecture.GaloisFields.Statements.HidaFamilies.Loci
set_option autoImplicit false
open Filter Polynomial
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.CoefficientEnlargement₂
open ArtinGalois.Fam
open DworkFamily.St (Ql)
set_option maxHeartbeats 800000
variable {B : Base} (D : Datum B) {c c' : Coef B} (h : c.Ep ≤ c'.Ep)

def cSW : WeightIwasawaAlgebra D c →+* WeightIwasawaAlgebra D c' := ArtinSoluble.Iwasawa.mapCoeff _ (Coef.inc h)

def groupAlgebraCoefficientMap (n : ℕ) : LevelWeightDiamondAlgebra D c n →+* LevelWeightDiamondAlgebra D c' n :=
  (MonoidAlgebra.mapRingHom (DiamondGroupModPow D n) (cSW D h) : MonoidAlgebra (WeightIwasawaAlgebra D c) (DiamondGroupModPow D n) →+* MonoidAlgebra (WeightIwasawaAlgebra D c') (DiamondGroupModPow D n))

theorem relationIdeal_le_comap (n : ℕ) : heckeRelationIdeal D c n ≤ (heckeRelationIdeal D c' n).comap (MvPolynomial.map (groupAlgebraCoefficientMap D h n)) := by
  refine Ideal.span_le.2 ?_
  rintro _ ⟨w, rfl⟩
  simp only [SetLike.mem_coe, Ideal.mem_comap, map_sub, map_mul, MvPolynomial.map_X, map_one]
  exact Ideal.subset_span ⟨w, rfl⟩

def quotientAlgebraCoefficientMap (n : ℕ) : AbstractLevelHeckeAlgebra D c n →+* AbstractLevelHeckeAlgebra D c' n :=
  Ideal.Quotient.lift (heckeRelationIdeal D c n) ((Ideal.Quotient.mk (heckeRelationIdeal D c' n)).comp (MvPolynomial.map (groupAlgebraCoefficientMap D h n)))
    (fun _a ha => Ideal.Quotient.eq_zero_iff_mem.2 (relationIdeal_le_comap D h n ha))

def ι : bT D c →+* bT D c' :=
  (RingHom.pi fun n => (quotientAlgebraCoefficientMap D h n).comp (Pi.evalRingHom (fun n => AbstractLevelHeckeAlgebra D c n) n) : (∀ n, AbstractLevelHeckeAlgebra D c n) →+* ∀ n, AbstractLevelHeckeAlgebra D c' n)

def cbS : bS D c →+* bS D c' :=
  (RingHom.pi fun n => (groupAlgebraCoefficientMap D h n).comp (Pi.evalRingHom (fun n => LevelWeightDiamondAlgebra D c n) n) : (∀ n, LevelWeightDiamondAlgebra D c n) →+* ∀ n, LevelWeightDiamondAlgebra D c' n)

theorem ι_at (t : bT D c) (n : ℕ) : ι D h t n = quotientAlgebraCoefficientMap D h n (t n) := rfl
theorem limitCoefficientMap_apply (s : bS D c) (n : ℕ) : (show ∀ n, LevelWeightDiamondAlgebra D c' n from cbS D h s) n = groupAlgebraCoefficientMap D h n ((show ∀ n, LevelWeightDiamondAlgebra D c n from s) n) := rfl

theorem cTn_mk (n : ℕ) (P : MvPolynomial (Gen D n) (LevelWeightDiamondAlgebra D c n)) :
    quotientAlgebraCoefficientMap D h n (AbstractLevelHeckeAlgebra.mk D c P) = AbstractLevelHeckeAlgebra.mk D c' (MvPolynomial.map (groupAlgebraCoefficientMap D h n) P) := rfl

theorem cTn_alg (n : ℕ) (s : LevelWeightDiamondAlgebra D c n) :
    quotientAlgebraCoefficientMap D h n (algebraMap (LevelWeightDiamondAlgebra D c n) (AbstractLevelHeckeAlgebra D c n) s) = algebraMap (LevelWeightDiamondAlgebra D c' n) (AbstractLevelHeckeAlgebra D c' n) (groupAlgebraCoefficientMap D h n s) := by
  change quotientAlgebraCoefficientMap D h n (AbstractLevelHeckeAlgebra.mk D c (MvPolynomial.C s)) = AbstractLevelHeckeAlgebra.mk D c' (MvPolynomial.C (groupAlgebraCoefficientMap D h n s))
  rw [cTn_mk, MvPolynomial.map_C]

theorem cTn_T (n : ℕ) (w : PlaceOutsideLevel D n) (i : ℕ) : quotientAlgebraCoefficientMap D h n (T D c n w i) = T D c' n w i := by
  unfold T
  split_ifs <;> simp only [cTn_mk, MvPolynomial.map_X, map_one, map_zero]

theorem coefficientMap_levelwiseAlgebraMap (s : bS D c) : ι D h (levelwiseAlgebraMap D c s) = levelwiseAlgebraMap D c' (cbS D h s) := by
  funext n
  exact cTn_alg D h n _

theorem cSn_alg (n : ℕ) (a : WeightIwasawaAlgebra D c) :
    groupAlgebraCoefficientMap D h n (algebraMap (WeightIwasawaAlgebra D c) (LevelWeightDiamondAlgebra D c n) a) = algebraMap (WeightIwasawaAlgebra D c') (LevelWeightDiamondAlgebra D c' n) (cSW D h a) := by
  change MonoidAlgebra.mapRingHom (DiamondGroupModPow D n) (cSW D h) (MonoidAlgebra.single 1 a) = MonoidAlgebra.single 1 (cSW D h a)
  rw [MonoidAlgebra.mapRingHom_single]

theorem cSn_of (n : ℕ) (d : DiamondGroupModPow D n) : groupAlgebraCoefficientMap D h n (LevelWeightDiamondAlgebra.of D c d) = LevelWeightDiamondAlgebra.of D c' d := by
  change MonoidAlgebra.mapRingHom (DiamondGroupModPow D n) (cSW D h) (MonoidAlgebra.single d 1) = MonoidAlgebra.single d 1
  rw [MonoidAlgebra.mapRingHom_single, map_one]

end ArtinGaloisProofs.CoefficientEnlargement₂
