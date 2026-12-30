import Gln.ArtinConjecture.GaloisFields.Families.CoefficientEnlargement.IwasawaCoefficientMap
set_option autoImplicit false
open Filter Polynomial
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.CoefficientEnlargement₂
open ArtinGalois.Fam
open DworkFamily.St (Ql)
set_option maxHeartbeats 800000
variable {B : Base} (D : Datum B)

def iwasawaAugmentation (c : Coef B) : WeightIwasawaAlgebra D c →+* c.O :=
  (ArtinSoluble.Iwasawa.evalLevel (RingHom.id c.O) (1 : WeightGroup D →* c.Oˣ) ⊤ (fun _ _ => rfl)).comp
    (ArtinSoluble.Iwasawa.proj (⊤ : OpenSubgroup (WeightGroup D))).toRingHom

def levelGroupAlgebraAugmentation (c : Coef B) (n : ℕ) : LevelWeightDiamondAlgebra D c n →+* c.O :=
  (MonoidAlgebra.liftNCRingHom (iwasawaAugmentation D c) (1 : DiamondGroupModPow D n →* c.O) (fun _ _ => Commute.all _ _) :
    MonoidAlgebra (WeightIwasawaAlgebra D c) (DiamondGroupModPow D n) →+* c.O)

theorem relationIdeal_le_ker_augmentation (c : Coef B) (n : ℕ) :
    heckeRelationIdeal D c n ≤ RingHom.ker (MvPolynomial.eval₂Hom (levelGroupAlgebraAugmentation D c n) fun _ => (1 : c.O)) := by
  refine Ideal.span_le.2 ?_
  rintro _ ⟨w, rfl⟩
  simp

def heckeAlgebraAugmentation (c : Coef B) (n : ℕ) : AbstractLevelHeckeAlgebra D c n →+* c.O :=
  Ideal.Quotient.lift (heckeRelationIdeal D c n) (MvPolynomial.eval₂Hom (levelGroupAlgebraAugmentation D c n) fun _ => (1 : c.O))
    (fun _a ha => relationIdeal_le_ker_augmentation D c n ha)

variable {c c' : Coef B} (h : c.Ep ≤ c'.Ep)

theorem isUnit_O {c c' : Coef B} (N : ℕ) (hu : IsUnit (N : c'.O)) : IsUnit (N : c.O) := by
  obtain ⟨u, hu⟩ := hu
  have h1 : ((N : c'.O) : Ql B.p) * ((u⁻¹ : c'.Oˣ) : c'.O) = 1 := by
    rw [← Subring.coe_mul, ← hu, Units.mul_inv, Subring.coe_one]
  have h1' : ((N : Ql B.p)) * (((u⁻¹ : c'.Oˣ) : c'.O) : Ql B.p) = 1 := by simpa using h1
  have hv : (((u⁻¹ : c'.Oˣ) : c'.O) : Ql B.p) = (N : Ql B.p)⁻¹ := (eq_inv_of_mul_eq_one_right h1')
  have hmem : (N : Ql B.p)⁻¹ ∈ Oof B c.Ep := by
    refine Subring.mem_inf.2 ⟨?_, ?_⟩
    · exact c.Ep.inv_mem (c.Ep.natCast_mem N)
    · rw [← hv]
      exact (Subring.mem_inf.1 ((u⁻¹ : c'.Oˣ) : c'.O).2).2
  have hN : (N : Ql B.p) ≠ 0 := left_ne_zero_of_mul_eq_one h1'
  refine IsUnit.of_mul_eq_one (a := (N : c.O)) ⟨_, hmem⟩ (Subtype.ext ?_)
  simp [hN]

theorem isUnit_nat {n : ℕ} (N : ℕ) (hu : IsUnit (N : AbstractLevelHeckeAlgebra D c' n)) : IsUnit (N : AbstractLevelHeckeAlgebra D c n) := by
  have h1 : IsUnit (N : c'.O) := by simpa using hu.map (heckeAlgebraAugmentation D c' n)
  have h2 := (isUnit_O (c := c) N h1).map
    ((algebraMap (LevelWeightDiamondAlgebra D c n) (AbstractLevelHeckeAlgebra D c n)).comp ((algebraMap (WeightIwasawaAlgebra D c) (LevelWeightDiamondAlgebra D c n)).comp (algebraMap c.O (WeightIwasawaAlgebra D c))))
  simpa using h2

theorem map_inv_nat {n : ℕ} (N : ℕ) :
    quotientAlgebraCoefficientMap D h n (Ring.inverse (N : AbstractLevelHeckeAlgebra D c n)) = Ring.inverse (N : AbstractLevelHeckeAlgebra D c' n) := by
  by_cases hu : IsUnit (N : AbstractLevelHeckeAlgebra D c n)
  · obtain ⟨u, hu⟩ := hu
    rw [← map_natCast (quotientAlgebraCoefficientMap D h n) N, ← hu, Ring.inverse_unit,
      show quotientAlgebraCoefficientMap D h n (u : AbstractLevelHeckeAlgebra D c n) = ((Units.map (quotientAlgebraCoefficientMap D h n : AbstractLevelHeckeAlgebra D c n →* AbstractLevelHeckeAlgebra D c' n) u : (AbstractLevelHeckeAlgebra D c' n)ˣ) : AbstractLevelHeckeAlgebra D c' n)
        from rfl, Ring.inverse_unit, ← map_inv]
    rfl
  · have hu' : ¬ IsUnit (N : AbstractLevelHeckeAlgebra D c' n) := fun h' => hu (isUnit_nat D N h')
    rw [Ring.inverse_non_unit _ hu, Ring.inverse_non_unit _ hu', map_zero]

theorem quotientAlgebraCoefficientMap_qz {n : ℕ} (N : ℕ) (e : ℤ) : quotientAlgebraCoefficientMap D h n (ringZPow (N : AbstractLevelHeckeAlgebra D c n) e) = ringZPow (N : AbstractLevelHeckeAlgebra D c' n) e := by
  unfold ringZPow
  split_ifs
  · rw [map_pow, map_natCast]
  · rw [map_pow, map_inv_nat]

theorem map_Hn_coefficient_enlargement (n : ℕ) (w : PlaceOutsideLevel D n) : (LevelHeckePolynomial D c n w).map (quotientAlgebraCoefficientMap D h n) = LevelHeckePolynomial D c' n w := by
  unfold LevelHeckePolynomial
  rw [← Polynomial.coe_mapRingHom, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Polynomial.coe_mapRingHom, Polynomial.map_monomial]
  congr 1
  rw [map_mul, map_mul, map_pow, map_neg, map_one, quotientAlgebraCoefficientMap_qz, cTn_T]

theorem map_HW_coefficient_enlargement (w : ℕ → RamanujanSelberg.Pl D.K) : (LimitHeckePolynomial₂ D c w).map (ι D h) = LimitHeckePolynomial₂ D c' w := by
  unfold LimitHeckePolynomial₂
  rw [← Polynomial.coe_mapRingHom, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Polynomial.coe_mapRingHom, Polynomial.map_monomial]
  congr 1
  funext n
  rw [ι_at]
  split_ifs <;> first | exact map_one _ | exact map_zero _ | rw [← Polynomial.coeff_map, map_Hn_coefficient_enlargement]

end ArtinGaloisProofs.CoefficientEnlargement₂
