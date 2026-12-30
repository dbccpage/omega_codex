import Gln.ArtinConjecture.GaloisFields.Families.SeparatingHeckeElement.IwasawaGenerators
set_option autoImplicit false
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.IwasawaCoefficientChange
open ArtinGalois.Fam ArtinGaloisProofs.CoefficientEnlargement₂
open DworkFamily.St (Ql)
set_option maxHeartbeats 800000

def Rep {k : ℕ} {R R' : Type} [CommRing R] [CommRing R'] (a : Fin k → R') (g : R →+* R') : AddSubmonoid R' where
  carrier := {s | ∃ S : Fin k → R, s = ∑ i, a i * g (S i)}
  zero_mem' := ⟨0, by simp⟩
  add_mem' := by
    rintro _ _ ⟨S1, rfl⟩ ⟨S2, rfl⟩
    refine ⟨S1 + S2, ?_⟩
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Pi.add_apply, map_add, mul_add]

variable {B : Base} (D : Datum B) {c c' : Coef B} (hc : c.Ep ≤ c'.Ep)

def cst (o : c'.O) (n : ℕ) : LevelWeightDiamondAlgebra D c' n := algebraMap (WeightIwasawaAlgebra D c') (LevelWeightDiamondAlgebra D c' n) (algebraMap c'.O (WeightIwasawaAlgebra D c') o)

def constantSequence (o : c'.O) : bS D c' := fun n => cst D o n

variable {k : ℕ} (E : Fin k → c'.O) (crd : Fin k → (c'.O →+ ℤ_[B.p])) (hE : ∀ x, x = ∑ i, zO c' (crd i x) * E i)
include hE

theorem monoidAlgebra_mem_Rep_coefficientMap (n : ℕ) (s : MonoidAlgebra (WeightIwasawaAlgebra D c') (DiamondGroupModPow D n)) :
    (s : LevelWeightDiamondAlgebra D c' n) ∈ Rep (fun i => cst D (E i) n) (groupAlgebraCoefficientMap D hc n) := by
  induction s using MonoidAlgebra.induction_linear with
  | zero => exact (Rep _ _).zero_mem
  | add x y hx hy => exact (Rep _ _).add_mem hx hy
  | single d a =>
    obtain ⟨X, hX⟩ := iwasawa_exists_eq_sum_mul_mapCoeff hc E crd hE a
    refine ⟨fun i => (MonoidAlgebra.single d (X i) : MonoidAlgebra (WeightIwasawaAlgebra D c) (DiamondGroupModPow D n)), ?_⟩
    have e1 : ∀ i, cst D (E i) n * groupAlgebraCoefficientMap D hc n (MonoidAlgebra.single d (X i) : MonoidAlgebra (WeightIwasawaAlgebra D c) (DiamondGroupModPow D n)) =
        (MonoidAlgebra.singleAddHom d (algebraMap c'.O (WeightIwasawaAlgebra D c') (E i) * cSW D hc (X i)) :
          MonoidAlgebra (WeightIwasawaAlgebra D c') (DiamondGroupModPow D n)) := by
      intro i
      change (MonoidAlgebra.single 1 (algebraMap c'.O (WeightIwasawaAlgebra D c') (E i)) : MonoidAlgebra (WeightIwasawaAlgebra D c') (DiamondGroupModPow D n)) *
        MonoidAlgebra.mapRingHom (DiamondGroupModPow D n) (cSW D hc) (MonoidAlgebra.single d (X i)) = _
      rw [MonoidAlgebra.mapRingHom_single, MonoidAlgebra.single_mul_single, one_mul]
      rfl
    simp only [e1]
    exact (congrArg (MonoidAlgebra.singleAddHom (M := DiamondGroupModPow D n) d) hX).trans (map_sum _ _ _)

theorem exists_eq_sum_mul_groupAlgebraCoefficientMap (n : ℕ) (s : LevelWeightDiamondAlgebra D c' n) : ∃ S : Fin k → LevelWeightDiamondAlgebra D c n, s = ∑ i, cst D (E i) n * groupAlgebraCoefficientMap D hc n (S i) :=
  monoidAlgebra_mem_Rep_coefficientMap D hc E crd hE n s

theorem exists_eq_sum_mul_quotientAlgebraCoefficientMap (n : ℕ) (t : AbstractLevelHeckeAlgebra D c' n) :
    ∃ T : Fin k → AbstractLevelHeckeAlgebra D c n, t = ∑ i, algebraMap (LevelWeightDiamondAlgebra D c' n) (AbstractLevelHeckeAlgebra D c' n) (cst D (E i) n) * quotientAlgebraCoefficientMap D hc n (T i) := by
  obtain ⟨P, rfl⟩ := Ideal.Quotient.mk_surjective t
  show Ideal.Quotient.mk (heckeRelationIdeal D c' n) P ∈ Rep (fun i => algebraMap (LevelWeightDiamondAlgebra D c' n) (AbstractLevelHeckeAlgebra D c' n) (cst D (E i) n)) (quotientAlgebraCoefficientMap D hc n)
  induction P using MvPolynomial.induction_on' with
  | monomial u s =>
    obtain ⟨S, hS⟩ := exists_eq_sum_mul_groupAlgebraCoefficientMap D hc E crd hE n s
    refine ⟨fun i => algebraMap (LevelWeightDiamondAlgebra D c n) (AbstractLevelHeckeAlgebra D c n) (S i) * AbstractLevelHeckeAlgebra.mk D c (MvPolynomial.monomial u 1), ?_⟩
    have e3 : (Ideal.Quotient.mk (heckeRelationIdeal D c' n) (MvPolynomial.monomial u s) : AbstractLevelHeckeAlgebra D c' n) =
        algebraMap (LevelWeightDiamondAlgebra D c' n) (AbstractLevelHeckeAlgebra D c' n) s * AbstractLevelHeckeAlgebra.mk D c' (MvPolynomial.monomial u 1) := by
      show Ideal.Quotient.mk (heckeRelationIdeal D c' n) (MvPolynomial.monomial u s) =
        Ideal.Quotient.mk (heckeRelationIdeal D c' n) (MvPolynomial.C s) * Ideal.Quotient.mk (heckeRelationIdeal D c' n) (MvPolynomial.monomial u 1)
      rw [← map_mul, MvPolynomial.C_mul_monomial, mul_one]
    have e4 : quotientAlgebraCoefficientMap D hc n (AbstractLevelHeckeAlgebra.mk D c (MvPolynomial.monomial u 1)) = AbstractLevelHeckeAlgebra.mk D c' (MvPolynomial.monomial u 1) := by
      rw [cTn_mk, MvPolynomial.map_monomial, map_one]
    refine e3.trans ?_
    simp only [map_mul, cTn_alg, e4]
    rw [hS, map_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_mul, mul_assoc]
  | add p q hp hq =>
    rw [map_add]
    exact (Rep _ _).add_mem hp hq

theorem exists_eq_sum_bST_mul_iota (t : bT D c') :
    ∃ ts : Fin k → bT D c, t = ∑ i, levelwiseAlgebraMap D c' (constantSequence D (E i)) * ι D hc (ts i) := by
  choose T hT using fun n => exists_eq_sum_mul_quotientAlgebraCoefficientMap D hc E crd hE n (t n)
  refine ⟨fun i n => T n i, funext fun n => ?_⟩
  refine (hT n).trans ?_
  show _ = prT D c' n (∑ i, levelwiseAlgebraMap D c' (constantSequence D (E i)) * ι D hc (fun n => T n i))
  rw [map_sum]
  rfl

end ArtinGaloisProofs.IwasawaCoefficientChange
