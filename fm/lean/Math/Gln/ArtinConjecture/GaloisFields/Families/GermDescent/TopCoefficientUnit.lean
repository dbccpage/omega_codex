import Gln.ArtinConjecture.GaloisFields.Families.GermDescent.ReflectedPowerRoots
import Gln.ArtinConjecture.GaloisFields.Families.SolubleDescent.HeckePolynomialSplitting
import Gln.ArtinConjecture.GaloisFields.Parts.AuxiliaryFamily
import Gln.ArtinConjecture.GaloisFields.LocalFields.CoefficientRings.Main

set_option autoImplicit false

open Polynomial Filter ArtinGalois.Fam

noncomputable section

namespace ArtinGaloisProofs.ReflectedHeckePolynomial

variable {B : Base} {D : Datum B} {c : Coef B}

theorem N_pos : 0 < D.N := by
  have := B.h7
  unfold Datum.N
  omega

theorem T_top_unit (n : ℕ) (v : PlaceOutsideLevel D n) : IsUnit (T D c n v D.N) := by
  have hN : 0 < D.N := N_pos
  have hl : (⟨D.N - 1, by omega⟩ : Fin D.N) = lastIndex₂ D := rfl
  unfold T
  rw [dif_pos ⟨hN, le_rfl⟩, hl]
  refine IsUnit.of_mul_eq_one (AbstractLevelHeckeAlgebra.mk D c (MvPolynomial.X (Sum.inr v))) ?_
  change (Ideal.Quotient.mk (heckeRelationIdeal D c n))
      (MvPolynomial.X (Sum.inl (v, lastIndex₂ D)) * MvPolynomial.X (Sum.inr v)) = (Ideal.Quotient.mk (heckeRelationIdeal D c n)) 1
  rw [Ideal.Quotient.eq]
  exact Ideal.subset_span ⟨v, rfl⟩

theorem isUnit_qz₃ {R : Type} [CommRing R] {x : R} (hx : IsUnit x) (e : ℤ) : IsUnit (ringZPow x e) := by
  unfold ringZPow
  split_ifs
  · exact hx.pow _
  · exact (hx.ringInverse).pow _

theorem isUnit_heckePolynomial_top_coeff (n : ℕ) (v : PlaceOutsideLevel D n) : IsUnit ((LevelHeckePolynomial D c n v).coeff D.N) := by
  rw [ArtinGaloisProofs.AnchorFamilyExistence.coeff_heckePolynomial_eq_ite_mem, if_pos (by simp)]
  exact ((isUnit_neg_one.pow _).mul (isUnit_qz₃ (ArtinGaloisProofs.AnchorFamilyExistence.isUnit_absNorm_goodPlace coefficientRingProperties_holds v) _)).mul (T_top_unit n v)

theorem top_unit (Z : Cmp D c) (w : RamanujanSelberg.Pl D.K) (hoff : Off D fun _ => w) :
    IsUnit (Z.π ((LimitHeckePolynomial₂ D c fun _ => w).coeff D.N)) := by
  classical
  let v : bT D c := fun n => if h : ¬ D.LiesAbovePlaceSet₂ (↑D.S0 ∪ D.AuxiliaryPlaceSet₂ n) w then
    (((isUnit_heckePolynomial_top_coeff (c := c) n ⟨w, h⟩).unit⁻¹ : (AbstractLevelHeckeAlgebra D c n)ˣ) : AbstractLevelHeckeAlgebra D c n) else 0
  refine IsUnit.of_mul_eq_one (Z.π v) ?_
  rw [← map_mul, ← sub_eq_zero, ← map_one Z.π, ← map_sub]
  apply ArtinGaloisProofs.AnchorFamilyExistence.zero_ae Z
  filter_upwards [hoff] with n hn
  change ((LimitHeckePolynomial₂ D c fun _ => w).coeff D.N) n * v n - 1 = 0
  rw [ArtinGaloisProofs.AnchorFamilyExistence.coeff_levelwiseHeckePolynomial, if_pos (by simp)]
  simp only [v, dif_pos hn]
  rw [IsUnit.mul_val_inv, sub_self]

end ArtinGaloisProofs.ReflectedHeckePolynomial
