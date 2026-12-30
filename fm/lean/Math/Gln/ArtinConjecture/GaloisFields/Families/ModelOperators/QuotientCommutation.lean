import Gln.ArtinConjecture.GaloisFields.Families.ModelOperators.DoubleCosetCoefficients
import Gln.ArtinConjecture.GaloisFields.Families.HeckeActionOnComplexes.HeckeHomomorphism
set_option autoImplicit false
open CategoryTheory Matrix NumberField TensorProduct
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.ModelOperatorBaseChange
open ArtinGalois.Fam
open DworkFamily.St (Ql)

attribute [local instance] ArtinGalois.Fam.imageRingAlgebra

variable {B : Base} {D : Datum B} {c : Coef B} {n : ℕ}

def placeOf (x : FiniteModelOperatorIndex₂ D n) : RamanujanSelberg.Pl D.K :=
  match x with
  | Sum.inl (w, _) => w.1
  | Sum.inr (Sum.inl w) => w.1
  | Sum.inr (Sum.inr (Sum.inl (w, _))) => w.1
  | Sum.inr (Sum.inr (Sum.inr (w, _))) => w.1

section q
variable (W0 : BasicWeightData D) (𝔞 : Ideal (LevelWeightDiamondAlgebra D c n)) (cc : ℕ)
  (πU : ∀ w : {w : RamanujanSelberg.Pl D.K // D.LiesAbovePlaceSet₂ D.P w}, w.1.adicCompletion D.K)

theorem at2 (x : FiniteModelOperatorIndex₂ D n) (ψ : FuR D (LevelSubgroup D n cc) (coefficientModuleRep D c W0 n 𝔞 cc) ⟶ FuR D (LevelSubgroup D n cc) (coefficientModuleRep D c W0 n 𝔞 cc))
    (hψ : OpProp W0 cc x πU (coefficientModuleRep D c W0 n 𝔞 cc) (fun w => normalizedActionOnCoefficients D c W0 n 𝔞 w.1 (πU w)) (positiveMonoidAction D c W0 n 𝔞) ψ) :
    IsLocalOperatorOnDomain D c W0 n 𝔞 cc (placeOf x) ψ := by
  rcases x with ⟨w, j⟩ | w | ⟨w, i⟩ | ⟨w, i⟩
  · exact Or.inl ⟨w.2, Or.inl ⟨j.val + 1, by omega, by have := j.isLt; omega, hψ⟩⟩
  · exact Or.inr (Or.inl ⟨w.2, πU w, hψ⟩)
  · exact Or.inr (Or.inr ⟨w.2, Or.inl ⟨i.val, hψ⟩⟩)
  · exact Or.inr (Or.inr ⟨w.2, Or.inr (Or.inl ⟨i.val, hψ⟩)⟩)

theorem qcomm (h9c : OperatorsAtDistinctPlacesCommute (B := B)) (h10 : SphericalHeckeOperatorsCommute) (h11 : PositiveOperatorsCommute) (hop : OpHyp D c W0 n 𝔞 cc)
    (ψ : FiniteModelOperatorIndex₂ D n → (FuR D (LevelSubgroup D n cc) (coefficientModuleRep D c W0 n 𝔞 cc) ⟶ FuR D (LevelSubgroup D n cc) (coefficientModuleRep D c W0 n 𝔞 cc)))
    (hψ : ∀ x, OpProp W0 cc x πU (coefficientModuleRep D c W0 n 𝔞 cc) (fun w => normalizedActionOnCoefficients D c W0 n 𝔞 w.1 (πU w)) (positiveMonoidAction D c W0 n 𝔞) (ψ x))
    (x y : FiniteModelOperatorIndex₂ D n) : ψ x ≫ ψ y = ψ y ≫ ψ x := by
  by_cases hne : placeOf x ≠ placeOf y
  · exact h9c D c W0 n 𝔞 cc (ψ x) (ψ y) (placeOf x) hop (at2 W0 𝔞 cc πU x _ (hψ x))
      (Or.inl ⟨placeOf y, Ne.symm hne, at2 W0 𝔞 cc πU y _ (hψ y)⟩)
  rw [ne_eq, not_not] at hne
  have hPS : ∀ w, D.LiesAbovePlaceSet₂ D.P w → D.LiesAbovePlaceSet₂ (↑D.S0 ∪ D.AuxiliaryPlaceSet₂ n) w := fun w ⟨v, hv, h⟩ => ⟨v, Or.inl (ArtinGaloisProofs.LevelSubgroupCompactOpen.P_sub hv), h⟩
  have hRS : ∀ w, D.LiesAbovePlaceSet₂ (D.AuxiliaryPlaceSet₂ n) w → D.LiesAbovePlaceSet₂ (↑D.S0 ∪ D.AuxiliaryPlaceSet₂ n) w := fun w ⟨v, hv, h⟩ => ⟨v, Or.inr hv, h⟩
  have hx := hψ x
  have hy := hψ y
  rcases x with ⟨w, j⟩ | w | ⟨w, i⟩ | ⟨w, i⟩ <;> rcases y with ⟨w', j'⟩ | w' | ⟨w', i'⟩ | ⟨w', i'⟩ <;>
    simp only [placeOf] at hne
  · obtain rfl : w = w' := Subtype.ext hne
    exact (h10 B D c W0 n 𝔞 cc _ _ w.1 hop w.2).1 (j.val + 1) (j'.val + 1) (by omega)
      (by have := j.isLt; omega) (by omega) (by have := j'.isLt; omega) hx hy
  · exact absurd (hPS _ w'.2) (hne ▸ w.2)
  · exact absurd (hRS _ w'.2) (hne ▸ w.2)
  · exact absurd (hRS _ w'.2) (hne ▸ w.2)
  · exact absurd (hPS _ w.2) (hne.symm ▸ w'.2)
  · obtain rfl : w = w' := Subtype.ext hne
    rfl
  · exact (ArtinGaloisProofs.HeckeOperatorComposition.not_mem_P_and_mem_Rn D n _ w.2 (hne ▸ w'.2)).elim
  · exact (ArtinGaloisProofs.HeckeOperatorComposition.not_mem_P_and_mem_Rn D n _ w.2 (hne ▸ w'.2)).elim
  · exact absurd (hRS _ w.2) (hne.symm ▸ w'.2)
  · exact (ArtinGaloisProofs.HeckeOperatorComposition.not_mem_P_and_mem_Rn D n _ w'.2 (hne.symm ▸ w.2)).elim
  · exact h11 B D c W0 n 𝔞 cc _ _ w.1 hop w.2 (Or.inl ⟨i.val, hx⟩) (Or.inl ⟨i'.val, hne ▸ hy⟩)
  · exact h11 B D c W0 n 𝔞 cc _ _ w.1 hop w.2 (Or.inl ⟨i.val, hx⟩) (Or.inr (Or.inl ⟨i'.val, hne ▸ hy⟩))
  · exact absurd (hRS _ w.2) (hne.symm ▸ w'.2)
  · exact (ArtinGaloisProofs.HeckeOperatorComposition.not_mem_P_and_mem_Rn D n _ w'.2 (hne.symm ▸ w.2)).elim
  · exact h11 B D c W0 n 𝔞 cc _ _ w.1 hop w.2 (Or.inr (Or.inl ⟨i.val, hx⟩)) (Or.inl ⟨i'.val, hne ▸ hy⟩)
  · exact h11 B D c W0 n 𝔞 cc _ _ w.1 hop w.2 (Or.inr (Or.inl ⟨i.val, hx⟩)) (Or.inr (Or.inl ⟨i'.val, hne ▸ hy⟩))
end q

end ArtinGaloisProofs.ModelOperatorBaseChange
