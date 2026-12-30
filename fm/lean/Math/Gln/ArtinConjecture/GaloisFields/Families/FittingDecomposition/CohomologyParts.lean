import Gln.ArtinConjecture.GaloisFields.Statements.LevelComparison.IdentityHypotheses
import Gln.ArtinConjecture.GaloisFields.Families.FittingDecomposition.CommutingChainMaps
set_option autoImplicit false
open CategoryTheory
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.FittingPartsCommutingFamily
open ArtinGalois.Fam

section lin
variable {R : Type} [CommRing R] {X : CochainComplex (ModuleCat R) ℕ}

lemma homologyMap_smul₂ (r : R) (φ : X ⟶ X) (i : ℕ) :
    HomologicalComplex.homologyMap (r • φ) i = r • HomologicalComplex.homologyMap φ i := by
  have h : (HomologicalComplex.shortComplexFunctor (ModuleCat R) (ComplexShape.up ℕ) i).map (r • φ) =
      r • (HomologicalComplex.shortComplexFunctor (ModuleCat R) (ComplexShape.up ℕ) i).map φ := by
    ext <;> rfl
  unfold HomologicalComplex.homologyMap
  rw [h, ShortComplex.homologyMap_smul]
  rfl

lemma homologyMap_smul_sub_smul_hom (r s : R) (φ ψ : X ⟶ X) (i : ℕ) :
    (HomologicalComplex.homologyMap (r • φ - s • ψ) i).hom =
      r • (HomologicalComplex.homologyMap φ i).hom - s • (HomologicalComplex.homologyMap ψ i).hom := by
  rw [HomologicalComplex.homologyMap_sub, homologyMap_smul₂, homologyMap_smul₂, ModuleCat.hom_sub, ModuleCat.hom_smul, ModuleCat.hom_smul]

lemma comm_adj {A : Type} [Ring A] [Algebra R A] {s : Set A} (h : ∀ a ∈ s, ∀ b ∈ s, Commute a b)
    {x y : A} (hx : x ∈ Algebra.adjoin R s) (hy : y ∈ Algebra.adjoin R s) : Commute x y :=
  Algebra.commute_of_mem_adjoin_of_forall_mem_commute hy fun b hb =>
    (Algebra.commute_of_mem_adjoin_of_forall_mem_commute hx fun a ha => h b hb a ha).symm
end lin

section core
variable {B : Base} {D : Datum B} {c : Coef B} {W0 : BasicWeightData D} {n : ℕ} {𝔞 : Ideal (LevelWeightDiamondAlgebra D c 0)} {cc : ℕ}
variable (ψU : DistinguishedPlace₃ D → LevelCoefficientEndomorphisms D c W0 n 𝔞 cc) (ψP ψM : AuxiliaryLevelPlace D n → ℕ → LevelCoefficientEndomorphisms D c W0 n 𝔞 cc) (i : ℕ)

lemma blk_le : BlockSymmetricOperatorAlgebra ψP ψM i ≤ GeneratedOperatorAlgebra₂ ψU ψP ψM i := by
  apply Algebra.adjoin_mono
  rintro _ ⟨p, rfl⟩
  exact ⟨Sum.inr p, rfl⟩

lemma bas_mem (a) : bas ψU ψP ψM i a ∈ GeneratedOperatorAlgebra₂ ψU ψP ψM i := Algebra.subset_adjoin ⟨a, rfl⟩

lemma sym_le : SymmetricOperatorAlgebra ψP ψM i ≤ GeneratedOperatorAlgebra₂ ψU ψP ψM i := by
  apply Algebra.adjoin_le
  rintro _ ⟨⟨w, l⟩, rfl⟩
  refine Subalgebra.sum_mem _ fun j _ => Subalgebra.sum_mem _ fun k _ => ?_
  split_ifs
  · exact Subalgebra.mul_mem _ (Subalgebra.smul_mem _ (bas_mem ψU ψP ψM i (Sum.inr (Sum.inl (w, j)))) _)
      (Subalgebra.smul_mem _ (bas_mem ψU ψP ψM i (Sum.inr (Sum.inr (w, k)))) _)
  · exact Subalgebra.zero_mem _

lemma u3_mem (j) : (HomologicalComplex.homologyMap (U3 D c W0 n (bI D c n 𝔞) cc ψU ψP j) i).hom ∈ GeneratedOperatorAlgebra₂ ψU ψP ψM i := by
  rcases j with w | w
  · exact bas_mem ψU ψP ψM i (Sum.inl w)
  · exact bas_mem ψU ψP ψM i (Sum.inr (Sum.inl (w, ⟨B.b + 1, by omega⟩)))

lemma homologyMap_mem_operatorAlgebra (j) : (HomologicalComplex.homologyMap (N3 D c W0 n (bI D c n 𝔞) cc ψP ψM j) i).hom ∈ GeneratedOperatorAlgebra₂ ψU ψP ψM i := by
  rcases j with ⟨w, k⟩ | ⟨w, k⟩
  · dsimp only [N3]
    rw [homologyMap_smul_sub_smul_hom, HomologicalComplex.homologyMap_id, ModuleCat.hom_id]
    exact Subalgebra.sub_mem _ (Subalgebra.smul_mem _ (bas_mem ψU ψP ψM i (Sum.inr (Sum.inl (w, k)))) _)
      (Subalgebra.smul_mem _ (Subalgebra.one_mem _) _)
  · dsimp only [N3]
    rw [homologyMap_smul_sub_smul_hom]
    exact Subalgebra.sub_mem _ (Subalgebra.smul_mem _ (bas_mem ψU ψP ψM i (Sum.inr (Sum.inr (w, k)))) _)
      (Subalgebra.smul_mem _ (bas_mem ψU ψP ψM i (Sum.inr (Sum.inl (w, ⟨B.b + 1, by omega⟩)))) _)
end core
end ArtinGaloisProofs.FittingPartsCommutingFamily
