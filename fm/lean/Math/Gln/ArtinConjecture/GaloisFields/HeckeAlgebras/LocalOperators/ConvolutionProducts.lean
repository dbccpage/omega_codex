import Gln.ArtinConjecture.GaloisFields.Statements.LevelComparison.ConvolutionOperators
set_option autoImplicit false
open CategoryTheory
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.LocalHeckeAction
open ArtinGalois.Fam ArtinGalois.BlockPermutationLemmas

section hopl
variable {B : Base} {D : Datum B} {c : Coef B} {W0 : BasicWeightData D} {n : ℕ} {𝔞 : Ideal (LevelWeightDiamondAlgebra D c 0)} {cc : ℕ}

theorem cochainMap_comp (ψ ψ' : LevelCoefficientEndomorphisms D c W0 n 𝔞 cc) : cochainMapOfHom D (ψ ≫ ψ') = cochainMapOfHom D ψ ≫ cochainMapOfHom D ψ' :=
  CategoryTheory.Functor.map_comp _ _ _
theorem cochainMap_id : cochainMapOfHom D (𝟙 _ : LevelCoefficientEndomorphisms D c W0 n 𝔞 cc) = 𝟙 _ := CategoryTheory.Functor.map_id _ _
theorem cochainMap_add (ψ ψ' : LevelCoefficientEndomorphisms D c W0 n 𝔞 cc) : cochainMapOfHom D (ψ + ψ') = cochainMapOfHom D ψ + cochainMapOfHom D ψ' :=
  CategoryTheory.Functor.map_add _

theorem cohomologyOperator_comp (ψ ψ' : LevelCoefficientEndomorphisms D c W0 n 𝔞 cc) (i : ℕ) : hop (ψ ≫ ψ') i = hop ψ' i * hop ψ i := by
  unfold hop
  rw [cochainMap_comp, HomologicalComplex.homologyMap_comp]
  rfl

theorem cohomologyOperator_id (i : ℕ) : hop (𝟙 _ : LevelCoefficientEndomorphisms D c W0 n 𝔞 cc) i = 1 := by
  unfold hop
  rw [cochainMap_id, HomologicalComplex.homologyMap_id]
  rfl

theorem hop_map_add (ψ ψ' : LevelCoefficientEndomorphisms D c W0 n 𝔞 cc) (i : ℕ) : hop (ψ + ψ') i = hop ψ i + hop ψ' i := by
  unfold hop
  rw [cochainMap_add, HomologicalComplex.homologyMap_add]
  rfl

theorem cohomologyOperator_zero (i : ℕ) : hop (0 : LevelCoefficientEndomorphisms D c W0 n 𝔞 cc) i = 0 := by
  have h := hop_map_add (0 : LevelCoefficientEndomorphisms D c W0 n 𝔞 cc) 0 i
  rw [add_zero] at h
  exact add_left_cancel (h.symm.trans (add_zero _).symm)

def homologyOpAddHom (i : ℕ) : LevelCoefficientEndomorphisms D c W0 n 𝔞 cc →+ Module.End (Rb D c n 𝔞) ((LevelQuotientCochains D c W0 n 𝔞 cc).homology i) :=
  AddMonoidHom.mk' (fun ψ => hop ψ i) (fun a b => hop_map_add a b i)

theorem hop_map_zsmul (z : ℤ) (ψ : LevelCoefficientEndomorphisms D c W0 n 𝔞 cc) (i : ℕ) : hop (z • ψ) i = z • hop ψ i :=
  map_zsmul (homologyOpAddHom (D := D) (c := c) (W0 := W0) (n := n) (𝔞 := 𝔞) (cc := cc) i) z ψ

theorem cohomologyOperator_sum {K : ℕ} (s : Finset (Fin K)) (ψ : Fin K → LevelCoefficientEndomorphisms D c W0 n 𝔞 cc) (i : ℕ) :
    hop (∑ k ∈ s, ψ k) i = ∑ k ∈ s, hop (ψ k) i :=
  map_sum (homologyOpAddHom (D := D) (c := c) (W0 := W0) (n := n) (𝔞 := 𝔞) (cc := cc) i) ψ s

end hopl

section top
variable {B : Base} {D : Datum B} {c : Coef B} {W0 : BasicWeightData D} {n : ℕ} {𝔞 : Ideal (LevelWeightDiamondAlgebra D c 0)} {cc : ℕ}
variable (Top : (FiniteAdelicGL₁₁ D → Rb D c n 𝔞) → LevelCoefficientEndomorphisms D c W0 n 𝔞 cc)

theorem top_zero (hm : ∀ f g, InGeneratedHeckeAlgebra (LevelSubgroup D n cc) (convolutionAlgebraGenerators D c n 𝔞 cc) f → InGeneratedHeckeAlgebra (LevelSubgroup D n cc) (convolutionAlgebraGenerators D c n 𝔞 cc) g →
      Top (f + g) = Top f + Top g ∧ Top (cosetConvolution₂ (LevelSubgroup D n cc) f g) = Top g ≫ Top f) : Top 0 = 0 := by
  have h := (hm 0 0 InGeneratedHeckeAlgebra.zero InGeneratedHeckeAlgebra.zero).1
  rw [add_zero] at h
  exact add_left_cancel (h.symm.trans (add_zero _).symm)

theorem top_sum (hm : ∀ f g, InGeneratedHeckeAlgebra (LevelSubgroup D n cc) (convolutionAlgebraGenerators D c n 𝔞 cc) f → InGeneratedHeckeAlgebra (LevelSubgroup D n cc) (convolutionAlgebraGenerators D c n 𝔞 cc) g →
      Top (f + g) = Top f + Top g ∧ Top (cosetConvolution₂ (LevelSubgroup D n cc) f g) = Top g ≫ Top f)
    {K : ℕ} (f : Fin K → FiniteAdelicGL₁₁ D → Rb D c n 𝔞) (hf : ∀ k, InGeneratedHeckeAlgebra (LevelSubgroup D n cc) (convolutionAlgebraGenerators D c n 𝔞 cc) (f k)) (s : Finset (Fin K)) :
    InGeneratedHeckeAlgebra (LevelSubgroup D n cc) (convolutionAlgebraGenerators D c n 𝔞 cc) (∑ k ∈ s, f k) ∧ Top (∑ k ∈ s, f k) = ∑ k ∈ s, Top (f k) := by
  induction s using Finset.induction_on with
  | empty => exact ⟨by rw [Finset.sum_empty]; exact InGeneratedHeckeAlgebra.zero, by rw [Finset.sum_empty, Finset.sum_empty, top_zero Top hm]⟩
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact ⟨InGeneratedHeckeAlgebra.add (hf a) ih.1, by rw [(hm _ _ (hf a) ih.1).1, ih.2]⟩

theorem top_foldr (i : ℕ) (h1 : Top (setIndicatorFun (LevelSubgroup D n cc : Set (FiniteAdelicGL₁₁ D))) = 𝟙 _)
    (hm : ∀ f g, InGeneratedHeckeAlgebra (LevelSubgroup D n cc) (convolutionAlgebraGenerators D c n 𝔞 cc) f → InGeneratedHeckeAlgebra (LevelSubgroup D n cc) (convolutionAlgebraGenerators D c n 𝔞 cc) g →
      Top (f + g) = Top f + Top g ∧ Top (cosetConvolution₂ (LevelSubgroup D n cc) f g) = Top g ≫ Top f)
    {Γ : Type} (gs : Γ → FiniteAdelicGL₁₁ D → Rb D c n 𝔞) (hg : ∀ g, InGeneratedHeckeAlgebra (LevelSubgroup D n cc) (convolutionAlgebraGenerators D c n 𝔞 cc) (gs g))
    (ops : Γ → Module.End (Rb D c n 𝔞) ((LevelQuotientCochains D c W0 n 𝔞 cc).homology i)) (hops : ∀ g, hop (Top (gs g)) i = ops g)
    (L : List Γ) :
    InGeneratedHeckeAlgebra (LevelSubgroup D n cc) (convolutionAlgebraGenerators D c n 𝔞 cc) ((L.map gs).foldr (cosetConvolution₂ (LevelSubgroup D n cc)) (setIndicatorFun (LevelSubgroup D n cc : Set (FiniteAdelicGL₁₁ D)))) ∧
      hop (Top ((L.map gs).foldr (cosetConvolution₂ (LevelSubgroup D n cc)) (setIndicatorFun (LevelSubgroup D n cc : Set (FiniteAdelicGL₁₁ D))))) i = (L.map ops).prod := by
  induction L with
  | nil => exact ⟨InGeneratedHeckeAlgebra.one, by rw [List.map_nil, List.map_nil, List.foldr_nil, List.prod_nil, h1, cohomologyOperator_id]⟩
  | cons g L ih =>
    rw [List.map_cons, List.map_cons, List.foldr_cons, List.prod_cons]
    exact ⟨InGeneratedHeckeAlgebra.conv (hg g) ih.1, by rw [(hm _ _ (hg g) ih.1).2, cohomologyOperator_comp, hops, ih.2]⟩

end top
end ArtinGaloisProofs.LocalHeckeAction
