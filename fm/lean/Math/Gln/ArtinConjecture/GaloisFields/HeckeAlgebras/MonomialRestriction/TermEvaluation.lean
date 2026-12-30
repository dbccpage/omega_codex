import Gln.ArtinConjecture.GaloisFields.Statements.LevelComparison.InvariantPolynomials
set_option autoImplicit false
open CategoryTheory
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.HeckeGeneratorEvaluation
open ArtinGalois.Fam ArtinGalois.BlockPermutationLemmas MvPolynomial

section gen
variable {Gp : Type} [Group Gp] {R : Type} [CommRing R] {P : Type} {b : ℕ}
  (U : Subgroup Gp) (gens : Set (Gp → R))
  (ρ : (Gp → R) → MvPolynomial (P × Fin (2 * b + 1)) R → MvPolynomial (P × Fin (2 * b + 1)) R)

def evG (e : BlockGeneratorIndex P b → Gp → R) (F : List (GeneratorWordTerm P b)) : Gp → R :=
  (F.map fun t => t.1 • (t.2.map e).foldr (cosetConvolution₂ U) (setIndicatorFun (U : Set Gp))).sum

def IsHeckeActionOnInvariants : Prop := ∀ f g, InGeneratedHeckeAlgebra U gens f → InGeneratedHeckeAlgebra U gens g → ∀ y : MvPolynomial (P × Fin (2 * b + 1)) R, IsBlockWeylInvariant y →
  IsBlockWeylInvariant (ρ f y) ∧ ρ (f + g) y = ρ f y + ρ g y ∧ ρ (cosetConvolution₂ U f g) y = ρ f (ρ g y)

variable {U gens ρ}

theorem inGeneratedHeckeAlgebra_fold (e : BlockGeneratorIndex P b → Gp → R) (he : ∀ x, e x ∈ gens) (L : List (BlockGeneratorIndex P b)) :
    InGeneratedHeckeAlgebra U gens ((L.map e).foldr (cosetConvolution₂ U) (setIndicatorFun (U : Set Gp))) := by
  induction L with
  | nil => exact InGeneratedHeckeAlgebra.one
  | cons x L ih => exact InGeneratedHeckeAlgebra.conv (InGeneratedHeckeAlgebra.gen (he x)) ih

theorem inGeneratedHeckeAlgebra_evG (e : BlockGeneratorIndex P b → Gp → R) (he : ∀ x, e x ∈ gens) (F : List (GeneratorWordTerm P b)) :
    InGeneratedHeckeAlgebra U gens (evG U e F) := by
  induction F with
  | nil => simp only [evG, List.map_nil, List.sum_nil]; exact InGeneratedHeckeAlgebra.zero
  | cons t F ih =>
    simp only [evG, List.map_cons, List.sum_cons]
    exact InGeneratedHeckeAlgebra.add (InGeneratedHeckeAlgebra.zsmul _ (inGeneratedHeckeAlgebra_fold e he _)) ih

theorem inGeneratedHeckeAlgebra_sum {ι : Type} (s : Finset ι) (f : ι → Gp → R) (hf : ∀ i, InGeneratedHeckeAlgebra U gens (f i)) :
    InGeneratedHeckeAlgebra U gens (∑ i ∈ s, f i) := by
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact InGeneratedHeckeAlgebra.zero
  | insert a s ha ih => rw [Finset.sum_insert ha]; exact InGeneratedHeckeAlgebra.add (hf a) ih

theorem rho_zero (hadd : IsHeckeActionOnInvariants U gens ρ) (y : MvPolynomial (P × Fin (2 * b + 1)) R) (hy : IsBlockWeylInvariant y) : ρ 0 y = 0 := by
  have h := (hadd 0 0 InGeneratedHeckeAlgebra.zero InGeneratedHeckeAlgebra.zero y hy).2.1
  rw [add_zero] at h
  linear_combination -h

theorem rho_sum (hadd : IsHeckeActionOnInvariants U gens ρ) {ι : Type} (s : Finset ι) (f : ι → Gp → R) (hf : ∀ i, InGeneratedHeckeAlgebra U gens (f i))
    (y : MvPolynomial (P × Fin (2 * b + 1)) R) (hy : IsBlockWeylInvariant y) : ρ (∑ i ∈ s, f i) y = ∑ i ∈ s, ρ (f i) y := by
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact rho_zero hadd y hy
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, (hadd _ _ (hf a) (inGeneratedHeckeAlgebra_sum s f hf) y hy).2.1, ih]

theorem rho_fold (hadd : IsHeckeActionOnInvariants U gens ρ) (h1 : ∀ y, IsBlockWeylInvariant y → ρ (setIndicatorFun (U : Set Gp)) y = y)
    (e : BlockGeneratorIndex P b → Gp → R) (he : ∀ x, e x ∈ gens)
    (hg : ∀ x y, IsBlockWeylInvariant y → ρ (e x) y = map (Int.castRingHom R) (heckeGeneratorPolynomial x) * y) (L : List (BlockGeneratorIndex P b))
    (y : MvPolynomial (P × Fin (2 * b + 1)) R) (hy : IsBlockWeylInvariant y) :
    ρ ((L.map e).foldr (cosetConvolution₂ U) (setIndicatorFun (U : Set Gp))) y = map (Int.castRingHom R) ((L.map heckeGeneratorPolynomial).prod) * y := by
  induction L with
  | nil => simp only [List.map_nil, List.foldr_nil, List.prod_nil, map_one, one_mul]; exact h1 y hy
  | cons x L ih =>
    simp only [List.map_cons, List.foldr_cons, List.prod_cons, map_mul]
    have hF := inGeneratedHeckeAlgebra_fold (U := U) e he L
    rw [(hadd _ _ (InGeneratedHeckeAlgebra.gen (he x)) hF y hy).2.2, hg x _ (hadd _ _ hF hF y hy).1, ih, mul_assoc]

theorem rho_evG_eq_map_evT_mul (hadd : IsHeckeActionOnInvariants U gens ρ) (hz : ∀ (z : ℤ) f, InGeneratedHeckeAlgebra U gens f → ∀ y, IsBlockWeylInvariant y → ρ (z • f) y = z • ρ f y)
    (h1 : ∀ y, IsBlockWeylInvariant y → ρ (setIndicatorFun (U : Set Gp)) y = y)
    (e : BlockGeneratorIndex P b → Gp → R) (he : ∀ x, e x ∈ gens)
    (hg : ∀ x y, IsBlockWeylInvariant y → ρ (e x) y = map (Int.castRingHom R) (heckeGeneratorPolynomial x) * y) (F : List (GeneratorWordTerm P b))
    (y : MvPolynomial (P × Fin (2 * b + 1)) R) (hy : IsBlockWeylInvariant y) :
    ρ (evG U e F) y = map (Int.castRingHom R) (evT F) * y := by
  induction F with
  | nil => simp only [evG, evT, List.map_nil, List.sum_nil, map_zero, zero_mul]; exact rho_zero hadd y hy
  | cons t F ih =>
    have hF := inGeneratedHeckeAlgebra_fold (U := U) e he t.2
    have e1 : evG U e (t :: F) = t.1 • (t.2.map e).foldr (cosetConvolution₂ U) (setIndicatorFun (U : Set Gp)) + evG U e F := by
      simp only [evG, List.map_cons, List.sum_cons]
    have e2 : evT (t :: F) = C t.1 * (t.2.map heckeGeneratorPolynomial).prod + evT F := by
      simp only [evT, List.map_cons, List.sum_cons]
    rw [e1, e2, (hadd _ _ (InGeneratedHeckeAlgebra.zsmul _ hF) (inGeneratedHeckeAlgebra_evG e he F) y hy).2.1, hz _ _ hF y hy,
      rho_fold hadd h1 e he hg _ y hy, ih, map_add, map_mul, add_mul, map_C, zsmul_eq_mul, mul_assoc]
    congr 2
end gen

end ArtinGaloisProofs.HeckeGeneratorEvaluation
