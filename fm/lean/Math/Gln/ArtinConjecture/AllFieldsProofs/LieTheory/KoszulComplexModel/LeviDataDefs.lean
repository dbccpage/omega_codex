import Gln.Reciprocity.RegularWeight.AutomorphicForms.GeneralLinearCohomology.Statements
import Gln.ArtinConjecture.GaloisFields.Statements.TotallyComplexFields.HighestWeightData
set_option autoImplicit false
noncomputable section
open scoped Matrix Classical
namespace ArtinAllFieldsProofs.P3_11
open AutomorphicCohomology AutomorphicCohomology.UnipotentRadicalStructureProof

def LeviExplicitStructure {E : CharactersWithLocalConditions.Fld} [NumberField E] [DecidableEq (E →+* ℂ)] {a b : ℕ} {δ : Type} [Fintype δ] [DecidableEq δ]
    (W : ArithmeticGroupCohomology.GLq E (a + b) →* Matrix δ δ ℂ) {κ : Type} [Fintype κ] [LinearOrder κ]
    (U : (κ → ℝ) → Matrix δ δ ℂ) (W' : ArithmeticGroupCohomology.GLq E a × ArithmeticGroupCohomology.GLq E b →* Matrix (Finset κ × δ) (Finset κ × δ) ℂ) : Prop :=
  ∃ (R : ((E →+* ℂ) → GL (Fin (a + b)) ℂ) →* Matrix δ δ ℂ) (e₀ : ℕ)
    (P : δ → δ → MvPolynomial ((E →+* ℂ) × Fin (a + b) × Fin (a + b)) ℂ)
    (Pm : Matrix κ ((Fin a × Fin b) × (E →+* ℂ)) ℂ) (Pn : Matrix ((Fin a × Fin b) × (E →+* ℂ)) κ ℂ)
    (h : Pn * Pm = 1) (h' : Pm * Pn = 1),
    (∀ x p q, R x p q * (∏ τ, (x τ).val.det) ^ e₀ = MvPolynomial.eval (fun z => (x z.1).val z.2.1 z.2.2) (P p q)) ∧
    (∀ γ, W γ = R fun τ => Matrix.GeneralLinearGroup.map τ γ) ∧
    (∀ y, U y = R fun τ => nG (Matrix.of fun i j => (Pn *ᵥ fun k => (y k : ℂ)) ((i, j), τ))) ∧
    ∀ x, W' x = LeviExteriorRep R Pm Pn h h'
      (fun τ => Matrix.GeneralLinearGroup.map τ x.1, fun τ => Matrix.GeneralLinearGroup.map τ x.2)

def lR {E : CharactersWithLocalConditions.Fld} [NumberField E] {N : ℕ} (l : ArtinGalois.RCt.WeightWithModels E N) :
    ((E →+* ℂ) → GL (Fin N) ℂ) →* Matrix l.δ l.δ ℂ where
  toFun x := Matrix.of fun p q => ∏ i, l.ξ i (x (AutomorphicRepresentationsGL.coE i)) (p i).1 (q i).1 *
    l.ξ' i (x (NumberField.ComplexEmbedding.conjugate (AutomorphicRepresentationsGL.coE i))) (p i).2 (q i).2
  map_one' := by
    ext p q
    simp only [Pi.one_apply, map_one, Matrix.of_apply, Matrix.one_apply]
    by_cases h : p = q
    · subst h; simp
    · obtain ⟨i, hi⟩ := Function.ne_iff.1 h
      rw [if_neg h]
      refine Finset.prod_eq_zero (Finset.mem_univ i) ?_
      by_cases h1 : (p i).1 = (q i).1
      · have h2 : (p i).2 ≠ (q i).2 := fun h2 => hi (Prod.ext h1 h2)
        simp [h2]
      · simp [h1]
  map_mul' x y := by
    ext p r
    simp only [Pi.mul_apply, map_mul, Matrix.of_apply, Matrix.mul_apply]
    simp_rw [Finset.sum_mul_sum, ← Fintype.sum_prod_type']
    rw [Finset.prod_univ_sum, Fintype.piFinset_univ]
    refine Finset.sum_congr rfl fun q _ => ?_
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun i _ => ?_
    ring

def LeviExplicitStructureOfWeight {E : CharactersWithLocalConditions.Fld} [NumberField E] [DecidableEq (E →+* ℂ)] {a b : ℕ} (l : ArtinGalois.RCt.WeightWithModels E (a + b))
    {κ : Type} [Fintype κ] [LinearOrder κ] (U : (κ → ℝ) → Matrix l.δ l.δ ℂ)
    (W' : ArithmeticGroupCohomology.GLq E a × ArithmeticGroupCohomology.GLq E b →* Matrix (Finset κ × l.δ) (Finset κ × l.δ) ℂ) : Prop :=
  ∃ (Pm : Matrix κ ((Fin a × Fin b) × (E →+* ℂ)) ℂ) (Pn : Matrix ((Fin a × Fin b) × (E →+* ℂ)) κ ℂ)
    (h : Pn * Pm = 1) (h' : Pm * Pn = 1),
    (∀ y, U y = lR l fun τ => nG (Matrix.of fun i j => (Pn *ᵥ fun k => (y k : ℂ)) ((i, j), τ))) ∧
    ∀ x, W' x = LeviExteriorRep (lR l) Pm Pn h h'
      (fun τ => Matrix.GeneralLinearGroup.map τ x.1, fun τ => Matrix.GeneralLinearGroup.map τ x.2)

end ArtinAllFieldsProofs.P3_11
