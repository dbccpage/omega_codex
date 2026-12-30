import Gln.ArtinConjecture.AllFieldsProofs.LieTheory.KoszulComplexModel.Defs
import Gln.ArtinConjecture.AllFieldsProofs.AutomorphicForms.BalancedParabolicStep.PolynomialEntries
import Gln.Reciprocity.RegularWeight.AutomorphicForms.GeneralLinearCohomology.StrongApproximation
set_option autoImplicit false
noncomputable section
open scoped Classical Matrix
namespace ArtinAllFieldsLemmas.ProductAlgebraicRepresentation
open ArtinAllFieldsLemmas.LeviStructureConstruction (dX eval_detPoly_at)

theorem isAlgebraicLeviRep_of_factors {c : Type} [Fintype c] {a b : ℕ} {m : Type} [Fintype m] [DecidableEq m]
    (ρ : (c → GL (Fin a) ℂ) × (c → GL (Fin b) ℂ) →* Matrix m m ℂ)
    (h₁ : ∃ (e₁ : ℕ) (P₁ : m → m → MvPolynomial (c × Fin a × Fin a) ℂ), ∀ x p q,
      ρ (x, 1) p q * (∏ τ, (x τ).val.det) ^ e₁ = MvPolynomial.eval (fun z => (x z.1).val z.2.1 z.2.2) (P₁ p q))
    (h₂ : ∃ (e₂ : ℕ) (P₂ : m → m → MvPolynomial (c × Fin b × Fin b) ℂ), ∀ y p q,
      ρ (1, y) p q * (∏ τ, (y τ).val.det) ^ e₂ = MvPolynomial.eval (fun z => (y z.1).val z.2.1 z.2.2) (P₂ p q)) :
    ArtinAllFieldsProofs.P3_11.KosG.IsAlgebraicLeviRep ρ := by
  obtain ⟨e₁, P₁, hP₁⟩ := h₁
  obtain ⟨e₂, P₂, hP₂⟩ := h₂
  refine ⟨e₁ + e₂, fun p q => (∑ r, MvPolynomial.rename Sum.inl (P₁ p r) * MvPolynomial.rename Sum.inr (P₂ r q)) *
    (MvPolynomial.rename Sum.inl ((∏ τ, dX τ) ^ e₂) * MvPolynomial.rename Sum.inr ((∏ τ, dX τ) ^ e₁)), fun z p q => ?_⟩
  obtain ⟨x, y⟩ := z
  have hm : ρ (x, y) = ρ (x, 1) * ρ (1, y) := by rw [← map_mul]; simp
  simp only [map_sum, map_mul, MvPolynomial.eval_rename, Function.comp_def, Sum.elim_inl, Sum.elim_inr, map_pow,
    map_prod, eval_detPoly_at, ← hP₁, ← hP₂]
  rw [hm, Matrix.mul_apply, Finset.sum_mul, Finset.sum_mul, Finset.prod_mul_distrib]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [mul_pow, pow_add, pow_add]
  ring

end ArtinAllFieldsLemmas.ProductAlgebraicRepresentation

open ArtinAllFieldsProofs.P3_11 ArtinAllFieldsProofs.P3_11.KosG in
theorem ArtinAllFieldsProofs.P3_11.rcPol_holds : ArtinAllFieldsProofs.P3_11.RcPol := by
  unfold ArtinAllFieldsProofs.P3_11.RcPol
  intro E _ a b l
  obtain ⟨e, P, hP⟩ := ArtinAllFieldsLemmas.LeviStructureConstruction.lR_pol l
  obtain ⟨h₁, h₂⟩ := AutomorphicCohomology.FactorwiseAlgebraicity.algebraicInEachFactor_holds (E →+* ℂ) (Fin (rE E * (a * b))) l.δ a b (lR l) e P
    (IndexPermutationMatrix₂ E a b) (Pe' E a b) (inv_mul_indexPermutationMatrix E a b) (Pe_mul_rightInverse E a b) hP
  exact ArtinAllFieldsLemmas.ProductAlgebraicRepresentation.isAlgebraicLeviRep_of_factors (RcM l) h₁ h₂
