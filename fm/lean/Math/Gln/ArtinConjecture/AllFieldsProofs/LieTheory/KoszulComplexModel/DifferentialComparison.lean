import Gln.ArtinConjecture.AllFieldsProofs.LieTheory.KoszulComplexModel.Defs
set_option autoImplicit false
noncomputable section
open scoped Classical Matrix

namespace ArtinAllFieldsLemmas.KoszulBlockFamily
open ArtinAllFieldsProofs.P3_11 ArtinAllFieldsProofs.P3_11.KosG ArtinAllFieldsProofs.P3_11.KosC ArtinAllFieldsProofs.P3_11.KosM ArtinAllFieldsProofs.P3_11.KosA

theorem sum_rootVectorIndex {r a b : ℕ} {M : Type} [AddCommMonoid M] (f : Fin (r * (a * b)) → M) :
    ∑ j, f j = ∑ t : Fin r, ∑ x : Fin a, ∑ y : Fin b, f (rootVectorIndex t x y) := by
  rw [← finProdFinEquiv.sum_comp f, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun t _ => ?_
  rw [← finProdFinEquiv.sum_comp (fun i => f (finProdFinEquiv (t, i))), Fintype.sum_prod_type]
  rfl

theorem blockOperatorAtRoot_rootVectorIndex {r a b : ℕ} {δ : Type} (F : Fin r → Fin (a + b) → Fin (a + b) → Matrix δ δ ℂ)
    (t : Fin r) (x : Fin a) (y : Fin b) :
    blockOperatorAtRoot F (rootVectorIndex t x y) = F t (Fin.castAdd b x) (Fin.natAdd a y) := by
  simp [blockOperatorAtRoot, rootVectorIndex]

theorem koszulOperatorMatrix_mulVec {κ δ : Type} [Fintype κ] [LinearOrder κ] [Fintype δ] (D : κ → Matrix δ δ ℂ)
    (ψ : Finset κ × δ → ℂ) (S : Finset κ) (p : δ) :
    (koszulOperatorMatrix D *ᵥ ψ) (S, p) =
      ∑ j ∈ S, (-1 : ℂ) ^ (S.filter (· < j)).card * (D j *ᵥ fun q => ψ (S.erase j, q)) p := by
  show (∑ x : Finset κ × δ, (∑ j ∈ S, if x.1 = S.erase j then
    (-1 : ℂ) ^ (S.filter (· < j)).card * D j p x.2 else 0) * ψ x) = _
  simp only [Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Fintype.sum_prod_type, Finset.sum_eq_single (S.erase j) (fun T _ h => by simp [h])
    (fun h => absurd (Finset.mem_univ _) h)]
  simp [Matrix.mulVec, dotProduct, Finset.mul_sum, mul_assoc]

end ArtinAllFieldsLemmas.KoszulBlockFamily

open ArtinAllFieldsProofs.P3_11 ArtinAllFieldsProofs.P3_11.KosG ArtinAllFieldsProofs.P3_11.KosC ArtinAllFieldsProofs.P3_11.KosM ArtinAllFieldsProofs.P3_11.KosA ArtinAllFieldsLemmas.KoszulBlockFamily in
theorem ArtinAllFieldsProofs.P3_11.koszulBlockDifferentialEq_holds : ArtinAllFieldsProofs.P3_11.KoszulBlockDifferentialEq := by
  unfold ArtinAllFieldsProofs.P3_11.KoszulBlockDifferentialEq
  intro r a b δ _ _ F ψ
  funext S p
  show (koszulOperatorMatrix (blockOperatorAtRoot F) *ᵥ ψ) (S, p) = _
  rw [koszulOperatorMatrix_mulVec, ← Finset.sum_ite_mem_eq, sum_rootVectorIndex]
  simp only [multiBlockKoszulDifferential, blockKoszulDifferential, Finset.sum_apply, eps, pw, Matrix.toLin'_apply, blockOperatorAtRoot_rootVectorIndex]
  refine Finset.sum_congr rfl fun t _ => Finset.sum_congr rfl fun x _ =>
    Finset.sum_congr rfl fun y _ => ?_
  split_ifs <;> simp [sgn]
  rfl
