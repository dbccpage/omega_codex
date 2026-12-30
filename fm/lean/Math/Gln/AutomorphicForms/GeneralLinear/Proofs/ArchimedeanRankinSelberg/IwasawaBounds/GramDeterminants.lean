import Gln.AutomorphicForms.GeneralLinear.ArchimedeanRankinSelberg.UnipotentConvergence
import Gln.AutomorphicForms.GeneralLinear.Proofs.JacquetFunctionals.JacquetIntegral.IntegrationByParts
import Gln.AutomorphicForms.GeneralLinear.Proofs.JacquetFunctionals.Transitivity.SuperdiagonalContinuity

open Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology SchwartzMap

noncomputable section
namespace GeneralLinearForms.Proofs₂.CyclicShiftGramDeterminants
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.ArchimedeanWhittaker GeneralLinearForms.ArchimedeanRankinSelberg

open GeneralLinearForms.JacquetFunctionals

variable {𝕜 : Type} [RCLike 𝕜] {n : ℕ}

theorem cyclic_mul_row_castSucc_apply (x : Fin n → 𝕜) (k : Fin n) (c : Fin (n + 1)) : (sg (n + 1) * ur x).val k.castSucc c = if k.succ = c then 1 else 0 := by
  unfold sg
  rw [GeneralLinearForms.Proofs₂.JacquetFunctionalTransitivity.permMatrix_mul_apply₈, finRotate_succ_apply, Fin.coeSucc_eq_succ, GeneralLinearForms.Proofs₂.JacquetIntegralRowDerivative.rowUnipotent_val_eq_of, of_apply, if_neg (Fin.succ_ne_zero k), add_zero]

theorem cyclicShift_mul_unipotent_last (x : Fin n → 𝕜) (c : Fin (n + 1)) : (sg (n + 1) * ur x).val (Fin.last n) c = Fin.cases (motive := fun _ => 𝕜) 1 x c := by
  unfold sg
  rw [GeneralLinearForms.Proofs₂.JacquetFunctionalTransitivity.permMatrix_mul_apply₈, finRotate_last, GeneralLinearForms.Proofs₂.JacquetIntegralRowDerivative.rowUnipotent_val_eq_of, of_apply, if_pos rfl]
  refine Fin.cases ?_ (fun i => ?_) c
  · simp
  · simp [(Fin.succ_ne_zero i).symm]

theorem gcc (x : Fin n → 𝕜) (k l : Fin n) : ((sg (n + 1) * ur x).val * (sg (n + 1) * ur x).val.conjTranspose) k.castSucc l.castSucc = if k = l then 1 else 0 := by
  rw [Matrix.mul_apply]
  simp only [Matrix.conjTranspose_apply, cyclic_mul_row_castSucc_apply]
  by_cases h : k = l
  · subst h; simp
  · have : ∀ c : Fin (n + 1), (if k.succ = c then (1 : 𝕜) else 0) * star (if l.succ = c then (1 : 𝕜) else 0) = 0 := by
      intro c
      by_cases h1 : k.succ = c
      · have : l.succ ≠ c := fun h2 => h (Fin.succ_injective _ (h1.trans h2.symm))
        simp [this]
      · simp [h1]
    simp [this, h]

theorem gram_castSucc_last (x : Fin n → 𝕜) (k : Fin n) : ((sg (n + 1) * ur x).val * (sg (n + 1) * ur x).val.conjTranspose) k.castSucc (Fin.last n) = star (x k) := by
  rw [Matrix.mul_apply]
  simp only [Matrix.conjTranspose_apply, cyclic_mul_row_castSucc_apply, cyclicShift_mul_unipotent_last]
  simp

theorem gram_last_castSucc_apply (x : Fin n → 𝕜) (l : Fin n) : ((sg (n + 1) * ur x).val * (sg (n + 1) * ur x).val.conjTranspose) (Fin.last n) l.castSucc = x l := by
  rw [Matrix.mul_apply]
  simp only [Matrix.conjTranspose_apply, cyclic_mul_row_castSucc_apply, cyclicShift_mul_unipotent_last]
  simp

theorem gram_last_last (x : Fin n → 𝕜) : ((sg (n + 1) * ur x).val * (sg (n + 1) * ur x).val.conjTranspose) (Fin.last n) (Fin.last n) = 1 + ∑ k, x k * star (x k) := by
  rw [Matrix.mul_apply]
  simp only [Matrix.conjTranspose_apply, cyclicShift_mul_unipotent_last]
  rw [Fin.sum_univ_succ]
  simp

def eS (n j : ℕ) (hj : j ≤ n) : {k : Fin n // j ≤ k.val} ⊕ Unit ≃ {a : Fin (n + 1) // j ≤ a.val} :=
  Equiv.ofBijective (Sum.elim (fun k => ⟨k.1.castSucc, k.2⟩) fun _ => ⟨Fin.last n, hj⟩) (by
    constructor
    · rintro (k | _) (l | _) h
      · have : k.1.castSucc = l.1.castSucc := congrArg Subtype.val h
        exact congrArg Sum.inl (Subtype.ext (Fin.castSucc_injective _ this))
      · have : k.1.castSucc = Fin.last n := congrArg Subtype.val h
        exact absurd this (Fin.castSucc_lt_last _).ne
      · have : Fin.last n = l.1.castSucc := congrArg Subtype.val h
        exact absurd this.symm (Fin.castSucc_lt_last _).ne
      · rfl
    · rintro ⟨a, ha⟩
      refine Fin.lastCases (motive := fun a => ∀ ha : j ≤ a.val, ∃ s, Sum.elim (fun k : {k : Fin n // j ≤ k.val} => (⟨k.1.castSucc, k.2⟩ : {a : Fin (n + 1) // j ≤ a.val})) (fun _ => ⟨Fin.last n, hj⟩) s = ⟨a, ha⟩) ?_ ?_ a ha
      · intro _; exact ⟨Sum.inr (), rfl⟩
      · intro i hi; exact ⟨Sum.inl ⟨i, hi⟩, rfl⟩)

theorem gdet (x : Fin n → 𝕜) (j : ℕ) (hj : j ≤ n) :
    (((sg (n + 1) * ur x).val * (sg (n + 1) * ur x).val.conjTranspose).submatrix (Subtype.val : {a : Fin (n + 1) // j ≤ a.val} → Fin (n + 1)) Subtype.val).det =
      1 + ∑ k, x k * star (x k) - ∑ k : {k : Fin n // j ≤ k.val}, x k.1 * star (x k.1) := by
  rw [← Matrix.det_submatrix_equiv_self (eS n j hj)]
  have hb : ((((sg (n + 1) * ur x).val * (sg (n + 1) * ur x).val.conjTranspose).submatrix (Subtype.val : {a : Fin (n + 1) // j ≤ a.val} → Fin (n + 1)) Subtype.val).submatrix (eS n j hj) (eS n j hj)) =
      fromBlocks (1 : Matrix {k : Fin n // j ≤ k.val} {k : Fin n // j ≤ k.val} 𝕜) (of fun k _ => star (x k.1)) (of fun (_ : Unit) l => x l.1) (of fun _ _ => 1 + ∑ k, x k * star (x k)) := by
    ext (k | _) (l | _)
    · show ((sg (n + 1) * ur x).val * (sg (n + 1) * ur x).val.conjTranspose) k.1.castSucc l.1.castSucc = _
      rw [gcc]; simp [Matrix.one_apply, Subtype.ext_iff]
    · exact gram_castSucc_last x k.1
    · exact gram_last_castSucc_apply x l.1
    · exact gram_last_last x
  haveI : Invertible (1 : Matrix {k : Fin n // j ≤ k.val} {k : Fin n // j ≤ k.val} 𝕜) := invertibleOne
  rw [hb, Matrix.det_fromBlocks₁₁]
  simp [Matrix.det_unique, Matrix.mul_apply]

theorem main : St_gram → IwasawaTorusProductFormula := by
  intro hgram 𝕜 _ n x y t o hy ho he j
  have hj : j.val ≤ n := Nat.le_of_lt_succ j.isLt
  have h1 := hgram 𝕜 (n + 1) y t o j.val hy ho
  rw [← he, gdet x j.val hj] at h1
  have hn : ∀ k : Fin n, x k * star (x k) = ((‖x k‖ ^ 2 : ℝ) : 𝕜) := fun k => by
    rw [RCLike.star_def, RCLike.mul_conj]; push_cast; rfl
  simp only [hn] at h1
  have h2 : ((1 + ∑ k, ‖x k‖ ^ 2 - ∑ k : {k : Fin n // j.val ≤ k.val}, ‖x k.1‖ ^ 2 : ℝ) : 𝕜) = ((∏ a : {a : Fin (n + 1) // j.val ≤ a.val}, ‖(t a.1).val‖ ^ 2 : ℝ) : 𝕜) := by
    rw [← h1]; push_cast; rfl
  have h3 := RCLike.ofReal_injective h2
  have h4 : ∑ k, ‖x k‖ ^ 2 = ∑ k : {k : Fin n // k.val < j.val}, ‖x k.1‖ ^ 2 + ∑ k : {k : Fin n // j.val ≤ k.val}, ‖x k.1‖ ^ 2 := by
    have := Fintype.sum_subtype_add_sum_subtype (fun k : Fin n => k.val < j.val) (fun k => ‖x k‖ ^ 2)
    rw [← this]
    congr 1
    exact Fintype.sum_equiv (Equiv.subtypeEquivRight fun k => by simp) _ _ fun k => rfl
  have h5 : ∏ a : {a : Fin (n + 1) // j ≤ a}, ‖(t a.1).val‖ ^ 2 = ∏ a : {a : Fin (n + 1) // j.val ≤ a.val}, ‖(t a.1).val‖ ^ 2 :=
    Fintype.prod_equiv (Equiv.subtypeEquivRight fun a => Fin.le_def) _ _ fun a => rfl
  rw [h5, ← h3, h4]; ring

end GeneralLinearForms.Proofs₂.CyclicShiftGramDeterminants
